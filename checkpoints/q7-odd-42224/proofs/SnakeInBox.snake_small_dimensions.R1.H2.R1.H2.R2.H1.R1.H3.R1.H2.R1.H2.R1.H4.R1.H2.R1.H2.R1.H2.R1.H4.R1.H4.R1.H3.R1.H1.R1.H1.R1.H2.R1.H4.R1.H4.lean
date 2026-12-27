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
private def s1724135 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855876) (lf 46734412128261) (lf 15638012073)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 1695943) (lf 811059)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 48933972287513) (lf 3195139)) (node (node (lf 53328528793625) (lf 15435874383) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 1013431976446263456) (lf 3391803))) (node (node (node (lf 10000343173) (lf 11275395112) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 98531217821735768159698950) (lf 59930565189677)) (node (node (lf 14027202705) (lf 94569274638376) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 5839167571) (lf 8389566517)) (node (node (lf 10330573011789929414664) (lf 116560715481146) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1581237) (lf 1794139) (lf 3211535)) (node (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (lf 1564735) (lf 107598678076773038304280612) (lf 3457353))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 8560262142083443769540) (lf 16980484301)) (node (node (lf 15944596496389) (lf 98967589650476) (lf 15944596496389) (lf 15944596496389)) (lf 7084346957107568115856) (lf 102762974708232082422267924) (lf 2023657)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029098) (lf 16980386005) (lf 3244315)) (node (lf 24741763391523) (lf 106115691405487) (lf 108203214755541699262988326) (lf 3473751))) (node (node (node (lf 7379454313395251101828) (lf 98966247473176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 90673421238059478307602444) (lf 7315529805) (lf 130857723101360)) (node (node (lf 117108257235077) (lf 102266661453876) (lf 117108257235077) (lf 117108257235077)) (lf 12550824099) (lf 119311441748167) (lf 16980484285)) (node (node (lf 4228112407) (lf 13422420040) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 6376087639) (lf 3309867)) (node (lf 99517413499043) (lf 869299194305052832) (lf 15638257893) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 125907840344261) (lf 7315742763)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 53331750395977) (lf 2023651)) (node (node (lf 84023517546408279781031942) (lf 116560447045686) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437512780695877238806) (lf 15101272279) (lf 3326211)) (node (node (lf 35736342732817) (lf 117661971955796) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472885) (lf 6778806307) (lf 3375425))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 8486466157489704943750) (lf 59930162339885)) (node (node (lf 5570256915) (lf 105564391079976) (lf 5570256915) (lf 5570256915)) (lf 11215908654132681342992) (lf 5839151123) (lf 2023543)) (node (node (lf 10268876937) (lf 126456320278586) (lf 10268876937) (lf 10268876937)) (lf 1581209) (lf 2056411) (lf 3326223)) (node (lf 6644097059) (lf 35738356211743) (lf 107598678076773038304034852) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 14362001415) (lf 40133852209157) (lf 40133852209157)) (lf 102815948431523) (lf 8560262142083443753096) (lf 139104127590573)) (node (node (lf 46730922074117) (lf 11543273516) (lf 46730922074117) (lf 46730922074117)) (lf 3557187619) (lf 119311307530437) (lf 1024123)) (node (node (lf 85835946946058649289785356) (lf 14227767363) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9224227823600260169882) (lf 16980385949) (lf 3440927)) (node (lf 55528894275619) (lf 864796144030826654) (lf 9076870068535266394278) (lf 3277151))) (node (node (node (lf 9887797121271134814221) (lf 10201096216) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 130304812884133) (lf 1679557) (lf 1007733)) (node (node (lf 117110136348821) (lf 109963242962996) (lf 117110136348821) (lf 117110136348821)) (lf 11363716799950764785700) (lf 9076798002144061571222) (lf 909407)) (node (node (lf 10805829787) (lf 123158724870216) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 123710025195735) (lf 3375413)) (node (lf 125905692598437) (lf 811075) (lf 15638257865) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 125908377182341) (lf 15906726059)) (node (node (lf 3288604689) (lf 10469629980) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 14027432137) (lf 2056403)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 12819292327) (lf 15101272277) (lf 3457285)) (node (node (lf 87045020344130017658339344) (lf 138552693194836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103915996946589) (lf 15369789603) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 12483354682) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342766245) (lf 99135754527527676485877828) (lf 16980484331)) (node (node (lf 14161191059) (lf 11274936360) (lf 14161191059) (lf 14161191059)) (lf 12953460911) (lf 14698602707) (lf 7986798679)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665770) (lf 16846119067) (lf 3277079)) (node (lf 11476967587) (lf 34638576148527) (lf 1062977070778040484) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 15301927012) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 1925325) (lf 1957999)) (node (node (lf 99516071190675) (lf 13892943916) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 14295802005) (lf 16980599019)) (node (node (lf 103914386186389) (lf 15033172035) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026781) (lf 16980222109) (lf 3309863)) (node (lf 29139809902597) (lf 4362592317) (lf 9076870067985174806694) (lf 3408225))) (node (node (node (lf 918820095555379332) (lf 13892780056) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 1679501) (lf 1007735)) (node (node (lf 7822230220957885309074) (lf 117659824472116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363716799950764670996) (lf 53332287348821) (lf 8255299647)) (node (node (lf 12819095707) (lf 14227767375) (lf 12819095707) (lf 12819095707)) (lf 95509714830349899919622172) (lf 1843297) (lf 3506485)) (node (lf 125906229502117) (lf 1859779) (lf 1908965) (lf 3342701)))) (node (node (node (node (lf 1409359877) (lf 10201653272) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1630279) (lf 16846250155)) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 14027399313) (lf 1728691)) (node (node (lf 18143619768329) (lf 13087752250) (lf 18143619768329) (lf 18143619768329)) (lf 1581239) (lf 15101272265) (lf 3547567)) (node (node (lf 123705863954585) (lf 138552827412566) (lf 123705863954585) (lf 123705863954585)) (lf 7084401006900703232156) (lf 8634112179769926238370) (lf 3227975))) (node (node (node (lf 319495) (lf 13422362631) (lf 319495) (lf 319495)) (lf 11879653513) (lf 99135754527527676485861384) (lf 139104127639725)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 46734814781461) (lf 2023639)) (node (node (lf 10404369013426366930962) (lf 117660629778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015911211163) (lf 16980336853) (lf 3473689)) (node (lf 12013854883) (lf 4228341791) (lf 1892455) (lf 3490133))) (node (node (node (lf 110511187435657) (lf 16912539772) (lf 110511187435657) (lf 110511187435657)) (lf 59926403964965) (lf 1925315) (lf 1076488969238724782)) (node (node (lf 117110136283283) (lf 125355869110316) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 103367511432038939215151174) (lf 16846119099)) (node (node (lf 2214846487) (lf 15435874371) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 1826911) (lf 3457321)) (node (lf 55528357404677) (lf 4362477601) (lf 57731273269289) (lf 3391845))) (node (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 647239) (lf 1007715)) (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 12148056213) (lf 53332287348761) (lf 1024065)) (node (node (lf 1318945) (lf 15033172047) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 12986944728738332016672) (lf 3473719)) (node (lf 8412526040113757855906) (lf 55531042054213) (lf 15638241449) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 55531042021381) (lf 15638012073)) (node (node (lf 1695903) (lf 98966515908636) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 1827023) (lf 679987)) (node (node (lf 47832446984211) (lf 109963377180726) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579116744491030) (lf 53332287234073) (lf 3227907)) (node (node (lf 18143888220177) (lf 15436734566) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021021) (lf 1859683) (lf 3522875))) (node (node (node (lf 11074084997) (lf 11543085063) (lf 11074084997) (lf 11074084997)) (lf 57727112241189) (lf 127008023060679) (lf 68726792478765)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 6107603027) (lf 7852564565)) (node (node (lf 10330573015638421454856) (lf 117660227125306) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1482921) (lf 6107586587) (lf 3244303)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 107598382910851810972958756) (lf 3490121))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 8560226109437932765320) (lf 16980484269)) (node (node (lf 29139004497941) (lf 100067101294636) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 12544308434414017740820) (lf 2023641)) (node (node (lf 120409073868947) (lf 13422362691) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 15101239453) (lf 3277083)) (node (lf 29139809902627) (lf 106115691405471) (lf 108203214782563847118569510) (lf 3490135))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 130304007577771) (lf 14027432133) (lf 130857454665904)) (node (node (lf 117110136316053) (lf 105565196386356) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 119311441649815) (lf 139105000063164)) (node (node (lf 6375596055) (lf 13893173320) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 52232909938719) (lf 3440941)) (node (lf 125905692565667) (lf 565315) (lf 128108608659657) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 125908377215173) (lf 16040960235)) (node (node (lf 2214731789) (lf 10469531676) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 53331750363153) (lf 2023635)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 11437512784544503480342) (lf 14564384969) (lf 3350935)) (node (node (lf 35736342700049) (lf 123159530176596) (lf 35736342700049) (lf 35736342700049)) (lf 106115557073053) (lf 6913024035) (lf 3408193))) (node (node (node (lf 11074183301) (lf 12214255623) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 1646665) (lf 68726792233005)) (node (node (lf 82814444134824463330082835) (lf 11274838056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783085) (lf 14430150867) (lf 974951)) (node (node (lf 10805780617) (lf 138550948364346) (lf 10805780617) (lf 10805780617)) (lf 1384601) (lf 1794203) (lf 3358995)) (node (lf 6644129827) (lf 4362592311) (lf 130307497681093) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 14362402902) (lf 40134925950981) (lf 40134925950981)) (lf 129205167038635) (lf 647245) (lf 130307497500845)) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 14564368581) (lf 8389615675)) (node (node (lf 10478020867438799962132) (lf 14228676692) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1548349) (lf 16980287693) (lf 3178785)) (node (lf 29140078370853) (lf 860289795624386718) (lf 8781695141208057757862) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 13087473688) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 15906480325) (lf 958563)) (node (node (lf 117110136283269) (lf 12080242740) (lf 117110136283269) (lf 117110136283269)) (lf 11363716799950764785684) (lf 9076770979996205891734) (lf 909375)) (node (node (lf 10805829783) (lf 125357748158536) (lf 10805829783) (lf 10805829783)) (lf 33538661785629) (lf 123710025162911) (lf 3391797)) (node (lf 125906229469349) (lf 1614019) (lf 15638257833) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 16040943843)) (node (node (lf 5436088337) (lf 13892812828) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 15101206733) (lf 2056371)) (node (node (lf 6715326495144419672198) (lf 138550679928886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282290327) (lf 14564368585) (lf 3482023)) (node (node (lf 87046200935750735069642768) (lf 123159664394326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 15772475619) (lf 3178821))) (node (node (node (lf 1105927) (lf 12885426183) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 99135164195684672269221896) (lf 15906726061)) (node (node (lf 10403111059) (lf 13892911144) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 14430134419) (lf 7986798647)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665754) (lf 15101288661) (lf 3375385)) (node (lf 12013838499) (lf 34638576148511) (lf 1044961022799544484) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 26941055131685) (lf 1794255) (lf 7449960551)) (node (node (lf 117108257235091) (lf 116559775957036) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 972894631594852500) (lf 16980599003)) (node (node (lf 10537312397) (lf 15033983072) (lf 10537312397) (lf 10537312397)) (lf 68723839311931) (lf 1135030266031145164) (lf 3375401)) (node (lf 55528894308389) (lf 4362592305) (lf 1908841) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 116558433779736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 15906480269) (lf 974947)) (node (node (lf 7822230218758660702340) (lf 123157382692916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148170901) (lf 48934106603593) (lf 7449862207)) (node (node (lf 14966579355) (lf 14228774996) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 53332689952801) (lf 3522869)) (node (lf 125905692565637) (lf 1613893) (lf 15638241481) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 10469212167) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 56630687899719) (lf 9224444023324234498218)) (node (node (lf 11879456905) (lf 125354795368476) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 15101206673) (lf 1126035161941164210)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (lf 1499305) (lf 15101272217) (lf 3178761)) (node (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697948) (lf 1876069) (lf 3342663))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 119311039013063) (lf 16980484325)) (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 12953460905) (lf 12544308436063486623812) (lf 2023607)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 138001528610987) (lf 14698586269) (lf 3490073)) (node (lf 15235113123) (lf 4228309039) (lf 57731273252903) (lf 3539285))) (node (node (node (lf 110512261177481) (lf 85772107743256) (lf 110512261177481) (lf 110512261177481)) (lf 33538393350181) (lf 1925339) (lf 15906513073)) (node (node (lf 86321931657349) (lf 126455380754476) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 103367511432038939215151126) (lf 1135045110511911098)) (node (node (lf 4228128799) (lf 15436636262) (lf 4228128799) (lf 4228128799)) (lf 33539064438813) (lf 6510338135) (lf 3506473)) (node (lf 55528894275589) (lf 11806208975238779502624) (lf 57731139051561) (lf 3424613))) (node (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 778319) (lf 1007699)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 48934106505241) (lf 794689)) (node (node (lf 18144022470681) (lf 15034081376) (lf 18144022470681) (lf 18144022470681)) (lf 103916399665309) (lf 15101321425) (lf 3506487)) (node (lf 8412490009117514285188) (lf 46734143692805) (lf 128108474212521) (lf 3473779))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 97926681115943859833552900) (lf 1925227)) (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 1958095) (lf 111830139851395718072385586)) (node (node (lf 47832447049751) (lf 12214460470) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578662) (lf 123709622509781) (lf 3252619)) (node (node (lf 35736342732825) (lf 16912449615) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138605) (lf 6913040483) (lf 3309885))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 13221568645) (lf 13221568645)) (lf 57727112241161) (lf 7896134315035445444742) (lf 68726792429645)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 5704933395) (lf 7852564533)) (node (node (lf 10330573015638421438472) (lf 123157785346106) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1482905) (lf 1827035) (lf 3260687)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 4362592315) (lf 107598678058756990325784612) (lf 3539273))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 15906480301)) (node (node (lf 46731190542357) (lf 102266124582956) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 12544308436063486509076) (lf 1908953)) (node (node (lf 981871590655615122) (lf 13423370312) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150619963546) (lf 16980385997) (lf 3326235)) (node (lf 55528088969251) (lf 105015911309487) (lf 128108608643271) (lf 3539287))) (node (node (node (lf 24740957921293) (lf 102264782405656) (lf 24740957921293) (lf 24740957921293)) (lf 95119232770189) (lf 1712333) (lf 129757943038128)) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 9076798002144061571270) (lf 1007727)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 68723839311925) (lf 6376054815) (lf 3522861)) (node (lf 125906229436579) (lf 581699) (lf 128108608659625) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 125907571875973) (lf 15906726115)) (node (node (lf 2214731785) (lf 13087506460) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 12396576851988690042896) (lf 2023603)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 12282388647) (lf 14564384921) (lf 3416479)) (node (node (lf 53328528744465) (lf 125358553464916) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472877) (lf 15504023779) (lf 3440961))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 40136939708425) (lf 13429788191944845393964)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 14698586323) (lf 974935)) (node (node (lf 7969714099905612644488) (lf 12885450816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864791196094234776) (lf 16846151899) (lf 3211543)) (node (lf 87650737709102135901454371) (lf 4362592303) (lf 128108474179749) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 15033171975) (lf 22541666230281) (lf 22541666230281)) (lf 1053937981860438178) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 46732801187861) (lf 109962706092076) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 14564368533) (lf 1007675)) (node (node (lf 10478020867438799912972) (lf 14362001475) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 35738222026805) (lf 14295867549) (lf 3359011)) (node (lf 24741763391493) (lf 1581121) (lf 9076843046387410583718) (lf 3342687))) (node (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 13758931085) (lf 958547)) (node (node (lf 6641530511650192507012) (lf 13893009460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363716796102272647188) (lf 9076798002144061472918) (lf 778303)) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 1008928926708908190) (lf 3424565)) (node (lf 125905424130181) (lf 1630403) (lf 15638257865) (lf 3178857)))) (node (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 8412634141899923931268) (lf 16846282987)) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 15101206729) (lf 1859795)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 9076653868811560468630) (lf 119311307448473) (lf 3514795)) (node (node (lf 87046201075363972919820304) (lf 125358687682646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905971869) (lf 15504007331) (lf 3342661))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 11879653541) (lf 99135754527523827993837576) (lf 139104127639781)) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 1744981) (lf 7986667575)) (node (node (lf 50031738724379) (lf 13893107776) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648939) (lf 16980386011) (lf 3408153)) (node (lf 15235063971) (lf 4228341815) (lf 1062975421309026468) (lf 3424597))) (node (node (node (lf 79791760605864921497911300) (lf 15436144742) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33538393350187) (lf 1925327) (lf 7449927727)) (node (node (lf 99516339626131) (lf 117659287601196) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 1761367) (lf 16980598971)) (node (node (lf 12684861589) (lf 15301640259) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 1008926177527169180) (lf 3408169)) (node (lf 55528088969221) (lf 4362592289) (lf 57731273498697) (lf 3539297))) (node (node (node (lf 1187975) (lf 117657945423896) (lf 1187975) (lf 1187975)) (lf 8707709974640019669132) (lf 1695823) (lf 974931)) (node (node (lf 7822230220957885309060) (lf 125356405981236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12685058213) (lf 48934106603545) (lf 14093861976347205419070)) (node (node (lf 12819095703) (lf 14362001487) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 6510338081) (lf 3359031)) (node (lf 125906229436549) (lf 46734412161093) (lf 15638241449) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 98530627489893313900199942) (lf 1941613)) (node (node (lf 14026940553) (lf 126454307012636) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 8265082710607389065360) (lf 8389566565)) (node (node (lf 10330320810210796666888) (lf 12482895930) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499289) (lf 14564270233) (lf 3195149)) (node (node (lf 106113677893777) (lf 126458870415456) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808194401632412) (lf 59930430971973) (lf 3375433))) (node (node (node (lf 1122439) (lf 647175) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 119311039013061) (lf 15906676941)) (node (node (lf 46730922074131) (lf 126455112319016) (lf 46730922074131) (lf 46730922074131)) (lf 11879653521) (lf 12544182333624451366932) (lf 16577781975)) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (lf 138001528610971) (lf 16980336797) (lf 3522841)) (node (lf 8338730055520019054755) (lf 4228309023) (lf 108203214782563847118798918) (lf 3359063))) (node (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 59926672416781) (lf 1053962173398220994) (lf 130857723298000)) (node (node (lf 117108525703317) (lf 138550008840236) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 103367511405016791359471638) (lf 2072701)) (node (node (lf 6375612447) (lf 16912449603) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 53332690001951) (lf 3522857)) (node (lf 95119098552483) (lf 12953575601) (lf 1621353597059760200) (lf 3457381))) (node (node (node (lf 1302663) (lf 138548666662936) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 909391) (lf 1007667)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 53332287332425) (lf 8389402689)) (node (node (lf 35736342749213) (lf 15301640271) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 15101272273) (lf 3522871)) (node (lf 8412526037914533249156) (lf 55530236715013) (lf 1908937) (lf 3506547))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 117111747322053) (lf 7449976939)) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 1712209) (lf 2056439)) (node (node (lf 84023517438318590189256710) (lf 13893025846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437512784544503578646) (lf 14564384981) (lf 3293443)) (node (node (lf 53328528777241) (lf 16913129596) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 7181475939) (lf 3350935))) (node (node (node (lf 10000375941) (lf 12080021511) (lf 10000375941) (lf 10000375941)) (lf 10920688686960707141640) (lf 8486430125394151096454) (lf 68726792429613)) (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 6107619411) (lf 7852433461)) (node (node (lf 10268893321) (lf 125356808634426) (lf 10268893321) (lf 10268893321)) (lf 1581225) (lf 1794259) (lf 3293455)) (node (lf 2886000675) (lf 35738356211759) (lf 107598678076771388835266596) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 14228185172) (lf 22541666164741) (lf 22541666164741)) (lf 102816082665643) (lf 8560262142083443769480) (lf 139104127590605)) (node (node (lf 29138736029701) (lf 105564659515436) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 14564368595) (lf 16510681304)) (node (node (lf 1286173) (lf 647235) (lf 1286173) (lf 1286173)) (lf 9224218816401005428890) (lf 15101173917) (lf 3490077)) (node (lf 29140078338083) (lf 105015911309471) (lf 9076870068535266394310) (lf 3244383))) (node (node (node (lf 24740957888517) (lf 105563317338136) (lf 24740957888517) (lf 24740957888517)) (lf 103915728511141) (lf 15906513101) (lf 974965)) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (lf 11363464594523139899412) (lf 8191327264458147414166) (lf 974911)) (node (node (lf 86441664369572614550798358) (lf 117661166649416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221912093) (lf 105784551419033653416149022) (lf 3309873)) (node (lf 95119098552453) (lf 680003) (lf 1908967) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 125908377247941) (lf 16846266603)) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (lf 12282388631) (lf 123709622493385) (lf 3449251)) (node (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 15772459235) (lf 3522881))) (node (node (node (lf 13221798021) (lf 12482723847) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 44535120453641) (lf 15906726117)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 14295916691) (lf 974903)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 14967070875) (lf 3227927)) (node (lf 11208532131) (lf 4362592287) (lf 1062977070778040516) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 15033491552) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064422562) (lf 1695949) (lf 9298226494919463764140)) (node (node (lf 46732801122309) (lf 11543371820) (lf 46732801122309) (lf 46732801122309)) (lf 3691405347) (lf 119311307415701) (lf 8255266875)) (node (node (lf 88521223397517) (lf 14362894422) (lf 88521223397517) (lf 88521223397517)) (lf 35738222026797) (lf 16980287645) (lf 3227943)) (node (lf 55528357437477) (lf 35738356260913) (lf 9076870068535266164902) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 1941709) (lf 958515)) (node (node (lf 7822122132367603810436) (lf 116560312827956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93091568025196665124454420) (lf 1777753) (lf 8255299679)) (node (node (lf 10671579287) (lf 138551887888456) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 1004422578034032798) (lf 3473717)) (node (lf 99517413499013) (lf 1728707) (lf 15638257833) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 8412670172895966150788) (lf 15772442795)) (node (node (lf 14026940557) (lf 117658213859356) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 123709085524113) (lf 1859763)) (node (node (lf 18143619768341) (lf 12482797626) (lf 18143619768341) (lf 18143619768341)) (lf 1499317) (lf 14564368537) (lf 3522821)) (node (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 15772442787) (lf 3211591))) (node (node (node (lf 188423) (lf 1597575) (lf 188423) (lf 188423)) (lf 11342749833) (lf 99135754527527676485877768) (lf 130307900350637)) (node (node (lf 7748434236364146507923) (lf 117659019165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 48933972369477) (lf 2023655)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 138001394393259) (lf 15101288605) (lf 3424537)) (node (lf 11476983971) (lf 4228341807) (lf 1062977070777794724) (lf 3473749))) (node (node (node (lf 110512261111941) (lf 16912449543) (lf 110512261111941) (lf 110512261111941)) (lf 59926672416811) (lf 1794243) (lf 16040943847)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 47834326425623) (lf 16846250171)) (node (node (lf 6936696433977169445004) (lf 15302418532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064504349) (lf 1135026967093543068) (lf 3424553)) (node (lf 55528894341157) (lf 4362575905) (lf 57731273498665) (lf 3375461))) (node (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 663631) (lf 974899)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 53332287348809) (lf 1024097)) (node (node (lf 14966579351) (lf 14362992726) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 6510223393) (lf 3408183)) (node (lf 6641602578041397330052) (lf 55530505183301) (lf 15638241481) (lf 3359091)))) (node (node (node (node (lf 78582687194285503361908741) (lf 11274616839) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786663461) (lf 98531217785703672605851654) (lf 68726792478821)) (node (node (lf 11879587985) (lf 138548935098396) (lf 11879587985) (lf 11879587985)) (lf 35737416622121) (lf 1728595) (lf 8389566549)) (node (node (lf 10330573015638421454868) (lf 13893058618) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12953493673) (lf 8265118743802991411352) (lf 3162383)) (node (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 107598678076773038304280644) (lf 3408201))) (node (node (node (lf 1237127) (lf 1695751) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 114912455598217) (lf 15906676909)) (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 12953460881) (lf 12544308436063486623764) (lf 16577650871)) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (lf 7010609527555859234970) (lf 15101239501) (lf 3195163)) (node (lf 1351717) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3408215))) (node (node (node (lf 7379382255801213173892) (lf 94568200896536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307651620) (lf 1679437) (lf 130857723297968)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 103367511432038939215052822) (lf 14020088513050675347516)) (node (node (lf 2080595991) (lf 16913031292) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 6510338079) (lf 3244331)) (node (lf 125905424130211) (lf 12953559217) (lf 15638257893) (lf 3506533))) (node (node (node (lf 1433735) (lf 92369446043676) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 1712335) (lf 811091)) (node (node (lf 47830836387863) (lf 12214362166) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680279) (lf 53332287332377) (lf 3162371)) (node (node (lf 35736342749209) (lf 15302516836) (lf 35736342749209) (lf 35736342749209)) (lf 103916399599773) (lf 123709622460577) (lf 3359035)) (node (lf 8412526040113556504708) (lf 55531042086981) (lf 1908905) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p1724135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c66232846f0cc12c5e31f85b68fe70dbc1ac88868acb15942b087a68e9712e425d47258e4a01ca0c8c07303221c9638f88050e950f2e03c8077079513b6241847f0b01139e273868b09d90d163f98724867f0d14349833e962b074c46c4b13858a2a4a294c5290a560d0a57fc9250ab6248a57acaf515fd105e1f5841696230e841f047e390261f8a587c045088d2c361768b0b8eb208a2584ca8d0eb20bb2583c2990cc12c161f985b6897319fc25c85a49607128425f4b018ca2198a57fc6630cca11bc305845c95fb11a4232844095f70dd44424af983ae072c45d4af7858a276257ac3eb07da1102579c48508fe198a578c4a109b92bbe22d855295db16342e34aeb8be616ba574c6770cea2b6a573c58d0b1e1962572c1ed0b612b8e0ee824904d91bfe40286ff00012b86080812095b31a9c56c4adf8a0e13a256ec9c50ea52b6e17587ab93ca12fa226c7ab08992b6627f80cb15a90de616b837905f52b5e2c285d7151a2ac42d04ad5824a1dac1754ad3858e0d341754a998d4e2a62568c2c506112b3e2458436959b1a7433e86810dbe1f742d04acb894213cc1fc84c10512167a4e0c69f097d0e8e1d182cd07b6270455e4ac98cf612fa563c2c5150d2b1607e80f913752b0e0e98ac1858a0bb24e6c359139928561fc8a14957f0bb4515c683097d1d6651587588f6b1a7c36f87b5097d2af608086b5060d2a6e2ec880f88361702401c2b50556021a3eec80f0fb91cf62818a9a8e6f200c39b47198e321cf2390c72100e52aee3b58124957317b436347138e261d623abc8030ead2ade2ef85b0956b031454d4ab3859a0e8c1068a93140608b23d4c7a90899279e3ac87f50e711ece4f387b295631f643aa4a158b0a167a3fbc58509421ac42608a150f62204c3fb4aaf808a08ba556c5a50cfe1302555c4fd154d2aa61fc8a24954f0fe425e4a9b830e2a6a552c1e90b612a8e1f984bc9543146454fc5f70d8d2a762808a9b80a6049254cc0cb09812a5e0378276937b08241d883048e771f4c39d49b18b1e26c23b6c3db137a1cda387c76d0ede1c3c389880d0fba1b7c33c85a0952b0d5416389d894771adc2f68a3a95271acc10683049523174c2cf85a90b0a075c0e988db0bde2282547c03700720c22546c5d7041a08a2545c20d0bb208aa52ac6e308d22952544c6a701960bc23dec8130f79080616e83bf068507e60fc800704012a1e350836d05d12a1629581448bc7163420585e30b652a0e0f684110b652a0632b865c94ff18c432e4a7d8cae164c2e344b18ad212c427242af855e021a53dc62f14f3163c2d74a7781c2134a53ac2c7069a0ba2539c5850b4129c640387009477108c51d86950b9914be0b9852f0ad929be25084da811f10d4047843094db032c28082eb0d061302535c6cd066129a633c867d0b4a299e4dc82e88f6b203440187b494cb1abc1da83068e8f1d1c043813d078e0d0a3a3c2470e8d298e24a858094c3102c2d74747878a0d0238ac7150e8d1c3638687b3098128f61a68a3c94bf18ec49e4a5d884623da52dc249068d28b61e08a2c82a30d040a8834894b317f43634a578df622e252ac6d10da61172529c9e50981294635386a11321293e1b0836511b929364f282ee949728fc47786a311e929262c685ae948f078417d4a458c7616c2521c2b30c861992520c6fb10ed28fe35286a7131928f61d183da9477108c35e84ea94731adc35c8428946f1a242d84a358d0e0d0a407c7f5101d28ce20585b294630fac1f68444945f26e42d2447384da09bc2398070945b0f0c04342898fba1fd43db416d851205b40434a2b8e261dba3ecc80b0fb128a632186e2944f111c2228463082d289625084c094470dbc36f4a218e5a1cfe403873e8ec71db44018762943f0acc15d88c6943b19243714a1986c628641738a1b934e1e2a50cc36307b5285e19188609297252c00a4a1589421a8c3424a13892a111a508c84712e6021a507c4af016d1f6e40187da923324644188014941b0aec3314a0b8d6e17843634a098746270a503c4690b5d28161848a03937e1d4a500c11f0eeb1dd440987328f4f01cc2268721100e1e9a4ffc4ab07e6134a264c695099216ca4fec3ab07b527ee2f886c693f31bec4b449f7895613aa3bec7190ef92046409881093eb04044b349f38daa1a6a3f1c7e30b7d05be0b780b3022527c6256869a93df08342df49ed8c7e0ae413b80970cc91dce38c877293d712ac27245bb861216ec26e49e982421dae3b589e790161cd24f2c7b90ee1278e3fb86848e3706fc2d8405580e6015438f88050e35278607482fa93bf0dec17d49dd8d6616fc340830893b701ac13b47298f361c2e039870b0e5127660e582e893af0db44eac1d705d127462f889d093a718fc0f885b093a318fc2d849cf83a60ba23dcc7150f71273616382ea939713bc28484bf0942259a127c27704e606c412749c98d6616140e7820d0b4216fc4e3c7d7138b204c3f149c38d660a8410683db060a27063c489bf90261dd24dec8030f1926ee00080730e02201c390470580021c0e382870293731dbc4dbc7f50fb926d616282ea8f1f1c643c749b390161eca4d8c5350a8a11724d7c0b905f526b6000844d0e0620043d449ab8e1e1db24d4c49b057a198a4d3c80b0ed5116622c8014898b08342df8681060912f625e866d0989) (q (ReplayFast.packedGroup 6 0x2f064598bc0978b1d242de4bc389de12f25e0c009002600443d14bbf8196074c5d94aeb894612fa204c40915d52ef61c78894903b002440e4bbb8b4a1f843ef87730f720bb43418a98975f26745d789969773080c07b8314976f231c18c88c296b324d45ac4bb58a1224e25d9c50116e52ec6544876b15392ebe2508b848f9700243e54bad8e2608ba58ac1cb16292eae3b887b915312ea601b803502412e9e3ac822e970f2e1c2754ba58f22239c20e82ed0b7a2e8e3a4876e97430eb41d78710973f16142eb85a0972f03145cb8ab4973b10d42d287d90f3d2e6e4db85a497331f842d24b978e6a26cc5554b958c8e18d45adc8ed16b52e4e0e785a097230fe421c4b8f831e061444c47fb920e004c00480110ff52e3635c8b509717136c5c4c7bd0e652e1e088856d09c92e1627f80c5097d2e0e0298930956f163455b4b8187e616925bfc7110f22107a5bec6b3041a175c5bb4b7b894213fc3d54b79841a2dde2c285c096eb142c54f4b738bb60fe45564b718be2197a5a1c00916852dbe27785010d8e17b448d4b6d928a0bb25b5c04d031a04925b4c2410b1606b25b3c04704552d9627a8b028157129407c80aa96c728d44ce4b6191a219045a5c00916952d7e00887c296bb129425f4b5b8026004400487f496b3004c00880090ff12d5e28486c696ab1a9c06582ea96a7142451a4b518bda2d3e28586c69657176c595476180021d841224b4d8d6e2ae25a5c01100261e625a4c9bf152526be0df89ae968f0ed435782cd14ca2cfc1824b45802600443fe4b438026004448c47cb802600443e5481d8026207259fc209167d19c60808b3687630ec43384b41847e26ea59fc205158929ce0e78a72967b0fec25e4b3b8642238259cc77b0f42137259bc1210e662cd64df8a64838308140e0822a8e5311e439483e495eb2bd4440834f110d2cc635b86b9132d2c762f0858d08d716cc2d8846b08252bd61a88367118928e61208a6a946b1adc504c5e70d8d257e0e7822e92b71abc1824671859a082411f83050ce20cc2455c8b1115626ea4abc37f00d609b24a9c37f13b5253e1248b250025125e1718b1d0021028e15a84970145252e162884705d625164d38776925f163c34d490185c60b8422b48e785920b2c38248378db220dc1a148ad827a0f1c19f42ab86e60aac15a88ac91971a3451a48ad945a021c09e833e8b9f14ac36c85cf111b0b841a3486b8d22134a427c87f03a6226a423c2c5060d210e16283048b9f1b6422b883705c60d1a2e5c5cb0d12173a41bc14308ad20760088800902709cc13686330c7e004c00481fc901724d41258009126a092412580110ff11d1e1bf8746900f0b3450448058d6a2cc200ac84f00291ffe42c87fe8ffb20643fe47fb905a1fea3fcc8350ff11fd641487f49003211c4a547e790961f9a3e9c8550fa51f2e40e87ca8f8721443e147a390421e8a3ccc8250f311e1e41d878688bb210c22e43ed80860fb2214c4811471109e2408428884b120421244218902109a1f2c47907c9107e23c841e883b11e420e43e587ca108220fc3e5083d10761f2841c88bb20dc22e401380261172004c00908b90046008845c802b254c00a47ff92be00523fec86b00291fee48080148ff324bc00a47f591ce00523f3c94f00291f4e4ad80148f97223400a47c392ae00523d1c8ad00291e6646580148f0f251400a445788ae00521f6c3ed00290fbe1f7801487d70fac00a43f187e20052384c7870e111d163c3874480e71f2c03940018f9600023a7c8010e9d1cbe400872e8f2320043cc4701900e1c0238ec8070e391c5e4028716803f1e4400f475d8f221d723b2c7910ec91c7e405871e8f03202c3c047a18fa61f0a3a6c7d30f451c1e3fa87068e931fd43f3472b8fea1e820d6c813035902ae40980aa8d0b1fec34247278ffa1a12391c7ff0d091c7e3fc8684835b1d340d641678e92059a055c72b015501ce39380728e2f1c7c03947118e4601ca00fc717003d1c1e388801e80031c1c00047098e120002574caf315e92b1601b8ac48fef1a8c3fb4aad8d462ab2536c6a714d91d1e16e8746939714644e54acb8cce2ba255ac4fd15692a463518aca94ab0fac52a470f8d3a1c3a534c6a5152128c63348a6894130d3c5044a279462289a4e4c5d71391015601a8054966313d459844b98cda12e24d8c3f11361275e34e89d6939b1a844e64a3b8a1628ea532c2cd14c9085601c8214842700e4109448d88ee12322b3c47b0acd10161f18404884300ec210441f8076107a20ec03b0839123e23b848e821300dc0844107806e041a573c48515cd28e61f68a3888270fac2094061807a018202ec03d00b9017e01e805e893b11fc24e4113807e044a10dc0410435086602082188adb120c2b6441587d610522ccc3f10b3115be241856e88530fb4214442587da109232cc4850cb1109e1f684268a5f120c297416f807e05ba599c5850b7d1af635e84230b8d2cc62508b2f8202136a1a2c34500e529c6083872d800229c43964b2d8202248a380c70100012cae1fc843496530834115478381ee13aa3bfc7910f0505b6409877e813f027c0b649e39026278a156c2b9055a021a593c20306112c9636b83408e0700043818740945728ac1754b2388de11c41394b2185ba0dfc58e4b1f85ba2c7636b824b06812c6e42e81d310f1) (ReplayFast.packedGroup 6 0x295434785ae8b5b07c4490869f12561a9c47086a3124e319c19089150b5a0c5c47d863b124a21940c7866f06960e4c17a88c5156e270c4944c6b83e224843518c698be2249a633c1f112421a9c4708c67064a2192633c1f112421a8c49385f10d4e238434f892b0d46249c1ce8395110e0e2448a8185018a19bc18b8b5711f6248c27a8101023e1ccc4df83ab157916b61d585ac98cb1e341ed439d923e0e74630c6d30da215145a1439d8dc614d41ce4c5f8bfa246a62dc6311685279e2ed8053045e279c0914c578646229a2d6c31711f507c60f889270d3a24ac2a089250d4a238419086fb122907c60f888e10d4224ac29c891f18ae103c5a1858f03e22384350892b073a316c0f888e10d4224ac2a08c570a9e16b448f840f16862384350892b0da20e74205891b110e132c0df89250d4224ac337866d0cce282c36386e312521aec35c834b15fe23ec49184f7083613643e2877305ce030c43283290656245462f88a698af07c447086a1125614e41ce8c570be216ba22cc1e303e6116262bc539123e163c62a439d923e18d43238b4283e3247c0f88c570a22319419082fb18c2150461585430a6614fc2da839d0c6e2d0a630c1f118ae144463282fb0642318259cc66f0cda199c106841b16713186207891f0a82150c299839d168618dc2c78c5b8be216c262bc831124a316c19288650646229c62b840b1236014c2818321122a063c18b88fb18c2311407b810112461ae42758a0b08413116337866702461ccc4df8c4498c312ac491810102461ccc3de8b2e98af07c462d8c6505f60c8448a84d30a4e315c6304c658d320b6c16c84d30822246262dcc5b18c70c8448a4c5b862e23ec28b88650a0e248c08085131062109448d818f18b5318637e892a98b713bc337866706461b0c36288a700a6048c39989bf0612080c106892913fb16342e641f183d607d40f881e5114e231448c84af18b624ac1908317064a245447d886506d20a8463081bf0a22134c2a1840b110e246c0c28c630eae1e344fe4c6380a62a2c505892898c31bf44924c5f87561fa262ec6f71249316e17a891f0a72152c5a186d118b318d43714c57923e1b842a585b50b1e2d0a62ac54b16852cbe336866712462bfc5974a458bea29121a9c36506a62382629c9e505d5314635c850713d50a3635183f90bb62aac14485a8836f0a340db4c418d4a076c176401d803600746204c4f85c604fc1a14c4d957a304c40242bd8d5e033462441b7836e0932157c2bd055d312e36385e70bfa1082624c3630756252a623c2c5188b0eac1834c43934e26cc5364bbb8d46074c5dd86810cfe310652982ec987f040408f4c3d8632244a5c8c31712252c1e61e80c50ba6179c2ff85fd0be2269445f896f1346140402983f90b0a30fc48986b3041a2eec47c8b07182e0c844a04b078b0a1a8c39987350e7227143ec87130e5616fc2cf822d1722194430e8b06987f0fe428080c5062e23e45ddc6a303a62eea61ec99f0bfe22fc2fe85f112de2e5c4d14c3b892a112261cc20d1526170c61bc7490ef121ae234886a986b011c0608124981318846044c33894e12a44d6456389ba137c25487050ac530c630a860f0cc1158e3d485630e2103ee07f80fb137530be16782d10e012d260e78a8d15ae1d4c3378b488fd31acc2ec87e90d0219fc5498c1309b11fa6359820d0b821fac3f4877d0f422a4c34184d8985b102c2d98c2b8d2a134a614c5d908361ac421a843707e6121c2d7865d0b0619442de4c2793b2072c3b787131515309615b8c2387160f82610c0530bb21acc1068a8b03820c2411681cd05462b12158c5af0b6200bc209845109260ac260fc6271725307635b85cd0b8e0a5614a821896af1ae45ab4c1b898230663d981208e8b0ccc05383310666182409b87450899305e06281851539305635985010942106c0808b3996720c22609c7a10ef5304646b838b1131303e441838b1181289627a8a2481ab0e4406a82fa981b1cac3db417b826205ec0a549db89fe2702158c6650cba0ac432c442392d2108c4c949d38b1a274a15ac2b513b5302e25284c09813161c5c940a380d6028a16ac2d5094a1c7a143c287050208a2588c299162126f616689bc97df0b3407e8bee980f19fc2e04bf58f52162438247678fb226cc20181d515590aa639080730e021d9c1548bf4980b0d4c1ac88e29807128c25d4387830203f40914385870e0e144404c0182be0cca547ca8f10552ffe5d48bcd0f4d2ff63698bc097f70c1459f830697f3062c3884bb99772048a5c8c487092a25bc0298b9097ef011c0ea822e97eb08bc0d2822c97e70ffc3164bb9977208b25f8c28506112fbe1d9830697db261c009800900221ffa5f5c6d3103b25cc40e4b458da61b44438800916892d7e31d8b5e97d30a8c1174be78c822d625f2c04d030604925afc97f0c82004c0048b5e97c718ec47a4be18c7623625efc6d10da62d6a5eec2c716a9059e5ed8ac50e42157c0c0816697b70ef41dd872097b30d2c1c68a89039623125ebc04d031604925a2c8710da21b4c5a24bd58b1617025e9c037006a048a5e8c389072a22223c2c393072a22021f7c3ef07e21a6a000c0010f092f3e5758566979b0f9c1f184c09797032c569472d89421294396810897931c845ae8700832b1c940ca4bc7829a12f403183f30061))) (q (q (ReplayFast.packedGroup 6 0x316c07c8b390e762ad4092888702f20e3c1b887690ede26fc3898a93162208b21b8c0cb16aa0bb40e580018386074400083709673032c068891f0ee22f645618b3898b70c243ba81208ae7140c359841b02020c243bc877b0e561cec3d08437024615cc26f4bab8a2e153c43280c3110d2d4625084bf18de1362539cb5114e62cea5a8cb5112522eac48d4a7398b60c6447d82c514e6249c071892501a2247c194886518c2144c285892112462dec5aa834b138531be4d987be98c30c6447d8c5b058a2d4449486b314e6249c068891f0d8e0c9c35c88a712460834080830913861ddc1a589a705d5316e194886518af032c06189210a9e221a5d5c5d907392d465398927123e0ca4190886511c22d440618baa96a329cc4938327114e0c844708b6f063223ec162832910ca282c071892501a2247c17687710e762d4448d873d1757221c1c789c296a31adc0688b510a26248c5bd892096df06fc0e58ab70c922312539c31911f6038c49280d114e624a435b86c706520c9c1908865114e23842ed891b16a2144c49189211687032c5bd8ac294e7175c1cec327114d063e3d0877081c7150449080e301a20ca419383210632219445388e111f6032c1628a730ee21dbc39d87b9136e063c1a5838d118a0e7448d850100a62efc0908c27124e0404494892314db17845ab439d81c60c844708327114e1504490832910ca0c6447d8a730ee21ee406580d10bfa2d5c5b28922831f038c2a089210652219419388a70642238418c88fb14e61dbc4db87710f72032c53680d1123e1b8c1ce861d124e151429a8b651686248c31c818f16ad29ce06580d117b22b0c1ce892694db247c6304a698bb61adc1fc8b6e85131ee43bd41f18196252a0f5c2890975063e46285d301a2063c1fc891b0c0617b44538a731251063e46285d301a2063a071c0e3123e151429a8c5a831f16a453481cf18ae2382071c0e30a822482071c1eb01c6249c48a818f14da23841918393072a0c9418b88a7118a221c43288fb039e0a8406285e7125207c454687550bfa1f645d9891a94db07ac5368baa96df2dbc5ddc0cb177529b65368c558bfe229a536c5850ba60d2c06881d30bfa246c1fc85a50fc21f7c3b987b914da0ba443282c5063a23ea0c7c92716ae248c25081eb069603440c7891b0a321b1c35486bb0d6e23ec49485490756221c62a886509ea04040628185097e31ae3d9811e98ab03441958325114e23840e9820d058a0c144a282e8831f2d5c49184a1069603441fc818f10ca0cac28d8325063a229c36388e111f6176c0e986b714620b1449482e90b0a1aa4622c9e30ed1063e27983f9094203440c78887018a061451287bb0e32305c08f88a702020c6c47d418f86960e541cb88e1118a075c0c74bab8bce24a20f8c7b7136e174c06885850b4a0fe462f41eb923e318437140e993ca2a22071c91f073a26c42a0892101c6229c2fc85b103d607a42a4839881c70e741a5891f136217c42d885af16ae06fc1f989230942038c47080e90d760c74363886509de063e5d58a8881d3238410e891501a223ec16282e90ed226fc196851b141624a41d58a9281c70bd41ce40d985ea0cb2068c0d1123617f406c88e10d421a9c352892b1242249c289840b0c76037e63585ae81b3034448d85fd03e2247c06c89210d3e1a8c622892a81a3034443281f1123e03a4490869f0d4e1a8c49588e1124e17c417b89c281a3038c0f880d111c21a9c49080e101a62462068c0e303e2037c068891881d3063c453805301c607c405c866f01b2238435086a51256249c2f8863b01d20d2c62a891901ae221c63881bf03ee0b9c1c68771122a1cec0c2873d18de0492638c0d911c21a9449381f10b6216dc2678c6a98ab104401585b681b3038c0f880d901d62462071c0e318aa24ac34e8c6898ab038c0f885f1124e1a9435188e112420bdc074863118a903a637186d118a9038e0f8891f01d221946388c7701c6037447086a10d4a24ac4938591138618ec1cc81e30b6131de074886512421a9c19288e098e303a4636c32910c92cbe26d8b89023d298e28c86c681d3298c597892b022a001c00781f1123e03a449080f30d46311617b8b399386249a074ca63165e24ac636818f114e07c42838511099e144c491891b00a603a447086a5124e164431d85ae81d307c418b832101d223ec48a8b8f02023112597c1f10d3e1a8434e892111c2249c267859103ca16ca531cc6d18e623ec363818f114e07c405c866f0cda199c35b86b91252248c106810106122ce43bd891b0e761e8408f84db165e05e42ac8a6298db07c441884ef18e2246c63689210d8e1ae4214892309f2249424a8c7589a21102639c6bb0d8d31b627f84f518d931c62818c6f89f631b64928b571245063e0c785f918d9063e0c78c6d924e1a9419188e098cf1bec492418f83e202e4336866706460cac18d832711c2219447d89150d4e2484633858d125231ac27785070a22144c49189251236040420d818f023e2e2426e4c6b8d121b1a62ac91f0a723152633c32311c21a9c49086a112560c9c0f8891f1506319c0f481df1232035c1cc89c298cf0c8c47086a1148a24aa2d6c187023d07c60f889210d4e238462b81f112421a9c47083250b591fa620d87e88b5b31ac0f889210d3e24ac3518927123e16b44e1c63b0dc6) (ReplayFast.packedGroup 6 0x28563518a1499a3153429d8008999f134c234841486bb0d7447c835511b90d761ac835d1181333622d855499971b5416b837d0685332637d890c998f1a8434e88f4998b19b426d428f851e0932661c6f71275330637b890c997f1bdc4bd4cbd8f621ef465dc55b100932e63058658996f32dc65c898b09f2262265cc4ff09ea264a65bc87310ee13c443a46cf868a1d0c3d381370d9e0cca65ac63b14aa1b8c34785b49967031c0248124882f009420b4c8d8a02176c64641fd800a003c0fe4cb1819a030c439489386de0d8c4a047cb91261f2a64cc0530a060492648c6d50db22fb2149c28f052606f2647c35b0665320646181cb11492b6e3538ada98c7318c18449e187222782636c1d3059602ec1764bf58b0e2fd2140c28104fa16fa5dfc1c90e092e2e2ef8a489677074c2d449d38bbe274a534c19d14d11af632b85930d792a9632b85930b912a5e1598a9694d3065c04348e18b1a18fc55248a7980e1362071c6790dbd034606888a701c62384495492788261144634491b89ea040416280cb13d22d52470c6f9064e2452154c1810aba2e2c09140d1855224a42f380d09063040438c877d0246056c55e40d1993224540688b3a905f082410289ba81a3034449082a912521adc64885110d8d034664788fb18da2efc08086b509aa238415489290d6e038c49580d1106213d40658a69124e32044928aa112361094029882e9903032c27a84a102021ad44e0828916f61eec176871918c708840904a69977e0aa449486b718da323c47d80d1168624943638a690a32246a62ec17702252efe15489290bce248c6408b571249245e15b863f0b5e16c433281f308c6104a470cc8f11f60b14470439d985e2f6a154cc99122a31b464788fb01c624ac359820d073a0aa427785130a1624844918b3b051304041628c8505120c22154c39d18da087408a80e3125620c415485d30bae249c54f842901323172154c2a911c3245c47042a9991e23ec162839d041a1acc2dc8c9918da087408a80e3125620c42fe8bbf1246109c0808099061224943bb84f9136632141548920977f31841cecc8f11f6083435985b91932245463688311236108402985d9195e248c35c839d0d8e0c842f888e1124e0b140e98a8b0ea61d544df89b30fb20c245df80f719610e7664788fb122e2384162839c922f3264631439d991e23ec636820d1236176465789230a122494283892109de326448a80e31256034448b891d191a032c493839d0be22d54176834b06da1fcc0df88c5056e18fc4f68a97093a1992658c9f7124132be359810109f6106c65684dd0d0619fc1848c370b8132b635987c50f821df43a483090d021702655cc2f0e41026628c84950882111c012805d0132026c2c0852515d132a634184dc994f141c35c8c5113ee05dc292856c994b187c0e289ac99471acc080841b15e132861168a030615327e09083a9817a032438043a787520e9c3be875d045608b40ea81c5054e2b143908c9d985e0c22645c50909cd31b6071892b18da322a64dc6b3041a2a2c21685c09933038c37c892a992f1bac2e14c958186061455d82f09927144c52c48e78e421c4438088e701760baa648cc811249323e071892b0632322a646c3f91775322e37c89149913194437a4c8794a60bc2642c4a101962702606cc0d0871320e4d382f09903038c37b892a94c717f45314c7f8d6e1b1a500ca01108d31f627584e502ee02b40894bd997b216ba63dc4a109b131e621885bd138a1e7263bc67f0b7931c62c9869a98df040427c8abd0d06136a5d8c0cb176131a62f885af08c6319e332865d05161962630c5fd14e5317e061873c973f199432e828b15cd0dc60e98b9e81c70dc448a80e318cd315e341867517f531562d785b108d22f66017841297570b140658b7b16a92dbe20d85bc8f2b1c243ca49cf858a273a55cc6b70a262ae21b8c37118d92bfe34886e286e30dc457f8c5481eb279455540f181e2001407a4aff95fe0c6447d4b4f8da21b8a57fcb3b18ae0dc462f80e3124a0dc42f389290ba6034448b891d073a2b0c634439d858a140c10686b300a6316c3b487710ede26fc39d871315262dac545822d0386074413f8ac486e3038c49280d1123e0c6447d832111c20b141b889290d6e1b1c194832710ca229c1ce89230a16141c48d8921019629a44938b6f05da1dc439d89c3156a0e3c443439d86e224a435b8327114e0ca443286c709de0c84470831911f620c426a86b502020e744908513123610940298bab105f0b140688c5b0242080c39a85cd134e16345618926873b0b14071892501a2032c5bd82ed15862dbc493437186e229cc491882f073929ce35c8b4e905f0dc419488650642238407183cd063223ec53982a91242032c10686b3058a034408083090eee26cc5b242a9841a1acc162892501a220c44178917123a144c36386b908522bfc49184f902020c243bb87790ef61f643a487a109b619fc25485bf0caa0aa4022844507e6102c493857383a61692154c2c506121dec39d87790e26316c1158123018e072c0c0818d05510dc618c88fb064223841628a7301c6249448d8329064e2194453820d00a615cc49183710d72248459cc5070d8d0dc648d832910ca0c9c4538053063223ec10680e3124a140c359832111c20b1453983cd0dba034441789170196)) (q (ReplayFast.packedGroup 6 0xac667d895f12120c9c45287251a0a0ac42fe85f11206243c646832910c50ac622886dd08b6154c4848327114a0b94194886301960ac428c8aa1092a243c57481d3056e2a2446181f90bd10ac61948863064e22944848903191a243c2c78b570562109432b85c69a0b11444af86dd08b6154c48486890d6e10a419483270d82218c04c88a50562240c681cc8d121d34061948098856318bc1584cff92be150c6604725905a241c1ac836d11f6230c15b8c250c66092c3928a2c99f7257c0cf8cc08bd31a843b8876f0f7226dc5b285e91215334629b85470ff52afe4d98abe92bf257c489488d8dae2232667c62719371b2436f45e98bd2243c2c785f1169f18bc2d845e98c4e32341b889030bd224424afc53d0aa2257c5a787fa98cb13442d74c318db22e1e0a08342964b18445924b078642237a4f5c6e312bf154429e86310ff521ae31886e28e630d1439881088fdf0eac487472580d609ca316c1d103861c122bdc63d0c5e2fb20c9c725032515b63ab8c648a5b2c1c44f43cf99a2333a1d3c5db12bd05de09187750615043635c898510ae25741e780f7155e174c2fe85f10bce17fc4b784211346269445f8585021a23e41908325062e250443e891300a61acc106811113220fe428081770d461e943f087eb0872169416d85bf08c2073c0ea81c50c0e18b43f7870505a202f462d4177841a1acc02983a719f5044625589eb18fa05dc66780050225043655785f11346179c4d285ff117e17f4210896f0ba60f3c07b86b9061e244c086887d191a264425589eb022215ec1ebc525170d044655785ff117e179c4d285f1134617f44b785d3079e03dc187891306320c74088430f83a61a942c282c50d66083418487770ef21f643898749023b326c2d2411192822abc2ff88bf0be2268c0e986a505ca179c2fe842112de174c1e780f70d7221f41968c8d00a60444087830f132227ac1eb852d0ede047453a80b901a221ac648452d8a5a074c389822f053230c45f6853f0ad90f5e4d1887d191a26444f584ab00a6074c35282e5134a161434d83d7023a1c4c4db822f06e2169414c861d07e6198426986130a4a16645f680070a9a03b21ebc9eb0956030c44f85250a862e1a08ec76f0e72014c08e83d705e12abe35c86c68893175c2c281d30e2626dc1b885a50c3a0fcc332844905322aba670c5d719c1311e3578c46879f1ae452c83ce99fb0a945624ce18b0a1acc1068ac3174617021e7c6b912de33844fb84eb13221a6424f86c70ba617c42f385ff1346269445f85850d460fe41e78cfd10fa0c74192891311f21acc16289cf03a61da451889e299fb0fe435185850ba626144ae8b07191a140444f88f906420c5c4a08913075633ec3f089af0b4a0e440e788dc99f70834359805319f50f3e1fc8585130a25741a583cf11f20c841928317128221f448980530a021acc10683ab135e33ee3be875d15260c2c545822d059e0754153829f158926be35187bb0fc213044d785a4879f0fe4351858503a632342d2887d0fae1f84194831d137e1d744a08913058a2a4c1e78a8c99c31ae4504842099bf19143198bec99a7092c31986570c3530ae06684a109e22b6a28aca61081614546154c698c7a31a200ec6a700391cb61f3872c86e31a941b84c6d8d4a31b25e5c42917952b0e3528ac2815702f405541438016050a5e6c481090a172a5e4cbcd1791301e35a8c069937176464d428989f20a22613c2c5184d32ae0628b64994700d46554c6f87c6338255fc6a7157d20be01c882e98af0f9c62b4c498d6a31ba262c6b3098907c635381f081f700dc07d4c398d6630e200ec0cf0039159623d856495931abc62446698cd22b2263bc6b118ed325627d8cde96871a8c5a14c8586c632525d5c6a7175530ce1f38c328e5b00dc3964b878d7e2e1a455c81f1155253e170894e98971a846694c1f89e6328a54bc645152d273e35289ce981f13fc64240998bfa02625e5c04318952da634e8c1e857b1a9c15e4b618d4e2f2a051c1a1014528561698b6881570b4405541438db2050a16dc5d51429035616d80d4881318f420442b587160ad2394c03b0e511af63218b608bd317a435e4b8b8c762e2a1c2c385181d2f863218be096eb1ae45ba4b4b91a22d2a648c6d7192110a60218428884f010c21344218086108267cc6890c762a8e55185ae995701340238caa96db0b1435380cb16da0c22391c77d0e451d66114875905d133de344846a924f07d449385ae94671a242fb8a3299eb092c1a34cf3928a2af20a8c6870d1a0542678c0790cb133be31c86e2995b040427c85ac980f0c24656877909ba1d2460347dd8fba1b7a626c20d189926ee028804b137533b635283fd03b61692626c5d9195d20de2c285d50b410b9e2ad8c4c851f0b9c33782f08287050c171800f000a116c41b828f068d31de3de89c518ee1372675c3f9098117962f289fc8fab1dcc3ea442580861092606cc0d097533a629e8b9499cf03145554ce58b06080c2e64b778baa2dda407c5d50b0a203a671c48b087133861fb83fd1359337e2c285d507f21a8c6518cd70b4933761fc86a30b49336e37d88fc93531be443e405f80be01e44d4849b0cb2182c3324cb98cca32e433149c7938e16f266cc4dd0e4f1e843934ccd88a2333266bc7a10fbd3356442838b1185334e1b681d705dd) (ReplayFast.packedGroup 6 0x18fc2bd85f1079223444c1807b120e083437c8085126a23b435081cb06da0b1433182e905321dbc38982290bb21bdc4b18d0112f5021637c825e80f717c410e808500f60c6458440b3846606dc30e8455089e166c13188d10c9e1af42e985e70bfa258c12a83170d76260c0e7821d11da1a941b887e10f1e1dcc3ae8a9501a202cc1d083bf126a0a841b0822f07b61bec029817912f621c428d84ec81670b7436a8453010a020c1a0834907060514059800f04360c5212fc321126909562f389070bfa258c4c188d104aa17ac19082a11269095646881cf11da1a941b882c505260cf412a825e8bd7241c46885eb14ce24d22f5c90711a2073c2f546bd91a2073c10e861d010a01ec23f84850cc60a641608319120e08644c185eb86422b5c35288ec8433120404284850d6e171c5e685950431098e119821d0902114c04284850c86337c13189830bce1adc2e38bcd0b2a1bf410c42638c3a098a19fc1d30455098e4a7888d08a6115423f844f090a1be449a82b70cc6098c1b787cb197e11fc241819f0d8a1602131c3710fc21dcc4e786fd120d08ce459823305660cfa119c8b304c617fc1198af28793120424286b715d90c7e16283ab12b5098e4688263130e1154227864f1202253a131c5eb130606dc30e845308aa2d7c131891f063e24d41e4832311d9165e0c283a287930d3c2c286a503ae165c2d087e10ee61af218fc47f090a2832131c61d079222b4476831f0daa22b447682d704c60d02456c47f090a22b449a8a0d8bfe2832456c58503ae1a942cb85a10fc21dcc1b086bd84920c6c483459783ae1a9423f84850ba617545068963126a0c6c1958a7306c2241c4388977058a09241d58cf28793161430e848108a6115423f844f06960df41c188ed0f961a940eb831b120e09243b8876f0f7226dc2d385a1106e0fcc2e98963065629cc220851310e225dc655897284c70214041831b079106de2298455047a098c32186bd16be06dc30e85971166073c4568bcd1306322c3f0875d1a1e2bcc14c8319151a241a687c08500f62c2623f84851611322e459808500f60dc44768af306420b02456c8b30c3a11542f389830bfa258c12f837105b622b44768973126a0c5c09682a114cf0eac5a4425f839e1f843ae825f126a0c644838a8b00a60ca4438425f8eba1d940e782a1151a097c48383610ec70c5c47645eb8bd62f322cbc5ff0c3a11fc2428a0d126a2bcc18d8299120e0c8c47686a503ae0d84124876304bd098e22a844f130e165c131864f14ce253a584c2c10cc5299e240890111661bdc4bd83190be234041948b57120e258c4388c4d12ed24062fa82bb15e5098e1318af3130e165c480894f8df224d2480c61d0c7e1bf448385ff0d66174c4bf85850902120c459820d0bfa258c45687d7137e27142df85c1083625dc37586f7060625ec07b8c8a915b0dc4446c32111d91bf637c83191269165e4c1859708aa113c32782630bce2bca2cbc4550c7e177c0db8bcc868f074c1b889b914e90cfe23f84850bfe198a19ec1d314ce0dc2135c5510a7a004a124c2c505d1078628c85090849077604f888d0c8a34520b8c161023d027e1bf800d049209ac446809f115a0cf204fc88d06fe0034124826b013e0aac0f0409f911a0dfc124826b013e07740b8409f929e027c68d433d855a078204fc24906fe003419e809f1a1e0cfa19ec88d06fe092413581e18c8a09ca04fc88d06fe0924135809f02e3191413a409f801a027c14c888d129e165c1bf8007120209241358347037e07845258171067a055c2a380b91a3a1bf4471893d127e23f41628b089a3b1be449d4d0f827a0ab2446c37f001a001c480824904d6004c446813d1a3a343a68fca03151934760068007120218cc009430b9342074c47b4303861619dc1814d158d6e09ac124837f04ea06bc68a4d1b8df222a268cc76b023d345e35688f09a2b0924135837f04e6092400682ab03ba07840da837f0bce0ab42e688ad0d8e3434196494f84d60924006800712020dfc4a7827504e6078415581710daa32444a08547174b1bec4cf4ba18d5616141178bf7009a2e945d04ae387562b8a689c4c113ca2b0a571ca8d14062c4a4a7cd1519bd09ae006800712020dfc037826b129d278637b88be92af1bdc4cc434783c6255c13a42938d4a2b5a0b8c2e104920dfc1a0834702e209ac006800712020ab4149459785c22784124800d000e24041bf8597129e0cfc037813d055a2b8c40945978b2e003468981710559344e124800d000e24041bf888d0a9a004a4abc6371a25186e1628abc8b2f09ac17089e104920034003890106fe0a4e4ab881284d70924006800712020dfc170806f00d6004c5168597111a1b5c0b8874707920a4c14b826b0c35255e124800d000e24041bf82e103ba2b8c4ab806f0026165c446829302e2021a68ac64d0c72004a409c2730c8a204a4f0c1e113c1344e32580129a231bdc4d24d0f855a09ca686c50d0a3a1092685c46f0dc534260288ace9a0f0ed44ad4aef88a22bba096c5390a961fea030c06102593416061873d14b71dac147490186fe050436c890114b533fe06584be8ecf03243b34cfb87820cfa233c66308ce197a668c6f712252c1e1d08c2492bf17c45cf85ae85630ac4583472580da09da2f4c18d009a048a158ccff0562334448686f712bd)))) (q (q (q (ReplayFast.packedGroup 6 0x34a62ad8c7a96ff11e45bf4d27806e00ec578884898e30714382445d88d2348a1f8c5390a96131c638869b08ba0024009801107e134960e9874a86d3293c47c836911811d2e1fc87d913661d2c555435386a624ac47c4d23971618ec209802f156d321e35381d307f2321a690c6fb11e5347637c899e98031bdc4a0474598021d12274c2df0966043c27480b698e31b446384d1b8d5a259a68bc3ef1a2d341609f80b69a07152c53bc0090026340a33ac45d0ce910462088a7688ff11a42a943ef87de11fc6824d158d5e244a687c6ad1325341e35689989a0b0ca418c86669a0700443fe4cf38012004400987c299a70e0437146778bc227f2050c65d0142197a1f7c3ef1982179c5cd867716ae19ca660c6ab0d5e24425cdc6af11f919de3578cc88ce71abc356890a8ccf1abc43143ef86360fba276c16d14d50fbe1f7847f063a26a443343ef99a611fc33986770d52199c18e886719821ab41f7887509da2d5c43685d30bc221e458d854105d221cc3b783f91735337e356893899b71bec4c94cd388fe0c74520886687df0d2c1b18361069a216c42f886503ba1b5416e8d0b0dc614f431c83ee99831aac43d4cbf8a662ba2640c0c3180b150c44f492b85ca24ac6028365122924ae4958940910f32041b1834d110d248e4cc8359124532d64c88359124124ae1a6892a995724dc1a68920991714f42a887fa990324541ab888898db061c4444c5d9372169a5f3c54b15d92f360a08aec88a712d42278452963f0e0c1a14b0986ae227a579c0090022004c3f34aed80220024009801495c700240fb4ad786960dac50e88d2881f1044207845d0022004c1f54acb8022004c00487d28c97103c32585b69563004c3c34a698c622f9a533c36305d5295652a850b0219295645f896f145b268c64689909443262c1e4899a941b262c504c5491129276e4b78a291199270e0b08122879314041e449b1872e28724c3c54b16b1260e49c86b1127d1f563ea85788dfb1bf449d497f92da13ec4cb497b92f622bc2ea88bc92f7176c2eb896c87df004422e800907dd0446255811109d525de57c8b15114109ae62e84e480f701ec13541dd80f6077204fc07b013d0f3e03d83ce902701ec409497380f632d24b1c07b14d1256e03d89c2855f01ec157400980f60022008c07b0021125e03d8496900701ec40142ab80f60aaa009c07b00250ab603d82ac929f01ec52a493580f626c23a3c07b0e8d247e03d8a2c810f01ec04349078b1a18fc53043e584c60f92480c9a506ca24fa476c8fd0d6624fa297c8fd0d6a24e2274c52f09d12346527894106da231a459c893113e0d9444448ad9a161b8c2a485350f9618e4440488d86ae034233ac07b163e125c00483ee88ff1abc44686750d5a242c284890d08fe22941938cda911b19d423f86ad111a142418d88b6911b0c6c23f88b906321bec45448718da22f0241fc6f912251e3e27f850112d119d623f86af0d561aa43c7847f0d5620fc33a478f9222229435ec5ef0d8d19d618d88bc88ff19d423f86af0d561e3c39286af0d5a1af4283883f8d5228223c7c6ad0d561aa449f89390a0e2822384c5930dae334a37ec319121919d603d847f0d5a1aac33a86770dfa24fc49c89370bce28d427785090a1624ec4988c8d127a1c244a08b8b13860fcc1a58a9913ca2d52384c0cb0cea19dc33389db15961eec1b68773118e0bb431f81bf156d1bf635786ab0e4a1aac35786ad0dfa0c64384476392ce262464689948e13244c48585e716ae330237ec21d0e4a1bf435e870906320d2c1c6838f1206320444285e716ae341448647258632244238dcc8d12d91c2603d86fd0632240c48485e71386340a37ecb8d0d7b0c6448545ed814e04dc510810888ff1be423f45eb8be22d5a276c5ed16ad120e4cc84830219120655885a488ff1bec3568481090613bc37d86ad0d5619d433b866709da26744c985070a16262c4b480cb19fe2b6c64687bb06c2266c3b988d70b1a11fa276c4ef0cea19dc28885090a92262444b80cb06c62b6a241c99f0a122662240c6ad0902120c242c10d1331120e35586a90a82152424286c70bce120a242ca3514c625b2241c98f113a032c28083631595120637d86ab16c511fe2f082ed0c921c6a23acbe10c7e237222aca2911a5114e4c8889f0a9a14ec5f6444f8a9e14e42a587ca87930fe454c43bf86ee1b8a131c7090f35097e05d80c70e11095608081f08437106c26c4219905e0c22041c1210ed62b0a03dc47f090a01ec10d897f04aa24d4041887106560c9418e88b311da241c10c81d31306198414c8ae28107086c4bf807b107e11d423f84850cba19842e985ff0bce17f414c88b31306258c2c28053010625dc3588c4d083613ec483831711da1a940e9822f0ea61d543ad87bd138a269c3ec874d0b8216f463683710b4a33b421b82070c0e11846198c6f0ac21362041c5fd12c617fc45986c50d82045410d897f0902020c2418c5109ca139c4b984b3191a1d8c0894255843625fc03d848108fe120c2428319064e0ca4190865d120e0864459887111da17f44c18963189a323412a42198bce086212ac97718a225ca119c0f709bd086e03d847f090a17c432e41e7804a01720dbc1cb051d051610683028167079c3924085859a341a03dc233043a1204229845508fe1214059897f16be) (ReplayFast.packedGroup 6 0x27ac36a82dd0cea2c7c0a0855110d62d2a294c5290aa919d636a855103ba1aec16e8b21163e050433a4ba387fe12f25a8c5510a7a29da542c5510dc614f45424abf8b1e16c2542c63114ed299e4d38abe87c70b2c259421787ce0f8c4a48a9910d102fe35380bf18a6085a2caca2f049104162f7859502092986028882e94a7347c54949c9937e07aa3c1cae50825173e1c18d34882307743fc4213865601820d2c1a50425033e067840314a610422a9c0cf0806104428ac9e5097912ce05f8d0c8823033c62042178d4e02fc6054105842e1732030c0611aa6018449d8d1d063a018448682c5082224ec45c83ab020a28d44ce8b130eee1de44d387130966235c69c864311320d8c4e7899b13f635442f886890d7228dc1338a611326197c4b486510bb2106c61c44b3841a0a840e58361151a0a3c114899b0172176431d851512d11046030893b1a3a01844c5893b11720c7448683ab020a28d44ce8d530d4e0b145898777134e0d2446b8d3911320334533434986c22762132c7770fb2169203bc15700de09942e7855280c31bec60086fb19ca041451a86fb063a23f408284b30f062e8c5a882c5127222a449f820d00c202e406980e10ff201dc3528ac319c21da44df89c902d3135c1844077927a164452f85f118c9018637d88a9063a23f449f820d020a12cc3c18ba316a20ed448a83a1058a0b9449c84d307e6018449e86a503a6175c2c285a50fae26fc4e289c90612135c5bc40618a72152c5ac84d3115224fc10686d50a9e10442c7840b0c6a24c427b85d9083617c44fd8c0719a616c434680f703ee06c40078349150a01dc0b4806096a322a447e8a351272156c49f8427041a2c4c3bb87790ef6269c3ec87490f42229c49885fd16a202e40948ac3088a102c49e4b5189a6350c1f986a516a1229e27b85d90836229a5d1c6fb0f0624e425988a9063a23f4082868b0d2212b4363832514d227ec2fe88e3146a1b8c49e8931127e0d2c5ef8ba3139d168e2d1866b0b5127262eb8585138a278c3788b328f0712cc37d88a9063a23f408284ab064a238c35c86c70ba617f42f385f11262108449f893d0f060c3a372c5950dc926c62fb8a608dcb0b844f944b3820a0c7437d88fd115224dc25983b5122a1bdc3758941146a1b54192893f11c60b1435386e5127226c45148d510dc6231c49e861d1391349629e836b111126c61a5838318562222372c6b90d4e0b1451a86c7127e174c2f885fd127a24c421081d30b0a0c3c1fc8d2501ee16943f284eb136e2ccc24f86f10d0912ce37d8c010df624dc454831d020a28d449f8d5f0d0e1ae449c8ce5094213c445488fd058a1a9c58987770ef2269c4d987491a5a2224259893d0bae161459986e50e3d12ce6a889b1069612ca6afc8fd064a1b1c47185d30be217f43538b13127a357c4984d6387061b546b0c6e30a7a29a26afcd250eed2d7635380bf16b9357619288f89a271a9c06784031a25349627e8d248cf3342c371853d0c62207225cc1d30d4e0b141068b130bae16143bb8779134e1f643a48ac30cf212e438f4d5b945223626acca3511ed355e21287d09aab1544371853d0c622d6a67ac2e3027e33d40084d0d894a2b6a599c20d1665321e106808488ff075423f41058a2e04125f3c53917cd2f7e106880e820b0414277831d17be243449d898b11320eac286851d1a1a264c2508c871aa70c944794d518be2256a643c969117224344c586a706c603344da8c870ed2266c4df87d1162626725efc10509de0c7437d88890a1a147468689390ab62f7c672c32511c52f7e49b86a7126224dc45488fd1a5a033437787bb08361dcc49f8ac30fa224f220ac0cd1369041628b8104805300a420a47d18d6e17846a844b393b2231a131c263083d10be17184b2832315445ef4105828e0c7408a819112f2213448688b91276262c1d5850d0a3a343419286c30d8a264c4b488f30d4e1be44cf8d3911ae0a841b081cb04921da43b789ab137e1c4c3c688471626210c1ed8105133a08240c98d5100a20e9c4cd42959a72235a0f5c2cd0d9a0214672871e835f17342e381af052906460a384ef063a0454286851d1a1a0c9436186c50df624cc41988fd1152238c49b893912621a9c2ad81eb077a0eec6a9893f1aa224f40e985db1a4a1efc3aa87d114de34a4180822b00a210bc0c885789aa7083420d85d91a521f043a48c9683d724dc25086a7126222a447e8d53127e354449e81d30bb60fe469287771086080c2e6858303d5354e20d8b13182634a26a8c58d183a173400381af1639353e3248cd283df07bc17d4d4d860a0c1c081882e88ff100c2d2403180da055c018852b08fd34161d583a511f507960f282fa896712cc6824d4b8f3e10d2554c6a3155117ee20585fb088935163008d449a9300242094d3b858e34ea6a3c6a514e9351624c8446930f14e44c341bd847a06f26a1c93d14be14526a0c5850bae2da269fc40b0be611025a8c5850ae7175c2b945158be61452386c7e507f21c32377c6a7019a2d4233cc6790dde16fa69ec58507f207ae0f585a49a77311453a4d39872e28a469bc6d10da615445764d358dc6342c318853d15d9334e36a8cd294571a9c4d389b3145534ce2ad84d89a6300dc01d84de9a5f18ec2f985b083eb0d9c44141e583ca07d43fc4d2d819a2c0a695c63f1335)) (q (ReplayFast.packedGroup 6 0x305c4b48317121a29940428597100e03dc101874b132508f61c98d1c82331bec08c823d039e266c37c8d51133d08f637d83cd096a02244798119037e0c5c48683b9042621dc46b86f9133e34e43218a2911322e3c3ab8cd30da603442aa82cd06a211c41ed82750f1208f42764119879a12d437d81191a390ee61e684b501121bec2e788f28747187c2d04037806e1cc20e3c6a309d1046610981c707721bec08c85cf064622e40628185062e24341d188d706ce0a841ed878d0e6e2a744b48c61196e30fc4c943a3917206140a383930eae3544514899b0daa24941a882cd0746294c5b14757853228a432186d50da61b442aa8695964611c458c824f8522093a08cc6fb0772173c19181188b9f0eac08dc3171219046637d88b9077222641ca895112f2071c14a82a1062e24342e78d51124a266c1a782cd0d46294c4ce85e7146a13bc1d1818b02fe046c34a811900a629944b4877714e626cc58189928d2b13bc426895112f22cdc08089930a1625a42ed83a70ea617b44df89bd0e410e8e27783db07461e344c987370eae142c34a805312d11d2e51d899c8bdb1d4c3aa89bf0ece17b235fcaf11712048234ac123045e089c07b8101040608344c9899d147625a42ed8d511335046e06480bd0236045c41783031406089a316c6950da218b234ac9eb110919e643f88a114521b4c3688551178118b664588848bdb30bc5fd44e98bb61d2a259c2910cb10ee60448d20832306446aa43b78daa034219cc395150a05d62a88b4482a71afc274414987420eac1d2886310ca0b7436a837d19961b8c685852b164a29da044c1491276022460041098bfe077441a863f162e16c4137827712a6042434a8697048e01b4043817506720fac0a980b6821317fc0f485b1152e1a3c34b858f170e2d62044c213029224ec49b88670bda084c0a4893b10ce24dc27f80cb011222a4314831b151223f43b88bab0f7224e463089310bfe24ec25e8aab07e624f452f8b8b0b5e16dc4af84650b1e08d424e8cf10cbd02260a48089042624ec49b86a710ce13fc0658833126619e4444862d122a0b1c1da83b707720bb43b8873b0f722dac388872f0c521a9c06584b316ca042449c812118c22e0a33cc6a709fe032c53387350e7a24c43148c61151224e43b887b916c918b636a814907063582044c213029224ec4338937011217b631481bf0d4e13fc0658a2b0e6a17b445485ff063623f45d589b512721dc463087b9126212f41fc83f3127a297c2db45ed837e074c0e5893d14be231c6a885f1072e28dc2db85b10d8e22245cf873d087a24c2294c5510a7a2d62044c149126e084c433862915121dc43dc8769137e1a9c49d84ff019624b449984bf097a2d9434183f31272318449883fb0a520fe4454893d14be0c6c5c5895f11fa24fc0f883050422083c562846501121272294ca890ee21ee427f80cb097a1a9c5b2893918c224c41fd84bf0cf61a0c575873b0ed205b44df892d12662dac55a8bb100a622240c0812117f614a42f68333122918a631486d50da61b44443855116b118a61a58a290dc6231c6928a688a531b541c186a71aa21b8c49e861d067a323449f8b8d126105260a483998df63472178c5f10c7e16c434787470572254a12ec203008a08ea0e3c213148105260a481ab8df6262a0d4c6d5070619e20a4c2130df621dc4a8884d0a520d2c0a48d390702190c44c8b8f124a2d8436683a5058e1da43b889ab137e05b4408873b0f1a29ac19983db026204d40998299035222e42ff831b0cbe24343288255060a1bd44c981a70ace1ae453987c70d8e25a438284ef196506a613d887716c21dc439d80cb109a25444bc86a7054e2a7438889690c5a17f45398cb71326047c61a84a101f606ac69d414990ee0d2c06586a705ca235c3148899171e0e6419781490756243418d88b903962ec417889690ee217f453987b9180d052606586a7143622e42ff831b121a0b140f88255136a264c3b489ab0d7229cc4df878d0d8e0c141ed829d09de25a406586a7136a1dbc4db87710f721c5439d80fd01f20b14426895112f22b54659804f158a0d140e3820f03521d0c4ce845d133628841fc84a30b4e04ec12e814888bb11745c54a1b8542072c1ed8a1b05e118a61a58877019621344a889790d4e051c1c18629124a17c45b086cd074a0b1c3b48771135626fc0b6873b0f721e345358333048208fc620890d03e209545f789930d7229cc4fd896909de28f40c58ac5068a0fec3a18c0b153128f651e8cb319f9310642689790d760c6c4fd88b909de0a845eb83db02fe0d143a184bf1817128c25281368a53084c37d8877163e14a446b8d3914522e3c36a86d30da224945768b61074a0b1c3b489ab02da1e3453583db047a0a6459145299aa221dc3148b8f18160e841d583a5121a034416e86d51a1614a2605c6a7163e032c4cd81d705e226ac3c687710f720f6c15088b90bfe0c6c486825513261ae453986c712d213bc5534629828e173c49283a50d9a1a9c43b8b1f0196266c0eb82f10ede26dc3b887b90ed205b43148c0b117118a6163899b03ae25444bc86a70bfe0c6c48681f104aa264c539896914420fe433f84a30b4e18a43a24c0b8d4e2c7c06581d705e21dc43dc8c8d12d217f45398c0796ca264a2e7c6d50b9d2c7e1b18361052b0a5444c46758daa) (ReplayFast.packedGroup 6 0x7d418b890285ab1b744ed86d10da6151410fc01100122ac20fac1850542201c2cb81f483f70e541c9888f119a061415083db0f1226fc18b8903059a165c54981f592ce2d4c4b6417d8232027c0be88f50232064e1fc85010a92087c441417d822a12d407780d102fa0d442a481f482fb12d408a80ef01a20e940fd817d05aa0a0c36886d30a8a33ca0bec2cd074a1a8c1fc817d069a1524185819311010c2e2ed805306150d362ed8053072a1e14185c2a1069a0e9c44e8753146a26fc2848abd112d07ee0fd8317121d0b561ca8393113623640c28c1705421db20fdc1fb05aa0c5c31642d587f2140410fc0c5182e1cd44d984bc83f70e541c981fb062e22120fdc3f90bb614040628c170e6a26cc3ec8aad039e0c5c46140ef8daa0df416b854914521b8c68585350c620044004801303f603bc17d41f586962bd40c9c54503260f1437141938da21b4c3e5417d875606140628c170e661cd439b89bf13661f643c680851766087c1ed41498742341436a82d719960d043718d0b0a5618443fd4127869615240fa812680a3046404f84b5029209140c4817d0a360c7451a8051120625ac4b683ab020f2c4c4a289ce80a3091435382e50ae20b54429898112b2268418589110bb60fe44e78a3107560b142ca87690ee21dbc4d5867f0b12161c4df816d0f721c4c4db878d188e0c7c59d82090c3a014408388da80a30fe435382a1074e0f6c02881590326033426142d5848a1a9c16a83ab16261ddc4d389cf136a033419cc54911350b562ec82450d4e243c0e983f90b0a16943f08773051e03342a4888482fb12d408c809f029206244368119013e1a9c25a88791636176c1fc817d0ee21dbc3dc89b70b4a19fc2c2887b146a13bc25d417d848a0a3c65883108293046404f84b5029205f40c4c5f10c7624d462a417d813e046428d8a3502fa0c9447b417d82fa062419288e884c30a840e78b4914a6187416686e306fa03420c4c1190bb20b5435183f904c20d341a5818914521b443698545064a2d6a16ac32511e90a0e3718d0b0c6214d467942618bb208341d586a307f216141a681890c86334c06886cd059a02143bb87790f021f6438f82d50e920cc416d85a508fe0f9c5bc8b33050618240e2803b0ec1062619288c082fb0c7419288de8293046404f84b510c205242f8863b0bd60c5c49a8d57124e16c20a4c119013e218420488650672216c1db885f06ce0a840a4886d10de21a443c86a30bb60fe44a98863039e0d3443d86b7146a179c0f0850910ea1284166848307b606240be84b90c3a16a43eb87e1137e1d946a6806704c112e62a285350afa2a0453b44838f1227243c544098daa0df43718d0b0c6214d453b43b7872628a42a28b44869b161415081cf09022a32122c34d076e1022083ccd301a20cc4199824502be029c3af872f0e0a041c2798d1288130d2c1b1836111590f1631c85350f950c462a4885a861b29b46ab412791821b546698d0b0c72049a0bbc5491105049e29a8b5a813f0464093849702ee046437c834909aa049c43e88bf096a25bc516809f1226355c62689a4813f12d44b78a2d0be2014c64681190692135421280cb0d4e13d435d809f0b1a171c2e6865704060c341888353190a227c1e28a75151203441a585470e950f163b8876f0f721c4c512822707e60a8423a8a4886a706fc0e589d111b9027e25a8a2d0be23234172885902320f344d2840906960d8452788b306a611d4178809f03e60f143ff440982320d2420d85d9096a28b42f8805309ea10240df81cb11ba2c5c1f984599886352a204c05315122ec43b783d9175907ae3b48771138a1d34614417782321be41a484a109aa049c43e898512ba215c45f84b511f2125c4b7850100a6109418b89130756313408089a50d6e179c6ab89a30d46176c1fc8c1b018a02f4064889f081205dc09182030e661cd438c85cd137e160c34b81eb135e0dec068440982fe062c4178ca1053e10246388886881320bc39085ed04550d262b88482824f1be442c88bf023212d428d810d1aba1a9c25c85fd092a0c7448983ab058a1fa45508a0b17961a24346868b134a111c2048b130252049c09587770b02269c292856f069215ec5f6817311ba28dc05b84588fd3146c08684ed084e17f428d8c7e8973046437c88bf1aba146c086899912de13cc18e891307560b1425c89a3141626942ec841b0fd21ba461c44b98df2046445f8d5d12de0c74489851b021a266425c8a35134912e61d584f309721fa251dc45118d128865e584ed892a14642fe8441088e2bf420b44978a322f2c04c43c7989a23c21e2c497078a0f1c15684ed010d125e16e8b211862319c249849693d73134487495f8a361b1a4a9c317063a2182443c17f17f1159e3e287bb094213d426c85610acd1d5e029822c8e9732445c38bec8acf2d942b345bf8cfe16fa398c5370a8e180667a86d70021168633186650c6219620ecc06703b2012400f8b9889db126c332425987f216143c087d906620b6c12c85a489d31a242fa863b08e211a43c144718bea18ec49a85ae87731804509421b894213cc10d4275926a291211ec5850bae2e4a08cc6fb023222e41e684b501120c8c47941198df60f341098877096a022447983b9023208f446b82a106961be44cf837d072a034444c8b8f07b61e243c689bf0e6e))) (q (q (ReplayFast.packedGroup 6 0x2db219cc6a719fd07c61f781f0863f0dfc398431180762dfa02dc05b1a890c2e358880e85ab0dfc30042bd8a120432152c5df120d0a761938d0085170fbc423428387de210a082c6b7020909662a08be68437166c23a41ed8daa0efa0f0c1e1179500a62368028823319fc261408f985e0c1a028c119096a014404785f9050617ac18d8323043609d431d847103da0964152842b0826124c11ac2350cc9096647b8d590d6e078411885e484370a7408c8051011e0c8c18d85eb0bf2086c12c86b70b1a23845058a6306d2078414585e5040608c42d983f318861ddc18f883e84b3086c14e80510232023c18d85eb05060f344cb89111202096214ec11900a2023c195828310f61adc50581e10bca08c413a89a88507023c0288119096a16e42f58427053a09d423881ed126a0a0a14ec5b90232023c2f5842700a20cac14e89a9057a0eac16a86f9133225bc12a85190772298c52782370d12274216ac2c507561be44cc8abd1826307a15ec051063620fa14ec5b900a2023c2fc859b023212d42f584270646086c5f1827508e224d457282839476104c28c82370771086e028832302ef1be447c408f80a2046425a829d011e05dc4d0832b0bfe0c6c43c8b57121e1fbc4ca8427020202fc4b58c1f0f8a1df44238a6511ea034436a837d050505de0478119053a01442f7832316ae23d4195831b132a091443c890f0fde0952047c119053a01443518177048a17fc18d8b57011e0a941fc821b0a02032c15e851513690b063dc84bc857b032c280890b15521eec3b98b61151203440eb88c3053f190c669421b823201442ff8b5706360a94195824505820a7c0e480cd0621072627986a3136a2794554408f82320a7402885ff16ae0c6c1958177048a12d42dc8427011e02fc145886c817f17fc15e408f8b0a1a8c2ea83f905aa14040658c430eee1f943df879f1a4e023c1d582c5183e07c42ca8305017e25d44a681db039208443828ac5110e013c56a408f9a4e0fe42ea858511fe242c20d8a91043616f404784310ca61954230856485ab0fe42ea85850d46218c43a8595083613cc0eb885f0c860acc521865f090e194463c42a58232014419582a5048a0a2c28c8b4d132e096448842a590f60a9443642c18656218a14fc997166221d42f7895e82ef046414e8051053e0b0419585ff06362d5c191886111be23c408081770a0206140628c6b15510b0619188e911ee0a9628c8b4c853f046414e8051096a16e414f85ff16ae109c152832311d20af628c8495077211042348416854b046402885ff16ae0c6c28082a511be23c460f87bf13662aa40628176854b0c8c028429f80a20cac50b429d853a1be44d1429d8232014419586a30df221f41a484a109ea0a74065831b12260eac1628abd047f08fc3bb429d864623e2145c90312ce09661d58254847f26cc25f4229858a2d5204fc4f31551014608c84b5079a027c0288059092e062202cc5f10c7624d42d88d510a362f2c0c4849500b101460288119013e22ec1148115047e228c06582590ee21ee424b88af0a022a9a12cc24516c22a24068821512ed08fe114811500a222ec08c809f096a125c07788af01a214041fc86cd0a9221fc062823f062e28d45e588a5117a25ec16687f7116e1ae4258828b06a20964450428b872628a42a2887084b3161416680c5030a0e9436683f90d46076412c878b0eee0f6c5f7808514ca0a9414e820f01f222aa11fc0510232027c2a4887f0452045424b88af1176142445b83f90a0206140628bc30f761c6408f8101062e2292114c0510232027c42e8229048a0c94451422980a2046404f885d063a229428d88bb0d4612d451a8bcb117a13b42c288af12f60fe419288a30b2a2be44bb821501a208a443f83970cf108a6366805102320c7445282c50a360af406680f715a61da44f1849f094222dc35c84ea842b334c2a286390a6a2f020bfc115092d014604f811900a214641e6817f154217dc3448429092a125c6a8863b1a5e0166223865d0cca016413381fb85160b020bfc11900a2146425a8a2082fb161410a40518232027c25a818903f6046404f817d00a20c2c0688229111e05fc466839705a905fe08c824512d6074c544876902da1b341d282c706620ccc3b9883912c2032c3538571096a286c11f817f03161c2c1a287cd0e86302c69d858512da2dfc51a85670a121d8a114c119013e05f4122805103f625ac0e98a890ed205b418580d10d9a0e94163833106661dbc4db87710f7220e44b080cb0d4e1b740c281310452286414f82a70e161fc419c89cb14690ce60e986a712da25ec2c283470b4a18245f9430b83f6046404f80510dba1b542a4888f030a08a44ed8381119908a60fd8119013e01440be896b03a60914544876f0e261dc439d87690f7a20e406586a7096a0a8450d83ad075e1bb437582290b7228d4277850917ae1d8c5bf8c7a84530eb40e988391286258406586a712da25ec5fb822f04522e840268207094213d407d84da83f7046404f817d048a014406586a7096a14046468053031207ec06882c715aa061419c41fb8daa1524141889b070225dc642417d8232027c25a818902f907d63238b4a82fb014408a8119013e12d40be88e901de03441d281f506960d3c16a41f5896a045407780d103f607d42a4888e83eb0b5408a80ef01a2) (ReplayFast.packedGroup 6 0x62e0c5854113f2062c0da8541096a06a45c784c90df622e4479899b11322c7c02981d305c7030c22641b583161b541be86e30c621bec12c418b8316345c02888b511de0d9c4b2418b862e19cc02881ab022a03ba0a4c10d00b20e941d580d1031605242fc832306c21ae41b18b570956329c210858d0dca2a0c4f982e307d9052602c810d074a03440c58115079a06d40a4823306d20cb21c1c421194d0da625585070d720b744f9858d0a820f5a119c36907de1aac22e88f6836b016408683a501a204541e68149065a062c0a48d1706d21aec16e85f113f618ec6a7854b0a72132c26385b70b5e08cc0da8ae286d301441e688ef031202220c5c3ab03160c8c1b18541063633221b1c40107de014410a43619a2e014437d82150a820c6c4864215863624220c5c115079a062c0a4836111d20fbc028821512c90d8608a818b02920f3437d86e707a20f4c10a805111de263445a898b03a6176c0298549045e22543aa80c3134e0a3a10ac5070956150435c86c7065a0b742d489f30b8a10820c5c6fb0dce01440c589650a8225a20c5c36102921b9c02883d50df61b541d583a106c6062c10a838300a60d9c1b483ad09f6030c22681d3162a0e046ad4367931a074c1b3418b86c21bec373814906c601441e983d50dda0eac57c83670a9e123c02983af09f61134061888505ba062a247c5411171062e35d8053075e13ec335844d0186226c44888990316180444e444d95760a3a1d7c053132a225c35283a70186320c3aa4367879a22d452589890112014c27d8549190a22521b1c0510756237c45188f511d6209c47888ef11e61aec16e818b0c0223da0a4c3ab062e0df40a4436187560e841a583af1a2e01441b0836707060d8c1a586d5145222021b3c36106961b5451488c086c30d841b388ef0a9e220a1d7c3ab062e052210ac8b9042a22821d6c54111310da62a08992862b18ac311844c84671b5c497418b875a0ebc1d0841b09f6014c2ed82330e661d4c3ce8435086e0fdc15e82a703162ee215ec7170f5a123a119c3a1083616143de89c5061616f410186f304660c52086c6f9174a1be415e89910a22043437c857b0bc20af44c88059133218044d282bd13220c6c489810112de13ec1d58d15083618443b486390d120c8c37788f906d20b14145877b0f4213743368c8105d518e615e89910a2227ea2f0c6f9057a264428880590bc204344898639117d178637c82bd132214442bd86bb13f50af602882bd1a0d16562838aae87af12ac21083d6899316544b4859509f2259a170c6b70bc216342e381af183a16c42d984c905c21cba398c96913262434626899c8e5f182c34d87238db2103a377c1e913a11af635c89f68c2304044df87bd0c2119d61f780888c5b23bc68b80508af71be45d286f90c5a268c2bd8675117e121602c85110d4a0c6c4898c050756030c1b184170202121233ac62d0df2268c4b7857b174a1444242805900a6074c35284fb190a3012335cbd3171234c2316c57b0c5a141c086462d8df223e43168323117d18b637c80590af618b44898ba50c7325bc4cc8c4d0c022692316c6f9062e23e2308cca9157918062888a348223141c35c81108b53141c25583d787ae31422cac50309f6264a2bdc57b0acb0fbc2b2457b8aca05dc35786f91721159e18b8cc116a619ca2b2c0510c0111fe2c78b4e87d700bc1f54353894212ea1a4c6cd08fd01662d4832b00b216542d48349079a15941f782130bde28d437c857a869316542d480590aca0fbc1e682130a8216542d480590ace15941f783cd042617bc37c88bf063a244c1d582c5041a2c4c3bb8779134e1d244fd83490d121a2c2a1835311660a3c17480b90cd6134c2058a9b12dd159e2ca85a900b215942b383ef079a084c37c85411345159e2d4832b0b2a16a402c85650df2159c1e685ef0c21185e0258a608c230fbc1e68213146a15ee2a089a48acf1be42ca85a900b215941f783cd04260c742b38541117d159e1e683ef042615ec2b38363048a30122b3c1070acd15ee1d585678a82244a2b2c6f911f20f342b2854104251596357856680b30f342ca85a90aca0fbc10980510af61be44c8832b079a01622bdc3ef00a20f342f7831d1212084c4c686f9132209142bd83ab07de01444e78769137e2c4c51a898e8c031be44c845658b2a159447745ef8a1a146c68b82128b5316542d445ed8d6e1af22d4c8610df221f452083ef00a21504439459585ca15942ca45978b0a1c8c5494595864a21cc52083250df2150443e45898a9a14ec16a457b865622d22b7c3931451159602886af0aca21842b3c31d11bd159602886af064a0c5c43144f18c4a167a276c9451585029e0af80a7006d12e602886af08030c6c46f41bb8c2e06ec2cc41d9880212f2084c2b30211030606081d888eb175423a42a989f20aa2236c3ef08d90d1e352834688131acc20443db89e20f6a1e2c4f1078911263528448821307a408441d987fa0762241c6b1114d11fe1f78d3a88eb1a8c69e445588aa2642154c0ff05510e0e1c18674819f1a8c06743e987d22fd2236c4f10ddd0cf6352833c88630fbc50042898d6a0a2220bc3ef129506a62a781a88813175c59943db8d4e34b21e2c6ad1a510efe35a8bde84ab1ad412a43b786a2165a149c1d30525043637c810c861f1764187434d87de)) (q (ReplayFast.packedGroup 6 0x14e45e043938d421a944d1416b8c6e2afa089c16f022605ac0ab43839a3226d21b4c5850baa2dba1b1c98b0a0e264a1b0c54d0a762bb2129c253066109ee13d89b484eb076c5df417f820210c2074c545019612d413a817f037e03a431d89350be62a8a122c24519590d46062869f16c90d3e4cd8969191a22e21a4c2c5058e23ea1a3c63116bd0b5635a8610822f1da43b887bd0f72045a0bbc6cb02ed045e25086b10836137408b8b6485a72a4c61b8b7c855f0b1c56d42a788d2191c52442a1913e151c4cf429588f608d20b2c4f509aa349c5c48ba882c305940b0417182b605c20b0c15b02c22cba148c0cb045213d413dc1011a31098615785ff0cc909263b188b6848b1ecc5b2423588f231ec4ba41ef81ca07ba0ecc0c903b108ce09780aa84630b4c51c421598060fa42d28ca50b3d064e5ec85b082ff18ec49a84710bea1e0a0bbc2c7188a273205fc6d119e5016e00580030ff9016634085a6805f00bc02c860314e600bc02d8ab90461016e37d80bf0462016c0bb868710d609620bbc02f0a2605fc02c405b873200bc1188513084e016402d85fb02ee144c0bfc6030d8d016e118802f0a26109c02c8603017e12541dc805b0882015c11c8237080e1994331860b0cb2193c148854308e501660178c61079a016408a817f065a00bc10a86bb192505fe01782150a2605fc52b8a3500b204540178215084e027405f831702fe064c37d85cf133626744868c930d0e28a413088d6813b144c2fb809c842b00bc630817f06d1069e46d81dd05aa1f4a0c9c17f0731036628985f7013a10a454f409d88161114220809d00ba008c0108c2c817f00bc63081a7017e00bc02c80d9046a08cc10a8d2103261bec4c9890d13360eac0808245128a0a2a0c9c5130c06064a122c34b0d4a09244da81d70186235c1cb889884670c8c06cc02f00b204541e682310a2608cc2fb86c70d7603645194233805e08c428980bf046a091469086fb017e0d2c45c899b121a08cc1d581070d6e2672122c1a7017e01641be8393072a034437d834f117108d601782310a261aec119c6c70bfa00ba118c0bf06d108561e68d17011218b20dac0450fb206ae5c08444834f02fc1cc41939572102c3638427088a05de11b8a32821b1aec19640bf805e016408a810d017e17dc24a84970c7608d413a40bf805e04340bf85410a322d343018b57084e02fa086c02f0a3205dc0c9817702fe043437c8485134505fe02c817f005d05de2b2810d821a15040bb4193892a078469f4177832605da086c02f00b204540c2802f00b204540864193805e016408a81858646125a086c8ef097201443558d1714ba0262077c515051d02a607d8562805f0434054802f01de141c2a08ca7029317b421040ef81de00bc0548149021a01640c984c90636348466d86fb121a04040c2854f1131064e0178541021900be05483cd01de00bc1b186af00a20ebc0c5c5ff16ad00be07780a9021a0f342128d1700a20ebc0c584e908e209d401789350462104c2f28a3a830b0614061843083170f3468b8051075e23bc02c898914962824061821502022b22077c323015302a40c586b901de049e28389fa81df02a40c583cd01de17ac093805107de3482077c0a9031604342f5863b1aa20c5c17a8ab7198201440d540a98152043452b80ef11460fbc13d40ef8a820c5c45a88a50d5e0142054c18b00b204541e680a901de064c2838a35065a10842d4419381de02a402c82330df6046a093c8ef07de0eba08dc99b1316323447940ef8152062c0778507146a0e0a077c0a90df6262c02886af023502a6086818b0a122d5c51a85d301de064c028854100b2052408683cd149608cc029812701a21b344c688ef108a25c44c781d306a232ac1638585068e0d243b4876f02da1c4c4db8a6b066608ac2d286090152148c0d38c6e83270fbc3558d58824f014c36e86d50a92049c0c983ef00a2263444a8185036a234c1c08454832723d40c988ee846723a44b283ef00a103be086818b16ae174c2848a3500b204542b38541062e01441b0896501de263c48488d300a603441508ab2824f0914093418b821a01640c5823301a20a541e683a51a2e014415383af07a21bec1db43d1946a132c5c543b78c7617c439886bb13f609642658a78874b0a9c6a8831707260e5437d834f9326226446b890d05420eda153c541031108ce1198295916e295c356827b80a2150445a423384f608cc2a089f90a82132425a80531aa206a46a7834b171e1bec479889911ae030c0e5844c84f70df46a8418b8292043402c818b01a20d3c68b805104f60e944b2427b869e345c028827b116a150452b427b869e014c13d84c90df623cc4cd81d30d4a0a9c64282a105290ebe04488ee84f70d3c68b80510d9a062c2a0827a854f074c2ed8ba706a109ee02983cd11de26344c48971129232ac16381d30bb60d4427d87690ee21dbc0b6873b0e260cc4117822b04f60a9c1ec81a7196603ec091435183a6351a1a7c34f06a20e962a089f886a30d3c1d28a5700a6153c5c786fb133622641a881b511ae0e4c1d6ca290da209621d2c541069d0d9e44b8885189a22721a7c367069e0da637d8d0f00a2262a1b3cd1b00a225921a7c5710ace014445a898d00a60d84469834f036a061450643618726151451486d117d506d6150856d074d) (ReplayFast.packedGroup 6 0xae47186a70bd624e435684a1096a072c4638549128206fc2f8883508d6160c17881771229008635384f3051e045c5d84007805600840168149127612c42748931000e24f42f8847f0b6e16cc20385eb0c7a1a242c68939001227ec49f851b0a22219c49b80b31152313447e83170a6e03c2059c5eb12720c8c18d88e311fa2344013c229031e307a00bc317098d001e00388e301d624dc010802d029224ec2748931064a219c28083f90172039444484bd0f761c643d889c503c2005c499892d062e23f42638323127222a435c850918fa014c5f28a35093e048449f84750812071432a8ac4800f00840168149127613a449884b10056001c1a588d11166036c0738867126e323445480b3152e18cc29b8008800f0b9425889410d3a166c010802d029224ec2748931004e00ac00b80070172046449b80e701c218044448867127e16142ea850f0d8217fc45481d300a60a3c3b78713136e08bc1b88d4105321874463827704e20e6c19a8337049616644f8853f1015143e300893f0a220fbc4198933125a1b1c5ab86c90d7624e447e810109f609ec20d8caf058a105c0c1820f19b22f6c254870089d314642ac4119823223f418d88a9191a0c744334119829224ec05c811903a622a42ff81c916ae24e208cc0b9058a0fe425889410d3a0bbc3b887b9013e24e408c80b9029224ec28a85d316ad12c60a4893b005a008401580b9097212c4471862909d223f41628541126e143c51a893f0b0a148c2ac893107f2175428a45598bfa30ea291c8e303a622a42a4832b01e114563528a2f05dd143e28c85091262072449c44e98d760c7418d8a6310ce22a44988c8d0a8224da258c02b005a12e40a4893b01d624dc18b8325030a24c40f080b9098e24e435c850909620bdc63e8a6915fd131e192886711fa14041fc86a30942040460d8053048b0c8c4544149805a00ac05c86f7128212e40a4832501d60394433893711121a8c18b88fd098e091449c44c7864a219c630832312622e5c45441498ae2238c1f782130dee2504471802b005a12e42b884c71112238c35286290172219c0788187091e23f40a4876b1369131e0738674829323f44338571017222240788cad029224e225cc93d14be17c42db414998c2141c65381490659123e35d831b192622a449881d300a6140c22644858ae211c625a867488ab12d42b884318cea238a203c5f1162d0b6616c8a46880316444e840b384a2287c05943ed906a2d6440586d70c6609cc15c874687af0c941eb43e98dae1c8a1dcc8a910ce125c51a8931073f313449f4397922a0e060df8379076d0da65cd821285f331344c442698ab6137a11bc1cb058a08345858a8683ff282c18c8511061906f6166877f0efa0c141988203037907a629c8d0283bf0b1c0eb835505d106ce12582ab04e506c61bf8963048e33ea0aac7eb0f4a166c52f85f118520f4449f410d8ee6037e058828e81bb031465640b18196030c49b854f111102be28b850710ce313449c40ad815a02bc058893d0be2043406f894081a717c406f40af816224f405782f911c60fbc01580d301ba1fe40f182130a820e7a058c0ad115202bc17c88e307de00ac05c859b03f207f4133826902aa02c4109860116ae0c74332893f127223f424a8ce1083624c20aac0ad05f200ac2cd80af03f207f445488e307de02c410980b90a2218040f085fd063a24fc49888fd19c20c3c20d80f70d7a24e2058c0ed072e06ca056c0ad001e02bc17c802b0656055407640ad80561fe406b80af05f202b44a0839f03d2099c134893d05f2238c05c80af069606fc1478769138a0fbc2ff86f71276197c33284950c022d5c3288931127e0da449c40ad817202bc1a582f911c606fc1478769102226fc01587f901a6219c05880ad07de06c413382690702245416385ff0d9a0c6c32f88fd0ca20ed437a8abd0ab224e435c8ade83630be401581ff0bf2037e31d84d1099a037a0a8c68913f502be17c88e3015e24f41f7802b017206fc0a888a903fa06c40d980ed116601841478769138a0c7430088fd127e041c37584088367250437b8543127506c647183ef0a82084c2a780ec82a30cac2ff82f911c602bc49e86a507de02e40df886702a224ec2888b570c020c6c0f08939127e23f411b810115820ee43b48931137e1ef427d841b0baa186c26f86f318ed0546057893d0bfe0be40158151001e07fc37b8941145213341f6415190ce0be447186a5005606fc3fc80ed034606c42ff80b9063623f456087690ee226fc3de873b02a2165449c4151858a0fbc05c8833126624b427c855b0202186c26d8a650612047c09083a1050a0ef42548915031a05443888c930e0a012449840af85f2238c01580b9037e17c40d981e903be231c3fc80af01a6035c433888906d60a3c3b489bf1aa2250437b893b063614445ab89fb11fa24e4080861b14ca0e844658914836735441f4894111520be447183ef005602e40df828f0ed226fc08680d30a2e1fe40d881b3042618044fd831d127e1a1c47e8b1307420ed41a08914821b0be437b893b0a2204344fd43ed8d0e1b1a1f4c2f911c600ac45988d101ae078c3fc43d981ae1fe21ebc21307de238a1eac5db16d10f4e25084f5058a032c56d43b7927a231c0e788a8875f074c11743ab82b6270a1d2c50f092a178c2138d3e8733))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df44da8121023e186c3148893009e056c0ca40578a82150c4a0888911661a8406189b501ca1da200bc017092a015c0f08497088e08e465f405798e6015a059c3ef0b0a175c4e3837080af24dc433805709ea318449c4057802e061447e88e3126e1a9c43380cb092a07845ab8447088224e402283f30202128460d401790ce20cc499892d1276005c02b88e3062e0c8c51a8c6111fa14bc454893f1272109c2ad820d020213e4222844707e6121c0598937100a1f143df87190efa26cc2f48309028a2f6c33782cf07522892059c4f90202156c600854f0a7222245348187129e15e41be87cf166a245202bc93b10ce001c33a8c9318c21a2c35d893909a623f427c840b127a1a9466189410c52153c0588c6d04f5005e49d801711c6015c55c867480af03cc02b893b002e238c003805d04721b1c345867509a610fc5748539180102b627f80cb0202306460740579276005c4718057065a1aec076401790ce001c18b8323146a318436388fd0a5e24e4346868b0ab6040427c80f300ba009401184d305f624dc53786f70f8a250438c80dd17a1001e0038017126217f405980ad11c60c940c28317064628d46308867127623f42978939084e034c02e80f3813601e424c8cb881a704042ad80b9088a134427c893701a6289a056c017126217f405980ad10ce04a4079842914260f5a079c017126217f405986c6815b005c4988c61015903b66498674815b005c49880b9127203b449d867509f212d40568c9301fe1aec51988fd127a04043528383082e061c1da8889122a06a460040ed822a0b9400380ed022e03cc07881091272045c49b8017126212542fe80b314c610a435d844711fa011448d4117802e24c4059811681db24e400b89310172245408c80ed126e02b41d28c93127a1aec35288fd02020ed420b41198c5224aa08bc4950bfa078463a40ed89ea128415740b3802e24c428985190862005c4988513126e142c49c85191276147443384ef0bfa02e418b88fd0a5e0404059893d0ab6034e2508a6f165e1efc0c389b3138225045e8895a8167005c498850b12721474433831711fa144c49b8519127602e43518cbd16c9005e00b893b085602cc49e85f1022e0f5c433811914161b1c49f80d308421ae435d8941127223f462688a90646238c35080ec823302b426784b91801045e00b80b3127a19d4471893b05ee35446004105862e10c206bc3ef042502ce06b80b3062e005c21840d781661aec00b893b085602e418e831b10ce22a4281805301ae141c2558a35062e108447184eb01fe074c07b89e9051d035e059831d10ce0c6c45480530bb6005c49d850305fa001c05c8833126624b449c810511c603fc0e9848f051e06040c3818d0ee21dbc444873b0e2626dc06b8121075e08ac3fc827d03461c4407d874f02fa33b2082c317016702e405988e3020a24e42638937048a0c9443388fd189a24fc2668a34820b02cc47183250b3610ac0878105126d043e0888507146a1082082c0b311c60c8c454832510ce005c49d80b915560fe402985db0a061eec3db87190e5632642bb8438816710ac35280b3127e1084076c3ef11fa005c49d842b01720f5c33a8ca710ce03fc49c84c9136a106c08087690f7a09a2059c0b9002e00ac35283ef11fa24ec21580070426219c33a80ff146a26d428387711272109439d8cad020a0f64444402b85ca0f5c1964017817200ac49e8017064a0cac28d88e311520c7447e805f146a24fa02fcac30ede26dc38985db03a61a942c28ce1151610b42d2401781660bdc05981e110ce017c49b8501005624f41fc86a30ae202e44198933002e24e435c8509062e2d5c1918a3511fa23b463e85d305e622a449f849f041a014c2c284c1183626bc3d887b701fa1c643ae89c50e5626dc54e822d0872167c048828108c20af200bc05f126e00ac49e80b9002d02ce003805f11c603cc07880b301d9042618f80e681db017c49b8867005624f44718c8d115202e40c5893903920c6c47e405f90ce00ac49e8571000e02e441989330a2218040f0893f00be1aec18b831b11c622a407f80eb127227dc087854301d903fe0038629125622cc07380d7082103ae20d84fb00a6074c1f785d50b0a113414787690ee21dbc4e2873b0e9a1c4c2de8121086a10dc07f83f701260a1c15e40e78c52234202fc02b127a180449f85d50a22078405688670856001c05c88fd022214bc49c83b9195e17fc191820311c6150402f82b301cd017e02f823a805702e42f58939005624dc28880ad0a8218044fd893f13061a2435d89d111fa039c471832506460ee2073c41b12821a8446889b50ed226fc4e280e510ce0cac45485d9041a325c58940e58f7a13ec08080e18c221bb426f402b8bd624e42b880b9106624cc25a84a109e600ac191832b0636238c356886701e223f43538101028e0b1406d891b136a09ec12a804f0ed205844df8bf10329036e1a5862911a20424495402b896a17ac49c81e1085622a40158325062e219c47e87d1073d00ae45485eb127213cc25084b503c217c421580070172238c353802b11fa1f4449f8c4d10ce146c4fd8cf7037e1eac560402b91c622a425a85f10856001c05c831d01e603c4007802b01b62c742c681f70c7e151c0c940db863a219c45485eb127202e449f8021016718a4468831f1255) (ReplayFast.packedGroup 6 0x17f401589b300ae142c49c84a10d462e144448021127e13fc2b884b5000e20d44198933125a23f42978485020202bc47187c50f7a2d941c887190efa1f3c06480bd05b217a40c282fb03de1fe40c489150e1204fc0c0807702f212ec1ff818b06120e74181418b817a032427f8205105e0ea42ae87af091a15e20c4c2cd17de08620c2c101126624b416182d7157a0c2448a83b3105d042619288670056087402b84ef000e042449e8b971112071c0df83b707220bec349815b8ade3002084c021127e12d4215845d180100ae2b88021127e1adc10e8057000e1ddc3df87350eaa1e7c08288fd005602bc47189390a1624c40298ab511120424347869302b624540428203154a05820adc21d09de0dec17d81af0832138c595842f03ca24f2084c021127e015c00381090cae0582084c50b126223f425a86b7043a04243e885cb127a080c2ed8085072e08aa084c4ef08321384595893d0b1a1a6c2e482d70406021448a4105896a15c408240af997623f2010c057000e00844718325062e219c47e820d0212056c49885d900a602bc62689371272142449d81850cde0b0c34182cd122a062439a8755156a08ac44481bf13bd06264d98b8502c1061601088e3062e056c0c288fd064a219c49880530bb208340038933125a1ddc3aa8a93027a08ac13f81bf1842231c1bc83b51229061602b802111c60c5c47e832510ce056c4988c4d1272142449d80af126e042427789b302fa06040628b97097a24f41f98d5105ea12e20c0c529111105f6600893a82e7032459e415b82120084471831711fa08342dc88ed064a219c02b85130a32142c49b893b1272056c0b0c8890a5230020adc4a1020203743998735137e26cc184866f170904a62488c6682130084471831711fa0834192886700ae04a436886d70c1e18544a089150cbe021414c87790e26042409ec5d90ead04a601088e3062e23f4192886700ae04a431886e3072a04f449880af189a2ed4666413d8a26146466641298042238c4a0831711fa0c94433805702521424661412992723134084c9310a32330a010c21d00ae20d41728021037e072c0e988c7127a045c3478109069618a449588b313da1d1c2f7832c8213015c09e802103a624f40df81cb118e101c1f98057021204a449881558a2619d2094c057004206fc0e9893d0396231c20383f30212045c2c1863f07de13bc21585d9083604a449b85170c96219c02984350f3a27142de86510cbe197415c849c8253015c01081bf03a624f40e588c7080e0fcc238810989de146428d85111262219c49b85d90836014c22c402180ae026c4988129027a042428d851110ce24dc06580208213015c17285ef1276026c4988057025204f426a84ef106624cc49688670a3e055449e80a901be04244a040a98b0a1a94029841b0bb20fbc3b487710ede1ef44e2874d136e2ddc2de8d09086e20dc67682070416181c24480a882131a94433893b126217642778833126624b40ad82e9051e0b1c56680c3122a189c44488c706fe04220adc585083617641f787690ee21dbc38787bd138a1d344db861f0c4a2ddc6848ced040e082c0544155813624c402b8129027a12d402984ef106624b42cd810d12821a840aa89ab03d6203430e8c9a82ab1a84029841b0bb20ba4147868305920b2c06386ff0f26052421b8435091210120a4c3ef0f3a1ef4699410d80a604340aa41298136015c094813d927204ae28485070ce904a6314892b01ce22cc0ee893100ae20d4094851b0a22219c49b8c4d191a23f449e82f103e60c7c3fc41298c5224ac07388b306960b9402b85ef021313540ee893110ce147c626858911fa1fe4036853b016f15341f6409b80ae144c28c867480af20cc499892d002e0c9418e832b11c623f4454805701da042449e85eb141607843638939127e1a2451d809b12821a8405b8117021624c424a84470cca04ac31785810a4a2d6208bc1bf03962744463410b8836176410682c507de0ba43b4876f137e27143898a930612170454583bd0776040c2c589ba816f005c19288e301362504350831d11fa0cac4548109127a282c49f820d0d8e015c07682c5053202dc24a865b126228dc2ec81bf0eb102de14c809b1282042449e86c70d161a343448a0b127e015c0f08017065622a418e88fd064a238c0038835022e231c4e882ad03c607cc0cc87f90b02042c0b980b6822f083416281cb150e08dc3b785d90e2624c458782268137042449e8a0b0d8e1a2451d805703c2005c19585410a6a297c4ad818916b228dc24a8ae9088e29fc133809b03f5042600b805701da0c7447e832511c60b141f7832b11521a944e78769137e27145ab8a35127224fc1068a930b0a2df4204830909ae03fe37889e281db0c944718007106a0d2c314892b1166039c0ee819b063e1fe403681570a8e14dc09e8b5910160ab4319827280af0f5c00bc867002e24c402b893b0a0628d4363893f0d521ae435d893911fa040420d8c4d04d222a43e283230e32238c33a86f7128203962a780b1195a2222069c2c507de0fe428080cb106624cc250809f0202306c3d887bb009e26fc38c861b0612047c0b882850329015e2b880171262219c419893316ae28d4363893919be24fc35d84fb083623f408083b90646238c1628057126e032c3538c1f182a1f1410887730e32)) (q (ReplayFast.packedGroup 6 0x2d02057c6270fb902a635287d90e3e33b405440ad8ab61de43bd87490f42120a054c4a9094e30cc63784f081131bdc4c84077871a28a2015c02b0fe62c22015c8f906be220a014c0c300421a9435b854f112e0404014838d06ee22040f280d080531b7401486e308a6164c30585d080531b7436884528043153c44d401784420692003c007002e22a401488e3064a0c5c43388fd015e24c4029802b004224dc08789390a5e109427d8c4d127e1adc2f38a7d0c0224ec03b891501520e0404440a98c0224ec2f386b706f206bc347815a811322a447e8c4d127e29f449e8933125a231c0b0855b020213ec2ed8053030e279c09182a30e661ce44df87bd0e26312426d822b077a19b433f84a9018220ba03bc10114ca1bdc3bd89410e7606040c38122804300ac49e802911c60c94433801711520c5c057893100a623f4010893b00ee04241db85e7013624fa010c02b127a1a8c01488e3062e005c454832510ce02bc498850100a623f400381e1011224fc4768021041a313436086c51272026c0df8381076e035448a8889059a0ed40628c5b0d9a165c07b849f09d5026e2c283f90d46176c2408a8a811300a447181e1062e005c454832510ce02bc498802b127a0fe435185010bb6014c47e8007126624b435b85e716ae159c49c84a10202131c06280c9017a222402b891507020b5c1bd82fb035e160c2d289af0fae1c643ae87bd024608ac1178a6f02ba02444174057820212843518a650eee26cc25d402b8052238c18b801711520c9443380af126217c402b8021127e00ac49b830d021224ea015c51112760f446004029802e22a401480b7015224f42f8805709de1b0c01589371926145c28885071262219c49d8939021a3002015c0a9127a005c45485f10136245416380b700521a9c04482e9063a1dc44d388670f7200ac065893b0bd62d9449c40a9802e22a43528089063a219c0548937191a0414498893b0bfa146402b40a9802e22a405b809b122a0b1c01486a505d21dbc4db876901121aec1f78c931262176c056893b01521b142838021084a24fc53e86f7130e2502054c6a501120c7443386bb192624c41f78017115202dc04d8915058e00a417487690ede26dc2ed80ad1276140c0038833126624b451a893f0b0a02a406d40ad800e1444300893f0b0a16941f9854109a6250424f86cb13c5026e00b88a9016e00a40038833126602b444480b112821a84044831d0d76219c061828f01361dc43b789310e761ee44db873d1276034c49e85db191a24dc2888601127e161407580db8b4a27fc49c40d38bd627ec49c851106a224da05bc1d3127a17c408b80210b1a24fa058c017115202c40e981cb127a353c46340b1815a2224058809b8bfa026a058c017115224c4058893d0be2015c010893f1716132c22e40b18052005c45486a501120c744338c8d0162037c49b87710a821cec39e893a815b02b46b18940815b005c45486a101120c7435d82dd10ce02b406986c5004224fc09580b7084a29f45ac86d901b61634293869a81b724c449e8c8d0a7624da069c6a101120c744338029002e22a400380570ba617c42f385fd127a24fc2108931191a24dc06989390a8616a2069cc8d126e014c2c281d30d420fbc4198933125a13ec20d818b0416081c5ce83f307fa134c24f8543127602a415488e70292342205bca6302a902b62a38cc2811300a41728017115223f419680890bde015a044c5d30be2179c2fe893d127e24c40e989cf0b0a1da43b789c50e2626dc08e4029802e22a41a5862901ce046445980ad00521b14010893f0e1202245ac85470a9a19d2044c3ef0a7614dc0444029863a219c003883500ae17c42fe893d1262323449b80290d2212b43a3806b016d00a61e784d308a2116c01483ec815b0b9400b832d01da0da200bc323065617fc18d88e310ce005c47e86c301a624c40c28a630a2624e449d89370d4e032c5d58b7b022618a456082b3128206fc056825d0511034e19585ff002e0c8c471831b11fa219c0cc893901ca2504069893d01b6330c28883d3126d036e06d88b281a70c8c47180e512821a840cc8939065617fc00b831b11fa219c074817d0ae2144449b80d3039103a619188e301ca250419580e8831b013c0c6812281d317fc00b8867019624dc2888cc281cb0cac433831b11fa066449c81010bfe005c277832311c618a407489370a2224ec072893d0d4a02c40cd41e583be2514532419b8706105c0c383b5111206a448a40e5833224e419588670646238c31485ff002e0c6c47e80e9126e144449d855b020213bc1f783d1127e106c26f87c50e320392074c939085613bc43384b50196072428f80e91279066619585ff002e0c8c09588e281a7224c069418f818632b20c5c5d906162b7411541898d4a27520c2c5fd0a16015a057c8fd0bfa015c010850b0a26146449f8939126e24ec35b80af0f8a1c6406e8c01030229f432b843b14fd044e0738baa80ef15c403b8471062e238a03bc0770226042422a4113896a15c403b88fd030a1ae42158115000e17c42f3893d127e10846468b9711c6222408981bf0d8a0352089c05309fe2a2c0e3875481ab0e4416c80d505f61fe434c806d022613aa0c2c42b022a24e428f8c4d002e179c49f40778ae212d449885fd004224fc0828077127a274c21840779262) (ReplayFast.packedGroup 6 0x1fc03e8a11005e1fe4051801509fe034c420803309420c843fa86a7002e0ce2051c11301a60bf403f807d00ea010c006800300161e8c07383290ffa0a743c382a50f86028c3f3811114220c8464687f481470034001800b01ce010c14e878706521ff43d180d3189a093405142a5801a000c0058043053a1e1c19487fd0f46034c2f581ff189a1f9a08bc3210fe90156428811700a901be2dc806e852f16e425941bb8b7206ea079c5b901e500a6014805483ff07fc02a4289854e0152143c5b90e6109f62dc836684ef0b8402a426d87a20152133ca7d00a909762dc85a0849b180402a4245969a015211dc45d00a908e61f88054835f06bc02a42379aae0152117c7d100a908866918054843316e44bd4213854a0152100cb1d00a907ee4e9805483ef16e463341f3949201520f7caa500a9079655c805483bb2e2c02a41c98b7228ea0d9cc1d00a9069e2118054834b2adc02a419b946a01520cccb8d00a9061650580548303195c02a417d8d6e01520b0c5cb00a905762e4805482b7173402a41558b8e01520a7c5b90b3105262c68054825f16e4213412b8b721962094c5b9084104762ef80548213179c02a40a3801a002c0018801005e20d41938321104220a408480a280b711bc02d41178086010435b8676821310ac06982fd0086087462687d110a9016e021803d00b6174c0898821021220ec24884690885044e006800300160c9c03941098ba6010c02085d90bb6215442886b713f9016e03f807d00ea044c508811d022e20ec0178835065200bc41a83271042034c02a820d001a010c02d8109195e28ec2f8884b0d121b1c2828ca6823b01d403f807d022628440178835064e208400684510086010435b8ab90bce1734194883b0d1e1a5c2c6805b00a6214408e84650cc9047619088290d4a0c9c410807f001a000c0058299056e0f741ef83af104a09341a087551232269c0ef4113805e20d41938821001a010c020803d0226215435b85e70b9a163451a885109de0ca4190805b105232345dd883b07e612442214113805e20d4228807f0b72196408b883b023a20a4353811301960ca440c4113864e2084069820d00be044c5b88850823b00bc1908834822f11442fe81288227034c1628299056e20940e58b0c821310ac06982fd0086003402d8111189a212a075c0531651039e006800b000601ca069c82d005e0c6441a40c18dee0052051cc8d10a101ce01787f880ab00bc49f832900a901be14b865880db0dbc515405580aa01bc45e405581ce269443d806d133a03ac47b885500e60d2c069836f06b20db4480898f113a24a446d819f00aa151c29b8acb034e092c0d982ab0c6e0f8413689a1123e008c051871a80e701cc10e887b00da2674060898f0212125c4b6410980da267407588f7191a014c4d085eb0632265c48d8910818301cc060821d01d623dc07389a50d4221ec036899d0632125c488896d136a014c3b8873b0212265c4bf8ae0821317ac08740c190f603ac47b80cb131e01b44ce80c30181039e039806d133a039c2a0898e81cf01b44ce80e7064e125a073c72500da26744b680eb11ee21ec19388bd191a268407380530a02108406586a70212265c5988509136a1dc439d812101ee13ac24f87b901d623dc280833881cf01b44ce834b01cd042643d80eb11ee032c353898110a6005c5b240ed811a10da06fc38d19dd01560ee885500a9036e1f7832904250356163835905d101b607588f700da01bc45e81d301aa24a416380db113a0d5c35282e90ee21cec017893f01be25b41948c61063221ec4cb818f1221037e07588f700da01bc45e81d301aa24a416380db113a0d5c35282e90ee21cec0178113127d036e017893f0dee26941c7855101b6037a06ac02f127e03541ba80ed1a210356017893f01aa0ddc68840d5913a045c43d810901d623dc03686a5005e24fc37b89a50daa342c3718631159614e4295898f0402244463080d4821325b408b887b030e042208bc02f065224fa084c0eb11ee01b403788bd03a604141b7836b134a0a7c46d40ed8daa03b206fc6e30a7a037a037c02f064e24fa036c9a1021200bc49f80eb11ee01b44d2863b022e07b444e8357125101b61a5802f127e03ac47b885506de0db41ac889d11b624a40ee811d00ab01ac036806f123e1f4c02a8c4e823b215449f863f056e06cc13984b316e104664b181b1048e053c1394109934200bc49f8109113a344408bc63b0aa20e3c06d86e282132684084896d005e24fc07588f706322dd44888997058a30ac4c78329064e0362084c02f127e042419388bc8227317c194887a821b0e344b94109805e24fc07588f70be20c6448882c5065221ec0298187018600bc49f80eb11ee140c0828ad503961a8446d89a5071a256a082c50300a60b8a076c53d0aa2037c37140eb864201ca074c12f141d039e2a2853501b6316456540ab937e26f43888705026602aa072c41f06221e5c1048c9c81bf18c456540db8da61b4456540d58ae2265c5d787b301b9034e4d2836f0183150c44e4073805e24fa02ac6d90dae2b2a01bc18705c5006e394820d006d005e08080cb058a0fbc3d887bb137e1ef43b987190c360c2457882ed0242047c0b8828518c6006c046805500e6106c3a88016816f0e3c4b940af8d3a02bc6a040b18d9a0ccc53581310266))) (q (q (ReplayFast.packedGroup 6 0x23cc18c80cb01ae243408d8925034e0f841d08b1315de1ddc03789a70cbe044c695411b855623cc12688b9041a045c4e68769137e0212005c1711316036c43b80d700161e3c5398cb681af09342fe85f1069d002e06b800b1316033408b806d0fca0dbc06d8877003a00bc49d82b707de093445c811b063218fc486865f058a083432885bf01c9046e4c582e5049a22e44bc884d1336046c0e980c10115035e4c580cd022e0dbc06d8877005e24ec12688b9003a0424154899b069e074c147877103321ee41a889928017262c066811700da1efc3bb836f01b621dc017893b049a22e400e85d301ae0aa44cd81d3051e002c3b8859d05810aa615b863f029206140f98665087a245a06bc02f12760fbc12688b90bae17644cd896906322dd44868993058a035a0d3c01d0716000c05186450c662f3200ec01d02e30aac479401d803a022a08cc3190551022e01786fc803b235c00e808a81af128408085ba803b046406b801c82330ca400e40e5819a2b6a00ec0e50be2093443b82c5022e0db435083ef12f2213445c81cb15ee1da43b8876f137e1cec3dc87130232262c06581a716ea264c65b81010942246c0b8834d003a013414282051791069e065802f022e0db43508af70ede1c4c3b887b90e76072c4bc8951109a25a43c78bb100a60eac57581210602089c151829b0e16065418a800a823322e443b84b501b225a40298a8b02fa05240c2850706c610940808b2702b5039643b82c505fa045c4cd89d70ede1c4c4db824d117235040be810901ca07944b4810f0bb60f5402984250b060cfc101815a81cb266c1628877022e275c3b789b706da093445c8d410ee21cec3b487bd137e0b944c5811b069e066c06582c5022e1a841f78951109a13bc2858171132604042508af104f6246c067808d01c9022e017893b064e045c46b81190116266c16282b10ede26dc45c8d410652058e17e82e510ee186c4c9819912d2043c08d408b858a0ac43b787710f721cec3b48811064e22e40e582c515260474141820302fa05240ae865102b6081410483ef060e045c350897912a2213436486f502c6061419484ef10ee186c07c8363034e032c54e8617179e1f1c3e48705068a0fec04587068563045c1b686a113b2093445c411985520b1408b86a111ae0db43bb89a713b20462156c6a1144505a62c282c507de08345618ce10ed226fc0b489e2855700bc190893a822f045c154c02f1275045e08b832111e50a9e1188042854b04940908183158909ae1c683ac84cb0b1c1ab82e884c31bb440241ab80b60d0a08bc1ab13160fbc028811684b7147412241178356267c4c5811712760ca443b825b12d2032c4cd86a7022631843b887b910ee301c4c5425b927610ac193834e84b30d5c17741179276045c06881b186ee354208bc98b1276096c12c832912d221dc6a8838d071e1b8446b8899022e05240d8425b86960d541ab88d7113234dc50e425996ea0ca418c899310ee24341da8254836324ec0db8969058e1a9c1aa893b064e22e40e580cd05de1dc439d8769137e1dbc4a889790f1e014c08b8be5023a1bf42d78b4707e6019c38341ab933e09640d881aa849b00bc193893a836300bc49d86d101be235c2a7889906d6079418c890d049a266c0d88118849b18d42c789b083631b44017893b020e0ed4435837701a106ae017893b12d206ac35d817d0d7206c40dbc32910ed06c6017893b050e04620d5c02f12761b4406f88d70a9e22641b5832910ee030c0d583271172014c0d8899b0c6a061408e84cb03e506c60eb828f0ede1c4c2ed822b040604240f741ab805e045a08cc3271171045e061893b064e22e40e5803f00a61dbc3898a8b0df9044e49d8321064e1bf44798ac31171039e20d86b115e2335c16d40d3809e2b3a060c20d0b0a0b1435383ef01960d345608ce1161a040407e87690ede10744e287130f360a0419f804d0e1502c6115825b0459000e00181188147000c0d8408780060faa03fc00304c101f6001880280eb000c22b407380060ab202dc003123d0156001808680870d6c0584041883a2f5201fc36b036d00f647e82b1110900ce28984d2802b030c2d6400d84d613aa005c69f019a0dbc00582ef0ee226ac3dc880d0cd21b7a005c67d0d061ed2001c113001a000c0058033002a1e1c0f28003001a002c01787f9022e000c006800b005e1fe419480d3058a000c006800b0f46083401980150f0e144c01f87e70d6a010c01e87fd013a04043e183090b0a175c35281d30eee1f642fe81aa805309941844015801a002c001802f0ff2005419487fc802b00340058003005e1fe402d87ff0066005401f87e70f46034c021804100a63134080826d00aa0c843fa80290105016e005800d0006028c060403f808600fc28386bc802b0034001800b01460054021803f09de13dc35e87e680670034001800b00661ff4194807280670034005800300661f9c03a807f00fa284401787f90f46010c01e83210fea016c3e18c8d0f0e142c2fe8a2680b7002c001800d005e1fe419087f500661f9c3d180d305fa010c5ba822f001a000c00587e716ea1e1c029807500fe01f450880cb0146005427f800d0006002c5ba878700ea01fc03e8a1101a6039c0df81cb00b61e62073ca8b14ce1d5202dc00300b62dd4209840680670034005800300ea) (ReplayFast.packedGroup 6 0x2a2021c025008507ce01281f285b700944d640a7804a029a16cc02519450b5e0128c6e85a7009436742cb804a20ba164c02518ad0b0e01287448583009461940fb804a03ea15ec02518410656012819482cf00940b342b9804a2fea159c02517910ac60128bda855700943d342a9804a2ffa153c0250e410a760128716852b009459f4291804a1ea2143c0250e2109a60128b4684cb00945624131876a13f41ab8265019a30ac3b48771082e0f8c4df816d0e761ee4042833318be12f4102813107f629c2126ca0301d508d636886d30b362d7a009c6d30da2166c5af80130da61b4434785b50b6217dc2348d48842b02141848b2d10c9080644a8b5510b5004e2a586d10da608540088013005e1fe4100832116b5085636986d10a960022109c02f16b1080636886d3081e1a3c2cd8b5f0b5e17d41728200821b06fc0e5810d11a5080636986d1081e17c436986d10d1e16bc2d986470c9207fe0098ae281ab00bc4634025804a23ac19080d483f7054c33241f38d3a08520f0c35b054d03062eb80c0803711e400d40e586de0392075c5d901d505de1f7817681a7140c06941df8d5a09a20c6c503031906f635281de80570cbc01541b78ae215520d3c5710a3d06862b8849c8017068400541a58ad2002a0cfc5370015062629a800a830314cc00541718afa002a0b4c57f0015058e24d800a82a71254005411b8ad6002a08cc4930015045e29f800a8227151c00540e98a8a002a06dc5430015035e2a4800a8167150400540998a36002a045c509001500c6288800a805b067c0054029830229fa012c0d501ae22c406d886f00520c6448282c50116258404c89710d4e032c646897d029204740ff800b01661e943b9871905da08a439e8c99037e072c1a5889102f206942d98201119e00b40128649006102ce01480d70632022c45880db10de258404c8971191a25f40ff800b0a02014c23c847708660fcc0ee86f71309026618c809912ea00a4283819a8133036c43780d71162022c4b08053120a0b144a3844b107a11ec23c847707de13ec08084df0f8a1f0438c877d0e5604841848433086e032c05d80c7040a176c3ca84048117241406d886f01ae22c4014817d08f611e41f781e512e2032c0cc8975011613d463d800b0f8a2a843b98ac312f9022e06d886f09fe032c35382c501ae22c41f78975052a04045bd87c505da1c643be8c6280a31464005402981b6014401486f7001500a6437809907de13bc284851912ea25840178029011624ca04cc86f08fa11e41f780d50632241404c86b916ae0c9c2e988b1041a170c3f5875d03c20a744fd896112fa074c0754099864e21bc4ba812f1162313404c896080a3261402880b312c2036c43785030a02002c2a08970816702cc06dc32901ab00bc49940b380a213bc4c2886f0bfa29cc363802f12ea1aec49984f5120a0c9c4b888b101b202cc4be405181aa25c402888b101af00bc193893280a30fbc23d80d7046a1efc4d98975094201444998329067221ba06bc3ef01b6035c23c831906522dd4482886f12fa032c67040db88fa11e423b83ef12c2176406d832910de014c21b879d138a170c10683191209036e1f780d780a224ca06ac9850a82002c1f7801d01aa145c289850710de25844ba808b005311ec23c847700a6176421b879d0f7a271426c867f0051035618c8905064e22c410680b312fa18ec4fd81ed0d121ae448e89b112ea0214056896081670b1423e847901660b4c30e83b5017307b4068408b864e22c2030c36b031100a623c847d0b79007601780068017002c014810902fa07940cd8507084a099c28b8877055623cc25a8363011604044b4824d1172014c00e899b09de020c0618361113100ce1da81bc803b00a4005801d0c7e04740f980610066133c06a868713f500ce0198061803a00a400582130d1a093431f81a5023a05240f181f3010e0b7c0d7842509aa0182019c00b003a00a431f811d03e603541f489250066243405c800b003a18fc014811d03e60fa44928033121a1a1c0d281e3010e0524109842502b6099c20785310626283a06ac00b003a00a431f81a503c604740f98087095e05240be869a8173007400580290c7e06940f1811d03e6021c28381528067045c00e802903f623cc350800b0c7e06940df80d50ed205b44df82c706b21b2c0f1811d03e6021c53283b501ee03a41994029805200cc030c993001612d41b186b913f500ce35880290016093401980d906520182019c4d50016093445c80330a2e21dc08c8286806700a412688b913f600bc35d893b050e06da014c24d1172045c4cd869d005225a409482ab11e6074c08c890d058a0c3c07b8033189a0efc43b87eb0ee60ba41948365127500ce00584b513260d8c35e40299336161412688b90bae045c34e800b0556324c63088f30d161aa435d86c9005e264c0e9890d127605a419482c5041a02e443b803302020fcc014400b80160aac06d88f28017262c126801d022e21dc017893b01ae002c49282ab0212044c4798319055205e41ac834f121a0a440cc899280170074017893b056e002c44c81a70227035c00e82510016262c43b802f1276304415b824d11720aac084831911e60f84154890d01960e844cd84ed02c5035e00e82510016262c43b802f1276304415b8899049a22e408b86dd0556)) (q (ReplayFast.packedGroup 6 0xa4c411842b01820b6e05988d28557005c1e44245848a235435c808b0d8e035446a808b064e228435c89fb021217f409488cd0537235406a842b11b20a4c08a8319064204444608c8d11a5091606a8245064e2282122c4d501aa0f341498115043a0a6c46c85f106322edc11b88cd00a2054c1558244846f087426a842b189a061401882368537035434e829b057b0c84460429b85260a5c461829b057a323462688d302fa084a15ec29711860a6c26a8293104623340288153057a079446980cb094213d400b84be857b233410e8293022a0aae09780f285370a4c08485fd189a233214bc31901a90a4e42f832901a9019e19380d480cb0144122404380ce01941668042850f2b9c0c941bd8d9a0fbc0de87690ee2204439d86f50aea048a139c3db019a293212cc6f7113d095e1638258849f0fd415541fb8b0a175466e40438462010a081c4a90206136a0e6cbe30dc506a634182ff09b5065e318839882d721cc0f6863103d1023608f808d0241010608080fd050e09943c88040811f30bc047830501f20814380415d870e0b2a0a0c1d516cd047608e814902b904d61f78ad0826717f40fd412b85ba014411740ff832e0f0c1f04091826604d416d4089849e09ca02ec7490811008e106805301d604f40e081cd05360a8c132401585e60fbc1948319064e21cc48488b5058a022410680150ed21dbc4df8713190e2c4c1848921077604044c4802311a60adc1b98c6112ca014c2ec80eb067e06fc4c685f10c7e11fc32f829704dd008e35c8949057a25942858a58802b0c9c45a83191212022410682f3058a0ca443983ef0122008c27786c500ba142c4c4855b02020c243bd873b0f42005426d88950cda03fc174812b11a60d541b6892103522642095c2f307de0c644848327116a0224048802300ba142c4c4855b058a0834194887302020c243bc874909de1dec3d084db0cda1b1407f82e9069604ac32887770fb20adc32f861d0c7e0dc44c6412b88121bdc4c68d51132103fe0df81cb03a6234c4c6816b162e18fc21e81f680bb008c362809101120c9c45a82f312ca01740df81cb03a6234c4c682b702d6245c58b863f173e197c231812b00f2068202ec09101120bcc18c8909058a0c9c45a832910e603ac126875b07420ed439d892118be22541ba81a913222a1c46982b70281008e048808905e60c6448482c5064e22d4194887307de0b9401189fb131a292c2c281d300ba25940948c4d01d6093418789890ea603dc4e284eb0812127c07f405d81222964011c327116a0c644848089041a0ca443982f30d1210a436086b913120404626896501e6126412b8445008a017401185b3131a175c17a425786520c9c04484290d820c644848873116a1ae44c48c4d12ca03cc2ad810105e60fbc27c82c5041a0c243bd87a109b619fc33687770fb20fcc21f8257081a15cc4c6425786322424044832910e60c9c45a86b9131231344b284290d82040427c82f3058a08341f783090ef61cec00a8895144e1bdc4c8838f12b502460448327116a0c64484832910e6095c04884290d821ae44c48c4d12ca079e0a980f38882111c07981e684af014404582ee8123022419388b506322424194887305e627ec4c689cf15860d2c0618895005a02441d083b507c23094490829911a60a4c1b6861d03da2642048c1d3162609343bc89650bfa054c224408983360bcc19388b501220224194887306322424162810904ae1da417188d3065e05f402882dd011608bc4c689cf05ee32d4347807685c705f40de8a95131a29444fd80510475095e1da817d137e2af44c4810d81161b1a044c0890212043446982b700ee190c36886d30cca119440e410d833613bc18c890901220ed419388b5065221cc17983ef021a25940cc89890ab6040430d87770ef6269c3d08cc5152904361798355064e22d40e5831912120ed4162832910e62524029810d131a06f42ed87690ede26fc0b68713136e29ac1d382a304ae09a41fe85a281230c9c45a831912120ca443982f305ca2484048819b09de0b8c4c883770daa01dc0d48d5111a625dc44a8a4b06d632c40c3827b020a26240cc896485c71bdc0484141984a000c051814105c50246490810902fa0bcc18c8327065221cc04886c685ef25942ed805313121094080815b04060bd2054c375005a0f82048c10902fa242416288b505ca21144a484ef00a20b740458965045e2624029898d149604040e985db0106030c05d80c7112a06a44c886c905ea080c102815b0e02160c05487770e6a1d5455e8123075e024415840a987de1f641d180a885eb0b141f78a05067d09361268b1285e70c8447742f1841a0b340758a030609043619088ef064e22d41948873021a354401b8bbc85df0be44b242e38c8a18cc40e42e18bee0c6448482e114e62622170c873030e32c41f784f9031e040439987bd05be2644009855b09b619b456b827a85bf1a841b7827a85bb014404584248017002c15f83e0846b045c0c087fa842700c4363408d811a0652077c5af0b620fcc0df80ee80271a3c36886d3046a004c19385f9140e084a009c02f000e0c840178007002607fe1c68d5083c30ca4430401380261b4436981ff046a1a3c0e4811d140d009601281e0854b009415240c1804a0302055c0250155042e012810a802f009400b40a9804a) (ReplayFast.packedGroup 6 0x5140b388f10a0e02642f8859b085607240c98be3023906360a2816711e2141c0128099085608ec08e4167805e238c18c81151146051404c88df004a10ac26a8c4d034e09b408e4145805e238c18c88df004a27ec0cd83270d72228c19488f1189a218204cc02f11c60c6446f8025013227ec19386b911460ca4478823710c1026601788e30632237c01280990116218447882370271027e01788e3013e04e619388a2813f09d4012850101a22394413818d0e6a027c35181c7039e019c14f80d3853623e204fc82711ca009413a818d0e721cac39989c500a6087428084b505fa10ac47a809f0916034c2ec822f083210cc1f981dd023b1bdc47c40d3843a0bf421580d3083208bc0a2820d0dd6277204fc82711ca009413a818d0e6a26cc2808173104e2394068809f11e21ae413a8025031a1ccc40888f5023a1cd44d987370a0200bc4718139047a12944e088f906ee1b540e641398d5e0c1c18182c9011e19bc16882cf0412059c5c28aeb0e0a1d0409c411d8d5e032405e823d060e0c0c0a2867d04060b2c08e855f191108f635783bd05620b2c64e418d80a61404357818d02420e1c06480bd05960c0c11e830884eb034404f88f10d720094280802f11c6022c36383270ba6228c029827511060314090873503e627ec47a41f38fb226cc01788e3004a140447288270d460fe43b38bb319d6073c0f9827f11f109d601788e3013e23c419388a301161ae406b88f913f623d406ec69f004a014c28088e5104e0a6c16d87350246066c0498274813f009406e809f183e00bc47184b5004a10ac26a8425064e0bf41178a4b1146014c250850111ea0fe460d80c5110605f40848267033e044c5ad409f805e238c06e80250a020bf43df89b3013e23e419388a3046e088447a409f805e238c01281ed0312035c5ca888311ea031404f40dd805e238c2ad86f7100a23e43e283770e3203741704025805e238c4748025052e144c285805110c223bc478855b051223d417188df0dee040440288f90f8a1c643be80dd14ca220c0688ce903d90b860c8888285130b8447c802511d2144c47786a30a1623c425080510ab60a5c430802f11c60b8c46f88050f7e26cc5c2828885c700bc18c88e285c3009447486f700a10a6e2ed850107f226cc3ec876705350b6e02985db0a020fe460684390f3e26cc3ec876703e50b664728827057b176c28083f90f621f5c0b9829b83e612ea14bc8e90a3a0092110c3f90d3e0d4a050c6b30bb20afc05086650ca2121c60684390cfe08843ce4293856e019a148c1fb0fbe1ee4673828991060e3c0c8427f80ce034436a818901d2037c5ad409d86e6019a039c02f0652238a02ec07310250096012802f11c500964748a590632237c19388a3065221842fe88e5104e1a1c35486b902fa10a447880f30202054c27c855b004a23d406c809d11de1f1438c877d0bd209d2012c8e5104e06a43bc802500b906a62eb855b09f204041068309028a06a43e287190eba17a40a0823d985e0ac2012c5d70ab613e4080820d0eee1de43bd87810fb21c4c39d87a1028217a440284db11de19b434186eb11ca209c37b88f900ee153c0338883047a009430e80b884eb08343598309028a0b3c1dd83bd05620b6464f409d90c2027440288ee84e7228c430869f198e23bc06c8507078e23a212dc6a7175609cc12d885a84630e340334021931a00844d1409186b61b346478231012100ce3668032848b153c00a893683e719fc25284f103e5088610687e283eb09d414841c381760b2a06ac4ff0d3e005c607406781aa237437b806681cf083409a40d581aa0af41e68bb7064e070c440829301ce236403388a103ea23545a1854f11a507d645082fd11b20a4c08a8c61119a323408788d283870a4c07388d900ce030c19388a115861dc439d8c5f031e233463088d481cf0c9c36e801301ce23041c4821b0dc5039e14983191186039c4408067022a208c06181c301b20b845ba84ff0d4e23540e8c01716c9070e45088c30be20a4c06180671192233462f87330e7226fc389872b038606141448221099607720e1c50300a60b141f7859b0bb208345898a8b18b604f413f81bf038607441328ce317c22c12073c013071e1b8c29e81f480cf0354073806700ca091416e8031052e0c641174297848a00c446980d501ce019c450829300ca233446c8c8d0579091606a824511ba039c03288cd00ce22841498185064223644608c8d05b5039e12288dd01aa0a4c14d84ef011600c446a88d30942039c0f688c5052e1b8c1a583891182032c1574297848a237436886d301d22d2a073c0e7052e230a073c61d053600c44698051119a022c46a84ef048a2374149810101ce0bcc46c429b81aa0a4c18c88c305361a1c35c88d502020bbc30e82f711b20be446984f501ce0b8c46642f9848a02cc46e42f781aa091446e831911860a6c34386b911aa0bbc179c18903e90bbe12288dd01aa0a4c05981ed0dc6234c462834b07120ed412a88c08537035412288dd0632230c35982930d8e174c19383211142230410682c5053623642fb8013119a04a4657805311aa02cc46985010196316c07b84e709d6069424f81f503da1b8c462834b055d07d631a81f48537035419388a1041a0a4c2cd82e3119a04a4657829a85c7035419388a1064223040e9824511ba)))) (q (q (q (ReplayFast.packedGroup 6 0x21f40cd80c701a60794436826d0189034e2e9832902fa07bc00a80dd02b61064069887514e621b411d80c481a7156c23680d281bb1a3c0a4807710f2019c2ed886d18c221d405080d396a2216a063c21d05ba0144018822f10da03162ed8878817708342e9817d0d8e080c10685d306521b2400d86a1058a0fbc434817d040a00e427780c50b06052443c85db10da3184649806510ea00542ad84a10aa61c9c05d40c582fa056c37b82dc817b1a7466740bb8d5e0f140818262816f078c03340a3844a04842f480c7038502861b58c2a813f063c0618a5a8127027c45f802f1282024c4b78c610135024e4d18d15022a00bc4a0842b0a06043c4cc855b0125027e01783191281026e61e896f0a26341c4cc8115117e257442b810101b207944d1812f041a073c2eb85850bfa03cc1908153003606a41c9809985ea06d43bb409596ea25ba049c5db00a6257442b83210632006c48981010106025417a80c7017617a40ae4073858e0d5c61540018a0e2644286887d005e2504362895d10ae0cbc27783190642244c00d8a2d14a2032c039817919321ccc39a89a71582072c033808f113e000411980a280e7141c4c8850d10fa00bc4a086c5064213bc039801b14a221f45168991005e250418c8913065e023c44f8067058a032c1f78053005e25044ae8857012600043b48771137e1cec3dc8b6b02e62c1c15c4001819600bc11480011581024e0658b5d01f23062047c0cb18be1cd44d98a67097a06fc1f9821b0b6d01ce017894112ba014c18c83211226006c1f78a51058a032c0e582ed14ce1dc43bb87350eaa1ee462f812116d605cc44f829505720dd4588822680af015c07482a080af2fb406b87ca804b024c0764023859a0ed4535401b91ca209c01788e3004a008c47a807303360c9c277831911460ca446f886100a6023c351805711e2022c5cb8883013203f407c809f0036071c0e783850135006e1fc86af0bb61ddc3cf8085137a2cac671801a813f00bc4718073064e228c0478025004623d419488610336015c478808b172e220c06883750322047204cc02f11c601cc19388a3011e009401188f5065221840cd805711e2022c5cb88830d460c6446f84ef11ca209c04c80d1013e0dd43bb809b8322034a04cc05314ca2cdc3bb8779019202f40e3872b038a0f945954057804a008c47a808f07f200bc47180730652218418c88df033613bc02b8073033600bc4718329004a10ac04784b509aa069c430802311ea1a8c19388a300a60c6446f810109de0fe42508c1b018a220c04f80d70eee23e44d98220811f009401788e300e60c9c451832910c2014c18c88df0d5e066c277802311ea209c47780310a0e23c42ad8101011e025409181871106091408e4095839e176c39987350e721ef43ec87130206136c0e0866d0cfe129c60482d70b49023e01788e300e60c6446f832910c2066c28388f1020200c401283271146014c2778067011e048c39989bf14ca034414f811c811f01cc0cd8031005e238c1948861030e220c2a7811c80e7008c012842b005e238c04c85ff114601cc430808f11de0c6446f810f078d023e04c85ff1146008c47a8095039e023a04ac025004623d40398861013217fc4518053005e238c18c809b11bd023e04c85ff1146008c47a81c503aa023c0398861018a008c47a86a3004a140404c85ff1146014c2158129005e238c47283190d8a1b0446f8c4d11e2025409082a501ee19542758409093e1c3204ac0a100e6218404c85ff1146009401188f50baa1ccc39a89bf190e07ca047c02f11c6019c15b802311ea1a8c0508025013217fc451807310c2014c2ea86ab11ca209c4418385005a0c640c883e111be23e436283a1041a0b644df89c505b60a6c06e84c5011e1d5407e8655045a025415340a1804a02642ff88a300e62184029802311ea16142ea86ab085600bc47188e5104e028447883190d8a237c08788ef149602dc5cb809b11060e140e281d5032223e415e82db137e271424580dd13de195413240b780e6218404c85ff1146008c47a8025005e238c37b81cf052223e2050c0730142218204cc09900e6218204cc02f11c60c6446f8025016e043404c88f0821b1ae408640b7822a00bc471831911be008c47a8585004a1754355842b11ca209c05088f1021e0c9c4778a4b11462e5c02988830136073c0338385056e064447c82bd05b627142438b0113dd028601788e30632237c0128099989a04e2011c02f11c60c9c01788e303c2228c0a28099005e238c18c88df0be20094472816711e2141c477818d014202c406881c90b0602dc04f80230eb61cec55a888306ea256c08e40238bb2014c5458023037e2c5c03340b78be229ec01788e30632237c10680250bb2014c0a284ef01321abc47288270ef21dec389872b0e921cec545813d13de0e1c0df8299050219443298b170cc6119c033848716b60a8c21c8521049d02c610685d900a61abc36682cd076a321c17887770ef206fc3c08713162e04f403380b104a50286451802f11c60c6446f818d004a05140b388f10a0e23bc04c86af01420ed464382f10ef606fc39d8ab5110602dc08e40a187e606340a2816711e2141c47780251146014c08a84ef013200bc471831911be17c421580d10392163c2d581f703da118c47c81a104e602820e4c025031a) (ReplayFast.packedGroup 6 0x18744e28713136e04cc2e0833f0b4a10b4436405d816e00e4439802f000e0c8400d802910fa0dbc06d885a807302dc01780070642006c193802910fa02f414980cd10f200e41a581f906de034442d80ff005a06340cf805b022601ac53b816700b9033605b802f000e02f414984b50642006c18c8863058a00a443e86a1064e217433386c90be20314069810d0266197c43a886d03221944250841b0bb2160c5e28684807302dc0178007017a0a4c014887d0642006c350832710ba0c6443181d3139e1da43b789ab137e05b44db880d01c6033442d802d031a0e840838283051604240be8203007207bc38783a1016e00bc003832100360c6443182c5005221f436488690c3a19940b1811900b629dc06885210585033605b802910fa00bc003832100361a8418c8863064e21744e789ab101a074c3b789b701c61dc43dc8773017a0a4c16286c910d2205c06682ad0c3a187c099886d07f2176c07680d7098502f625a80b703ce02f443c420f805a216a0f3c0b7005e001c193885d0642006c0e5802910fa0db4350831910c621a440b85f1018a04340978875021621b40efc05103cd02f605b802910fa00bc003832100360db418c8863064e21743508af71356203405e41d78b0a1a743648627015e02f44528bc1103e22dc404880d0c0a13ec20d81010f7a27143ed8b7709be13742cf81f70ac212a416b40598c4e0fe434f80cb03ae01641e486830cfe3174625405983ae189c3dd87b70ee626dc02c8c4a817f0e3c29e83470dc6154405f4105839604120cbc4f90202077c3e287190a96065c3688bfc832f153c43f818f00360e240cb86e283ff070c03b80df0da6045410f4105830e0dac08240e38c4a0ffc07185a683f30d640dac12b003502de194801c810f02dc0da404b8be2034c0d480870b5d006635283fd19da2e743f0804b00321dcc56088a483ef083c10388a483eb240c4b589670202083409089ce83e707544b541e994a22a520f1c5d916dd0786313829281ab207c45b885d01aa22fa0eec3cd0696073401e891306d601da0eac99513d621e2060c4fb0d4a1284155403b8196338401d81d30181073e0fd89b9158107361a5836f0079071e48981c710f90726447827d10b5071e4cc8c4d12dd037e36880de80cf07fc03340438086019a08ac11500cd040e081806680d301a4033405d80ba019a0e2c25106b90226044806683870a7c03341c184d6019a06fc0df00cd000e0018066836b1004033407780ee019a0d4c9d100cd050e12881428323245c033418d984a019a0bcc2b500cd05d6591806682e711cc033406b80d6019a0b3c24b00cd0576138806682a709440fc414584de019a09ec64300cd04e61c5806682570c8400e4125809a2fa2091c3a1015104863b489bf0269047606186a1082d03b63f087bb019a2dca048c24700cd01fe4cc8d41132901f642d8101112d010e03e8c22803f080c0b040138da2004c0f48872802700a40ba885b023a019c36a886506b603b443182cd076a2d1422f801310f2205c434832710ba073c090886d09fa0fe403f828d097a18843d887bb02da010c048804b003d01fe066807e8243004c43c811d00ce0c9c42e81cf168a190436a886502ea216c1ad80ed10c60b3436880290bfa3184248887503ee0c8412d8860823b1b545a286d1022b19341c682b70d29040e06f81e881db00bc18c886681bb0e3c54240d78cfe12dc25284a303ea145203fc32110c100a607680dd0c6202cc43980d710b603a45a2802f10ce1b8c0f68077071221940338861196200a4081885d00fe17fc15d808104b9040e35381cb04ae1da44df831910c60ed45894029821200a2076c0dd0c6202cc43980d710b603a45a2802f10ce05c419386e303da066c42e831906960e24432886310c20ed458986a70eee269c20a40dd831203a453b40d38c7e019a064c88f12ce030c0c380ba818f13bc36e81ed018e0dac06440c78a9614e40f686dd096a05ac06380c98c62114a063c187018602ec3188af281770fbc2ad810104f619b459740a381922bac0ec82a880d30adc1b983e08073007401c8321003500e6051801d01760374051801d00721a9c00a4039841a01a40c284ef0b36031c051801d017604541128223041200e456087710e761ee4090838716d6085c07c82cb002a0a743f684bd07f61772034c0c7014602ec1128223041a28fc56087710e761ee40348955131a034c27f899502420e1c5b5819901f20b2c0b9896a80d3088c560876f136e1dc43dc873b0146007405d8115044a082401c801509fe2bac09281211746085c1c38b6b030e03e415482a70596161c38e84030b4e1c1c3108068818f028c00e80bb0446083417e821d018a28fc06e80c7158103760658014818f1dc439d821d05fa083405180c5017608942e980c7131a034c086899481a7040427a8120818f1dc439d80bb044a176c06384ef00a2022c4fa8120818f08340be85d30d8d0316095818481470074106817d0ba60c8400d8213041a05f42e98b39018a02ec106817d0ba6080c212815b0d1e1a5c0a486c709de031c08080d30146037437b823913450376112820d040a00e42ed8083083e097c3cd40d392aa176c4a140c792ce176c4ca40a3858a089408081df0f8a1c6441880a2818b08340f240bb803a0c84101820d06520bf400d82c50176)) (q (ReplayFast.packedGroup 6 0x13c455400d83f20dbc068802f10fd002e06688af003a00142f88319004e043445b841b005213ec4528101000e04ac00d82c5016e035c06286c90d420fbc00a81910942160c66c4005800e04ac00d80cd003a0c6401888a5058a22bc45d802501161ae400c8015005202dc0cd81290b0a015c27584e518fa003407b80b502de046c0d28005001e07f402c869b005a002c1a5809d03e20ed4068400b8526015400583cb03860cec0ba855680ab0a4c02a8173012218645e080e90db500b6066801d0632229400a80070256006c0148147005a04e40c681570cf20e840358a5503e2016c0fc80d080b30a4c0dd814f0c1a184c0ae8451028a198404b813900e1015e00e8015000e04ac525801b07de0334014849f0d220f2403b87b114aa1b244f14031804a022c35c8029000e04ac00d801d003200540658a4b06320fbc0668031121e25ac16280530a02066c094820d18b603dc275849f0d2201dc52a80e5113600b40c683a1047e2c4a018c025011600a4095801b003a006400a8319191a240c01d819a804b00a4095801b003a006400a80cb06320fbc066824902ca009445d88a5018222ba012c029000e04ac00d801d0632006400a83ef019603341248165094213d452583cd004a32340e98943120607fc56082c50202020c02c87690ee2033c1a6804d01ca26fc39d820905720ef40464025805204ac00d801d0632006400a83ef01960334124816509ea292c0e8890e8033007418c80cd016e00c40878019043207cc45d4019816e007418c80cd0062001c0e0810f018a04ac00d839307de00a400c88bb114a207c45788b70d92161416284fb083632bc08081f70422336425384a90302045c06d8bc110fe18141b780c3023a0b7c16b8515077a060c0ed88aa803302dc00e8319019a00c400381c1021e0314095801b005200640fa836f00b9006605b801d0632033401880070382043c06282930256006c1f7802900a607542c281d300ae036c0e480c300be0a3c41588ff121608d43b487710e1e062c27d841b0c0a1ef439d86250416081c00c82c10049015e1e681f906de073406881c902460932012c4dd17ca03ea003c01d019a015c00385fd017a3184097400780ae0c8400d8319004a00a405b8129000e02a403f896b1206259c01d8111002901fe05480070642006c18c8025005202dc03f890f1216043c646801480ff02a40038057019a0094190801b15f200a40758755134e1f64057807f01660922057c32100360b140948319005202dc08880151496032c17640a9800e015c06680250642006c57c8319005202dc45d88a5115e22dc352810f002a032c0e7400780ae0334012832100362be418c8007005202dc26a80c5015e22ec45288af192a02a2057c0b70632033402b800709aa0314012832100360f3401480af03ea25ac481836b007609140e440af89aa0c8400d8319005202dc0ea8c8d015302cc00a40578336022c0038321003600c400a80650052032c0be810907de0c6401280cd084a099c1248165015201641b5818900ad02a601880150642006c01480cd004a2be454487710f72032c5258b6480b3244c4b780c1134500be02d80a8800f02bc095801b06da00a4066802515f200c40178007002a2a243b487bd06320424032810d00b225ac45d890f132a014c48d405986da01644b3890304c20952018c031033502be06680af03690336193801c815f02bc18c801c815f009457c836d0dba0e4c1f782e5005202dc19680af0bfa038c00a810f019a07d407080ed00a607543eb87c1184e1614313833d138a242c0f1868309f6106c37484d8819b22bc45b88a509f6106c0668ac681c72be41b68a890ede26dc07180ed936e1c4c6a0896b01d6243a057c10d016e0b941968029004a04bc05e80ed002a0db43648181022e03fc0fa80af03a903fe1b683ef115e22ec2ea81d681db2be41b68a890ede26dc07080e3915e07ec45d40e186da07d46a081d4804b02dc2f8810d005e001c18c8327004e04bc05e80d70642031400d836d0049035e2f8802f000e0c641938027021a04bc05e895b0c7602cc1ef866501d205c40a88192818b071c45f402782fa084c06240258d4200bc0038327063217c40868029025e009445280bd115e22dc27d841b004e005406689b50186036c43f40cd82020fbc3b487bd01c100962f8810d025e087405e86a100520c6401289671206040457b820d024102f605b81de804b0c641e681cb0d420fbc2f8810d005217640298c27121620ac27d841b0072005454480cb17621afc3b8876f02b21d343dc8713004a0d44115820b032900e601483190be2043448584fb00a610ac05b8039051e030c02ec0db039100e60f5862f046900a605b881710d200a4017887d000e0c8418c83270036218c42e86a1007221cc018819b00ba21e42f880d9021a21b443a80bd06da072c08540bd816e00e44398031033600bc003832700ba21e406c886d0be2043443a841b10ba17644fd86890642006c18c8863058a00a443e86a110d2205c14980d30352197c0df8651021630e41a5836f0742083c1f0405d816e00e44398031033600bc003832100360c6443182c5064e2174014887d00ba0cf40f080b7005e001c193885d007221cc018819b0bae1614190801b03a60c64431820d058a00a443e86a10cce273c19e87690ede) (ReplayFast.packedGroup 6 0x962000c009000a0c64190801b000e0054006802f0d4e0064065801703da000c5608b7b00461bdc000802c8047001437b800506320c8400d8007002a003401786a70032032c004801700062b045bd81ed064e00aa001c375037e072c0bc829300b6000c1f04017802a001400c84ff0642006c0658319001a00bc35383ef0046059425080170671008e0058001004618ec016c0951331008e00580190642006c1938023005729544cc40238016000400c800506320c8400d8007002a003401786410c6202fc29e803b15e6066410f4001802a0c8400d8019019600241ba80b7000a0c64003800d005e1a9c2158c8d0046072c560876f0e2603ac0cd81a70002354405f4023800e0c8400d80190012070c0118a2c8033001405b801880470a4c00483750be2034c00186650cbe01a402d83c108ca12641434009816e0014068802b001200660148011816e004c06e400981a2001418c83210036001c00a800d005e00b435383ef019613fc00482290ed21dc44df816d0e761ee454789bd17de2dac57582a70e7e19a41da8a65066603e409b40098642006c0688355052607e418c80b7000a001c00a800d005a00bc011802b00320c9c1da82e70012248c52a85f116ea034c332819112de06840a484630161002600383210036354406f853d017e045403d801115e600246468c610f0d00ae05b800506320c8400d8007002a0034016802f0046216c36683b505ce225c018802b06aa31846a881ff191a226a018c85b09fe032c40d86a707de080420b87690ee203e407e89bf02da1cec3dc89bd06662dac57581370e7e0a9a011c6a707de0d2c011885b1036222c10080cb09fe0ed43b48771082e26fc0b6873b0f7203e407e89bd010a2dac57582d303b20a52011c34b071e04e401481e90ed205b44df83b10ee21ee439d86a707de032c27f8bef16d6085c13480230486028a017c3cd007a22141c78cd0805b0f34162834915f600f2006c0050632003466880050dee005400280b70642006c006802909fe1a9c42b802d1332005c1ed402d802a02dc00283210036003401481470a5a13fc003832714aa2dd44b78105011d00a637b887c801b0c8400d80b71962005400286a7000e0c64006881710d2218c00982c500ee02840e5803f10ea1dc463087b910da2aac27e88790cd218ec09880b8801b0c8400d80b719620054002800d005a03440398028805b00340028187002a13fc05b8321028e03c400d8cb1000e0c9c19781c306ee07b40a98af906d600fc2378a67006e0f8c3b881b70e6a00d402280470e2a1ee42908143023e2f1c0a5821700ea057c09d81a30e0500a6002818709fe001c190801b07de0c9c18c80d106920d5c5ee82af15b228ac3b487710cf619fc01a8053008e013439a8715023e05340a5817b00c600a4016829303fe08c406f813d0bfa022432f402d82da2be41208331035a081414280a680530f9c055872c801b00140c3801509fe0c8400d80b719621a9c00385f100ce18ec4ad81cb06d600fc0f683df14ce00dc07787690ee2034432f8735006a011c026814915ce1c543dc8073023e09e40a5817b042e0acc05382951429001e190801b064e0c6400280b710ba229400388af0a0600342f8800b117e18ec4ad81ed07be0e3c06886650cbe21fc1da8465030e030c0d0817f00f222dc573800f0325009e13b8184801f1ae4093400d864e00144f08327001e005400380b70632043c45b842510ba00144578503114a0c8400d8197083604240be8267089e061c06180bb06d60032012c1c301a1003e190801b064e22ec05b885d000a001c45780cb01ea003a00cc2bf033a0f2c1f0400f864e22ec00588bf016e2174190801b01961a9418c88a5058a0bb41758af9069619e4006c1c31119002e37b8004800f001c00585fd064e207c18c88a5016e2174190801b000a2dd406c8a9f116e005427a86a70196035400b8cf8800f10ac190801b064e0c6445280b710ba0f340028007096a324c6308687116e003437b809b15f2091443f836b013d0036193800500ee2782003c3270642006c18c88a5016e001400a8c6110ba13fc06588bb0d4a0b1440f88b701aa2eac00b8b7b06960f6c00382ec801717f4190801b064e0c6445282c5103e02dc42e800509de144c2858015116e1a9c06580d51756005c5bd834b07b60bb44ad800795f219e2002c0cd000a17f4028800700ca0012003c0bd08521b1a002c007003a0a4c18c812b0036033405b80050be2035c0698087004e0434062866502c6002c0078213001a1a243468687069607e41b7804b01a2072409f81aa801f002c003812b003602dc00e8319019a00142f88027021a035c06286a10526034c32f8665005200540c880cb0b061a242c78ae713f601bc04084ef02d201a402180d1039205dc03684a10eee321c485400d8016001c095801b016e007418c80cd000a17c4013810d01ae031435080d30052084c51b81bf001a0b1417489a70eee1d5407380eb13e90036002800701a617c400e8213146e06fc0058319019a009c095801b0072240a005c0050be2001c00e829301a619940b184870256006c05b8319019a009c08680d7018a1a840438029114a22bc45b82c5020213ec20d800b04261a2451b85af009606fc1f980a5001a0ba43b48771137e0b543a6813507760ef421981f70092))) (q (q (ReplayFast.packedGroup 4 0x3400981e519261a1c00a801910f200a4081816b06d603441da81068033001c000801303ca0054106832100360b146498687085602dc18c800307de00140618017109225344ca86a503a616142eb8ac30dee002458687690ede26644e2871300ee0a040a081250081005e080818f0eea039a00ac327016e000400985130bfa0c6400181e5025e03cc2438c930d0e001c190801b000a218c487890b03ba061c06181d309f2156c3ea828e8027000405b8319000e0c8400d80050026218c48186f7020a244c06f812c8027000405b83190006001c190801b000a004c43c899512d6030c37b84f900a6041433880251345004e190801b058a109400084b5000e0fbc00280b70d4a074c00a881710d221d443680290ab6004c081816b06d60184068810b0ed21b341da89bf0212204437a82830ca2007a00ac0c315861dc439d818f0e7a259a006c001016e0c6400180070642006c193800510b6221444d884f112e01f427c80090392223c212810902fa066c02985db05ea080c0b0815b0ca21a3c37b889f00ee031c06883b503790026190801b0d4a000400385fd0a2607942c2820d01ce04bc2eb8098800731840874001800e0c8400d8319000a02dc00a800d005e000442d8003113632345a1803b111e066444b4003801a000400480050362) (ReplayFast.packedGroup 3 0x2c0e3817d0292009c0d9815b02aa06bc0688087037219440e286cd076a00cc40a86f4801b000400383270632001405b800d01b2003c00981c904da0962009c001001a0c9c05b80d9000e0c8400d8319000a004c43189030dee0414033891280270004006800f064e02dc06c80070642006c18c8005002a006400b8967020a019c0094019801a0054000800f064e02dc06c84250be2001c190801b063200140a48185036613bc043810506d6032200ac001001e0c9c05b80d9096a001c190801b0632001400a826d0051005643a886d058a0fbc10680ad042a05ac009c6f7038d003600084b5000e0c8400d8005016e)) (q (ReplayFast.packedGroup 2 0x51c00084b5001e00840e980b7000a0c641938013000626640808009084a071c084817d04ce114a008c00d016e004443e4013828e0f34431803d19aa0e3c37b8092801f0c640068001000a153c6688001001e00342a7800512ae00040078327016e0364212800d0a9e17c4003832100360fbc18c80050ab6) (ReplayFast.packedGroup 0 0x1d001a00042a7800b0022001c190801b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724135 : (runProg 6 (evenMask 217) (s1724135,get4 s1724135 0) p1724135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h60 h63 h64 h92 h110 h120 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724135 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z916,Z1730,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z503,Z4037,Z503,Z503⟩,Z1358,Z2238,Z3319⟩,⟨⟨Z765,Z4122,Z765,Z765⟩,Z1535,(R Z2486 u128 128),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,Z973,Z1791,Z2760⟩,⟨⟨(R u71 Z370 71),Z3980,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,(R u57 Z2067 57),(R u57 Z2953 57)⟩,⟨⟨(R Z570 u28 28),Z4056,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u124 (R u92 Z1433 92) 124),Z2276,Z3384⟩,⟨⟨Z804,Z4153,Z804,Z804⟩,Z1553,Z2563,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,Z1865,(R u120 Z2793 120)⟩,⟨⟨Z451,Z3999,Z451,Z451⟩,Z1229,Z2141,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z635,Z4077,Z635,Z635⟩,Z1495,(R u110 Z2367 110),Z3445⟩,⟨Z865,Z1581,Z2618,Z3721⟩⟩,⟨⟨⟨Z190,Z3942,Z190,Z190⟩,Z1102,(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z481,Z4018,Z481,Z481⟩,(R u121 Z1279 121),Z2198,(R u110 Z3204 110)⟩,⟨⟨(R u7 Z722 7),Z4103,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1511,(R u63 Z2394 63),Z3524⟩,⟨Z895,(R Z1656 u128 128),(R u124 Z2675 124),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1750,(R u37 Z2710 37)⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,(R u71 Z1163 71),Z2022,(R u121 Z2936 121)⟩,⟨⟨Z519,Z4041,Z519,Z519⟩,(R Z1365 u28 28),(R u124 Z2255 124),Z3327⟩,⟨⟨Z772,Z4132,Z772,Z772⟩,Z1539,(R u57 Z2497 57),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3904,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z992 u28 28),Z1817,Z2772⟩,⟨⟨(R u1 Z405 1),Z3984,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1206 u56 56),(R u57 Z2080 57),Z2999⟩,⟨⟨(R u92 Z586 92),Z4060,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u124 (R u92 Z1439 92) 124),(R u110 (R u101 Z2310 101) 110),Z3390⟩,⟨(R u1 Z827 1),Z1559,Z2567,Z3665⟩⟩,⟨⟨⟨Z156,Z3923,Z156,Z156⟩,Z1054,Z1870,Z2797⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R u57 Z1244 57),Z2145,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z673,Z4085,Z673,Z673⟩,Z1499,(R u110 Z2371 110),Z3463⟩,⟨Z873,(R Z1604 u127 127),Z2642,Z3754⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3946,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1120,(R u110 (R u101 Z1936 101) 110),(R u57 Z2915 57)⟩,⟨⟨Z485,Z4022,Z485,Z485⟩,(R Z1310 u28 28),Z2219,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u71 Z733 71),Z4107,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1515,Z2409,Z3563⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),(R u120 Z2679 120),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,Z1758,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z342 7),Z3969,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨⟨Z538,Z4045,Z538,Z538⟩,(R u92 Z1372 92),(R u124 Z2261 124),Z3334⟩,⟨⟨Z779,Z4138,Z779,Z779⟩,Z1543,(R u121 Z2523 121),Z3620⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,(R u92 Z998 92),Z1839,(R u120 Z2781 120)⟩,⟨⟨(R u65 Z422 65),Z3988,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u120 Z1217 120),(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨⟨Z602,Z4067,Z602,Z602⟩,Z1469,(R u101 Z2322 101),Z3427⟩,⟨(R u65 Z843 65),Z1564,(R Z2589 u122 122),Z3707⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z1076,(R u101 Z1892 101),Z2806⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,(R u57 Z1251 57),(R u110 Z2161 110),(R u121 Z3136 121)⟩,⟨⟨Z684,Z4089,Z684,Z684⟩,Z1503,(R u110 Z2375 110),Z3505⟩,⟨Z878,(R u64 Z1610 64),Z2646,Z3759⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3950,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,(R u110 (R u101 Z1940 101) 110),(R u57 Z2919 57)⟩,⟨⟨Z489,Z4026,Z489,Z489⟩,(R Z1314 u28 28),Z2224,(R u63 Z3226 63)⟩,⟨⟨(R u71 Z745 71),Z4114,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1524,Z2435,Z3569⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),(R u124 (R u120 Z2684 120) 124),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3896,(R u1 Z37 1),(R u1 Z37 1)⟩,Z964,Z1765,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z365 71),Z3973,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u120 Z2056 120),(R u121 Z2944 121)⟩,⟨⟨Z551,Z4052,Z551,Z551⟩,(R u124 (R u92 Z1427 92) 124),(R u124 Z2266 124),Z3339⟩,⟨⟨Z791,Z4145,Z791,Z791⟩,Z1547,Z2537,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1013 92),Z1844,Z2788⟩,⟨⟨Z440,Z3992,Z440,Z440⟩,(R u120 Z1224 120),Z2126,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z624 u5 5),Z4071,(R Z624 u5 5),(R Z624 u5 5)⟩,Z1487,(R u110 Z2361 110),Z3436⟩,⟨(R u65 Z851 65),(R u63 Z1569 63),Z2594,Z3713⟩⟩,⟨⟨⟨Z185,Z3936,Z185,Z185⟩,Z1083,(R u101 Z1899 101),(R Z2858 u127 127)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,(R u121 Z1270 121),Z2191,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z710 7),Z4093,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1507,Z2382,Z3512⟩,⟨Z883,(R u64 Z1626 64),Z2657,Z3776⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3954,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R u92 Z1328 92),Z2230,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,Z1531,(R Z2457 u46 46),Z3577⟩,⟨Z912,Z1726,(R u124 Z2688 124),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,Z1732,(R u124 Z2693 124)⟩,⟨⟨(R u71 Z331 71),Z3962,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z509,Z4038,Z509,Z509⟩,(R Z1362 u28 28),Z2241,Z3321⟩,⟨⟨Z769,Z4123,Z769,Z769⟩,Z1536,Z2488,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,Z974,Z1799,Z2762⟩,⟨⟨Z386,Z3981,Z386,Z386⟩,Z1194,(R u57 Z2070 57),(R u57 Z2954 57)⟩,⟨⟨(R Z571 u28 28),Z4057,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u124 (R u92 Z1435 92) 124),(R u37 Z2294 37),Z3385⟩,⟨⟨Z811,Z4156,Z811,Z811⟩,Z1554,Z2564,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,Z1867,(R u120 Z2794 120)⟩,⟨⟨Z452,Z4000,Z452,Z452⟩,Z1235,(R Z2142 u46 46),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z644,Z4079,Z644,Z644⟩,Z1496,(R u110 Z2368 110),Z3446⟩,⟨Z866,Z1582,Z2619,Z3722⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,Z1106,(R u101 Z1932 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z482,Z4019,Z482,Z482⟩,(R u121 Z1280 121),Z2205,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4104,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1512,Z2395,Z3530⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2676,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1752,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z336 7),Z3966,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),Z2029,(R u121 Z2937 121)⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R Z1366 u28 28),(R u124 Z2257 124),Z3328⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1540,(R u57 Z2503 57),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3905,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z994 u28 28),Z1818,Z2773⟩,⟨⟨Z410,Z3985,Z410,Z410⟩,Z1210,(R u121 Z2093 121),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u92 Z589 92),Z4063,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u124 (R u92 Z1440 92) 124),(R u110 (R u101 Z2311 101) 110),Z3401⟩,⟨(R u1 Z830 1),(R u63 Z1560 63),Z2573,Z3670⟩⟩,⟨⟨⟨Z157,Z3924,Z157,Z157⟩,Z1058,(R u37 Z1873 37),Z2798⟩,⟨⟨Z456,Z4004,Z456,Z456⟩,(R u57 Z1245 57),(R u110 Z2154 110),(R u57 Z3112 57)⟩,⟨⟨(R Z675 u46 46),Z4086,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1500,(R u110 Z2372 110),Z3469⟩,⟨Z875,(R Z1605 u127 127),Z2643,Z3756⟩⟩,⟨⟨⟨Z287,Z3947,Z287,Z287⟩,Z1121,(R u101 Z1937 101),(R u57 Z2916 57)⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,(R Z1311 u28 28),Z2220,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u71 Z736 71),Z4108,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1517,Z2415,Z3564⟩,⟨Z905,(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,Z940,Z1760,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z343 7),Z3970,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨Z540,Z4048,Z540,Z540⟩,(R u92 Z1375 92),(R u124 Z2263 124),Z3335⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,Z1544,(R u121 Z2525 121),Z3632⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,(R u92 Z1001 92),Z1840,(R u120 Z2783 120)⟩,⟨⟨(R u65 Z424 65),Z3989,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,Z1470,(R u110 Z2356 110),Z3432⟩,⟨(R u65 Z845 65),Z1565,(R Z2591 u122 122),Z3708⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,Z1077,(R u101 Z1895 101),(R u63 Z2817 63)⟩,⟨⟨Z470,Z4008,Z470,Z470⟩,(R u57 Z1253 57),(R Z2167 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u110 Z696 110),Z4090,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1504,(R u110 Z2376 110),Z3508⟩,⟨Z879,(R u64 Z1615 64),Z2647,Z3763⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3951,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,(R u101 Z1941 101),(R u57 Z2920 57)⟩,⟨⟨Z490,Z4027,Z490,Z490⟩,(R u92 Z1317 92),Z2225,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z746 71),Z4115,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1528,Z2444,Z3570⟩,⟨Z909,Z1712,(R u120 Z2685 120),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3897,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,Z1773,Z2748⟩,⟨⟨(R u71 Z366 71),Z3974,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,(R u120 Z2057 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z557,Z4053,Z557,Z557⟩,(R u124 (R u92 Z1429 92) 124),(R u124 Z2268 124),Z3351⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,Z1549,Z2541,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3916,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,Z1849,(R u120 Z2790 120)⟩,⟨⟨Z443,Z3993,Z443,Z443⟩,(R u120 Z1226 120),(R Z2138 u46 46),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R Z625 u5 5),Z4072,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1488,(R u110 Z2362 110),Z3437⟩,⟨(R u65 Z856 65),(R u63 Z1571 63),Z2604,Z3715⟩⟩,⟨⟨⟨Z186,Z3939,Z186,Z186⟩,Z1087,(R u101 Z1901 101),(R u120 Z2901 120)⟩,⟨⟨Z477,Z4012,Z477,Z477⟩,(R u121 Z1271 121),Z2193,(R Z3155 u127 127)⟩,⟨⟨(R u7 Z713 7),Z4094,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1508,(R u63 Z2388 63),Z3514⟩,⟨Z884,(R Z1627 u28 28),Z2663,Z3778⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3955,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R Z1339 u122 122),Z2232,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z759,Z4119,Z759,Z759⟩,Z1532,(R u110 Z2463 110),Z3578⟩,⟨Z913,Z1727,Z2689,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,Z1737,Z2700⟩,⟨⟨(R u71 Z332 71),Z3963,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z2929 57)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,(R Z1363 u28 28),Z2250,Z3322⟩,⟨⟨Z770,Z4128,Z770,Z770⟩,Z1537,(R u57 Z2490 57),Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3902,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,Z1813,Z2770⟩,⟨⟨Z387,Z3982,Z387,Z387⟩,Z1196,(R u57 Z2074 57),(R u57 Z2955 57)⟩,⟨⟨(R Z572 u28 28),Z4058,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u124 (R u92 Z1436 92) 124),(R u110 (R u101 Z2304 101) 110),Z3386⟩,⟨⟨(R u1 Z814 1),Z4160,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u63 Z1557 63),Z2565,Z3660⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,(R Z1046 u5 5),Z1868,(R u120 Z2795 120)⟩,⟨⟨Z453,Z4001,Z453,Z453⟩,(R u57 Z1239 57),(R Z2143 u46 46),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z647 u69 69),Z4080,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1497,(R u110 Z2369 110),Z3449⟩,⟨Z868,Z1590,Z2623,Z3724⟩⟩,⟨⟨⟨Z261,Z3944,Z261,Z261⟩,Z1108,(R u110 (R u101 Z1933 101) 110),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z483,Z4020,Z483,Z483⟩,Z1288,Z2217,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R u7 Z725 7),Z4105,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1513,(R u63 Z2401 63),Z3534⟩,⟨Z899,(R u37 (R u1 Z1672 1) 37),Z2677,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,Z1754,(R u101 Z2732 101)⟩,⟨⟨(R u7 Z339 7),Z3967,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),(R Z2034 u56 56),(R u121 Z2938 121)⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,(R u92 Z1369 92),(R u124 Z2259 124),Z3331⟩,⟨⟨Z776,Z4134,Z776,Z776⟩,Z1541,(R u121 Z2516 121),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3906,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z995 u28 28),Z1822,(R Z2777 u56 56)⟩,⟨⟨(R u65 Z415 65),Z3986,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1212 120),(R u121 Z2096 121),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z594,Z4065,Z594,Z594⟩,(R u92 Z1441 92),(R u101 Z2316 101),Z3424⟩,⟨Z833,(R u63 Z1562 63),Z2583,Z3689⟩⟩,⟨⟨⟨Z158,Z3925,Z158,Z158⟩,(R Z1072 u69 69),(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z459,Z4005,Z459,Z459⟩,(R u57 Z1248 57),(R u110 Z2156 110),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z678 u46 46),Z4087,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1501,(R u110 Z2373 110),Z3477⟩,⟨Z876,Z1606,Z2644,Z3757⟩⟩,⟨⟨⟨Z290,Z3948,Z290,Z290⟩,Z1123,(R u101 Z1938 101),(R u57 Z2917 57)⟩,⟨⟨Z487,Z4024,Z487,Z487⟩,(R Z1312 u28 28),Z2221,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u71 Z739 71),Z4109,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1518,(R Z2432 u127 127),Z3566⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R u124 Z2681 124),Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z943,Z1761,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z344 7),Z3971,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R u120 Z2054 120),(R u121 Z2942 121)⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,Z1393,Z2264,Z3337⟩,⟨⟨Z782,Z4141,Z782,Z782⟩,Z1545,(R u121 Z2529 121),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1007 92),Z1842,Z2784⟩,⟨⟨(R u65 Z427 65),Z3990,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1222,Z2117,(R u57 Z3015 57)⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,Z1478,(R u110 Z2358 110),Z3433⟩,⟨(R u65 Z847 65),(R u63 Z1566 63),(R Z2592 u122 122),Z3710⟩⟩,⟨⟨⟨Z164,Z3930,Z164,Z164⟩,Z1078,(R u101 Z1896 101),(R u63 Z2824 63)⟩,⟨⟨Z472,Z4009,Z472,Z472⟩,(R u57 Z1254 57),Z2170,(R u121 Z3138 121)⟩,⟨⟨(R u110 Z697 110),Z4091,(R u110 Z697 110),(R u110 Z697 110)⟩,Z1505,(R u110 Z2377 110),Z3509⟩,⟨Z880,(R u64 Z1616 64),Z2650,Z3764⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3952,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1127,Z1958,(R u57 Z2921 57)⟩,⟨⟨Z492,Z4028,Z492,Z492⟩,(R u92 Z1325 92),Z2227,(R u63 Z3237 63)⟩,⟨⟨(R u71 Z748 71),Z4116,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1529,(R u64 Z2445 64),Z3572⟩,⟨Z910,Z1723,(R u120 Z2686 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,Z1787,Z2753⟩,⟨⟨(R u71 Z367 71),Z3975,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,Z2059,(R u57 Z2951 57)⟩,⟨⟨(R Z567 u28 28),Z4054,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u124 (R u92 Z1430 92) 124),(R u124 Z2269 124),Z3373⟩,⟨⟨Z798,Z4148,Z798,Z798⟩,Z1550,Z2553,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3917,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,Z1855,(R u120 Z2791 120)⟩,⟨⟨Z444,Z3994,Z444,Z444⟩,(R u120 Z1227 120),(R Z2139 u46 46),(R u121 Z3039 121)⟩,⟨⟨Z628,Z4073,Z628,Z628⟩,Z1489,(R u110 Z2365 110),Z3439⟩,⟨Z859,(R u63 Z1572 63),Z2615,Z3716⟩⟩,⟨⟨⟨Z188,Z3940,Z188,Z188⟩,Z1092,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,(R u121 Z1274 121),Z2194,Z3158⟩,⟨⟨(R u7 Z714 7),Z4099,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1509,Z2389,Z3515⟩,⟨Z891,(R u92 Z1637 92),(R (R Z2668 u56 56) u60 60),Z3780⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3958,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,Z1341,Z2234,(R u64 Z3280 64)⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,Z1533,(R u110 Z2472 110),Z3579⟩,⟨Z914,Z1728,(R u124 (R u120 Z2690 120) 124),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1749,(R u37 Z2703 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3964,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),Z2011,(R u121 Z2935 121)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,(R Z1364 u28 28),(R u124 Z2252 124),Z3325⟩,⟨⟨Z771,Z4129,Z771,Z771⟩,Z1538,(R u57 Z2493 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3903,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z991 u28 28),Z1814,Z2771⟩,⟨⟨(R u1 Z398 1),Z3983,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,(R u57 Z2076 57),(R u57 Z2956 57)⟩,⟨⟨(R u92 Z580 92),Z4059,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u124 (R u92 Z1438 92) 124),(R u110 (R u101 Z2307 101) 110),Z3388⟩,⟨(R u1 Z823 1),Z1558,Z2566,Z3663⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,Z1051,Z1869,Z2796⟩,⟨⟨Z454,Z4002,Z454,Z454⟩,(R u57 Z1242 57),(R u110 Z2144 110),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z652,Z4081,Z652,Z652⟩,Z1498,(R u110 Z2370 110),Z3456⟩,⟨Z869,Z1591,Z2641,Z3753⟩⟩,⟨⟨⟨Z264,Z3945,Z264,Z264⟩,Z1113,(R u101 Z1934 101),(R u57 Z2914 57)⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,(R Z1309 u28 28),Z2218,(R u64 (R u63 Z3218 63) 64)⟩,⟨⟨Z728,Z4106,Z728,Z728⟩,Z1514,Z2404,Z3550⟩,⟨Z902,(R u37 (R u1 Z1677 1) 37),(R u124 (R u120 Z2678 120) 124),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,Z1755,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z341 7),Z3968,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨⟨Z535,Z4044,Z535,Z535⟩,(R u92 Z1370 92),Z2260,Z3333⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1542,(R u121 Z2519 121),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z996 u28 28),Z1825,(R u120 Z2780 120)⟩,⟨⟨(R u65 Z418 65),Z3987,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1215 120),(R u121 Z2100 121),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,Z1447,(R u101 Z2317 101),Z3425⟩,⟨(R u65 Z840 65),(R u63 Z1563 63),(R Z2588 u122 122),Z3690⟩⟩,⟨⟨⟨Z159,Z3926,Z159,Z159⟩,(R Z1075 u69 69),(R u101 Z1889 101),Z2804⟩,⟨⟨Z460,Z4006,Z460,Z460⟩,(R u57 Z1250 57),Z2158,(R u57 Z3123 57)⟩,⟨⟨Z680,Z4088,Z680,Z680⟩,Z1502,(R u110 Z2374 110),Z3501⟩,⟨Z877,Z1608,Z2645,Z3758⟩⟩,⟨⟨⟨Z293,Z3949,Z293,Z293⟩,Z1124,(R u110 (R u101 Z1939 101) 110),(R u57 Z2918 57)⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,Z1313,Z2223,(R u63 Z3225 63)⟩,⟨⟨(R u71 Z742 71),Z4112,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1519,(R Z2434 u127 127),Z3568⟩,⟨Z907,(R u101 (R u65 Z1703 65) 101),(R u124 Z2682 124),Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,Z947,Z1763,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z364 71),Z3972,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2055,(R u121 Z2943 121)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,(R u124 (R u92 Z1424 92) 124),(R u124 Z2265 124),Z3338⟩,⟨⟨Z787,Z4142,Z787,Z787⟩,Z1546,(R u121 Z2532 121),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1010 92),Z1843,Z2786⟩,⟨⟨Z436,Z3991,Z436,Z436⟩,(R u120 Z1223 120),Z2119,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z621 u5 5),Z4070,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1482,(R u110 Z2359 110),Z3434⟩,⟨(R u65 Z849 65),(R u63 Z1568 63),(R Z2593 u122 122),Z3712⟩⟩,⟨⟨⟨Z183,Z3935,Z183,Z183⟩,Z1080,(R u101 Z1898 101),(R u120 Z2833 120)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,(R u121 Z1268 121),Z2185,(R u121 Z3149 121)⟩,⟨⟨Z699,Z4092,Z699,Z699⟩,Z1506,(R u110 Z2380 110),Z3510⟩,⟨Z882,(R u64 Z1622 64),Z2651,Z3775⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3953,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,(R u92 Z1326 92),Z2228,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u71 Z749 71),Z4117,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1530,(R u64 Z2455 64),Z3574⟩,⟨Z911,Z1724,(R u124 Z2687 124),Z3833⟩⟩⟩,⟨⟨⟨⟨Z61,Z3899,Z61,Z61⟩,Z971,Z1788,Z2758⟩,⟨⟨(R u71 Z368 71),Z3978,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1187,Z2064,(R u57 Z2952 57)⟩,⟨⟨(R Z569 u28 28),Z4055,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1431 92),Z2271,Z3382⟩,⟨⟨Z800,Z4151,Z800,Z800⟩,Z1552,Z2562,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1025,Z1857,(R u120 Z2792 120)⟩,⟨⟨Z450,Z3997,Z450,Z450⟩,(R u120 Z1228 120),(R Z2140 u46 46),(R u121 Z3041 121)⟩,⟨⟨Z631,Z4074,Z631,Z631⟩,Z1494,(R u110 Z2366 110),Z3443⟩,⟨Z864,Z1580,Z2616,Z3718⟩⟩,⟨⟨⟨Z189,Z3941,Z189,Z189⟩,Z1098,Z1905,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z480,Z4017,Z480,Z480⟩,(R u121 Z1277 121),Z2195,(R Z3183 u46 46)⟩,⟨⟨(R u7 Z716 7),Z4100,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1510,(R u63 Z2392 63),Z3521⟩,⟨Z894,(R u92 Z1643 92),(R u120 Z2674 120),Z3782⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3960,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z500,Z4036,Z500,Z500⟩,Z1353,Z2236,Z3317⟩,⟨⟨Z764,Z4121,Z764,Z764⟩,Z1534,Z2479,Z3589⟩,⟨Z915,Z1729,(R u124 (R u120 Z2691 120) 124),Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724135 ok1724135)
