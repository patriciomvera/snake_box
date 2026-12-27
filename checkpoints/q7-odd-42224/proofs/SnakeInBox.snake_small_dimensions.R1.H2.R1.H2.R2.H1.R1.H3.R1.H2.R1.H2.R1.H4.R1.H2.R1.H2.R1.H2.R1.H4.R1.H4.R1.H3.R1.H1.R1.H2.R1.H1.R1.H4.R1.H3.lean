import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 16644751446) (lf 93469629776035) (lf 93469629776035)) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (lf 102816082649251) (lf 53331750363153) (lf 132507192090855)) (node (node (lf 1237015) (lf 13892780056) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 136903762043093) (lf 1007723)) (node (node (lf 121506572230797) (lf 117660227125306) (lf 121506572230797) (lf 121506572230797)) (lf 4362592315) (lf 6376054815) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (lf 92370051022980) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 8855378520966094717072) (lf 13577312605488510992464)) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (lf 303125) (lf 136904298930329) (lf 1720442135784439870)) (node (node (lf 4228112407) (lf 16644571200) (lf 4228112407) (lf 4228112407)) (lf 106115691372703) (lf 53332555800657) (lf 3326247))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (lf 127005338427555) (lf 1679437) (lf 130857723322538)) (node (node (lf 7674638256168252833928) (lf 12214255623) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 12544182333624451366932) (lf 9445818464107209818288)) (node (node (lf 10268893333) (lf 123156577386536) (lf 10268893333) (lf 10268893333)) (lf 12282306713) (lf 53332555816989) (lf 3162371)) (node (node (lf 35736342749209) (lf 16913031292) (lf 35736342749209) (lf 35736342749209)) (lf 1153027620231053472) (lf 843875) (lf 3391797))) (node (node (node (lf 110510650499205) (lf 3408231) (lf 110510650499205) (lf 110510650499205)) (lf 11879653543) (lf 14832738445) (lf 132507057627309)) (node (node (lf 1677893637) (lf 16107044871) (lf 1677893637) (lf 1677893637)) (lf 62125695672337) (lf 118761685827734) (lf 2072789)) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (lf 12752216218) (lf 139103053766813) (lf 3227913)) (node (node (lf 123705863954589) (lf 15435874383) (lf 123705863954589) (lf 123705863954589)) (lf 112713432342661) (lf 1603340847549022244) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 16644833376) (lf 2751766563) (lf 2751766563)) (lf 57729796874249) (lf 7047274569)) (node (node (lf 385041) (lf 3539313) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 1080995317913796814)) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 123709622509721) (lf 2072701)) (node (node (lf 720662262378037388) (lf 16644522042) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362592303) (lf 123710025162911) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (lf 56627600613411) (lf 745549) (lf 136905372803241)) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (lf 1062944631225090188) (lf 5704933395) (lf 13577312605488242360368)) (node (node (lf 7896026205551422750854) (lf 138548935098396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 141304224751857)) (node (node (lf 10805829783) (lf 14227767363) (lf 10805829783) (lf 10805829783)) (lf 860289795624386718) (lf 12986944728738600517664) (lf 3457321))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 6241755205) (lf 8389533805)) (node (node (lf 82814444134824463330082835) (lf 12886007872) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 990910679573102740) (lf 974947)) (node (node (lf 10268876937) (lf 138549740404776) (lf 10268876937) (lf 10268876937)) (lf 16711688361) (lf 68725987057749) (lf 3252619)) (node (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 811075) (lf 6913024035) (lf 3522869))) (node (node (node (lf 110511187435657) (lf 3539303) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 647239) (lf 1957999)) (node (node (lf 5704491029) (lf 16912449543) (lf 5704491029) (lf 5704491029)) (lf 62126769446929) (lf 53332287348821) (lf 974903)) (node (node (lf 102815008776339) (lf 12214460470) (lf 102815008776339) (lf 102815008776339)) (lf 483373) (lf 123709890863261) (lf 3162383)) (node (node (lf 123705863938201) (lf 2031695) (lf 123705863938201) (lf 123705863938201)) (lf 954873085387358340) (lf 61029808136231) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 2751766533) (lf 138553901154406) (lf 2751766533) (lf 2751766533)) (lf 99135754527523827993837576) (lf 57731273269289)) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (lf 90673421184014633310388236) (lf 132506252353741) (lf 1974385)) (node (node (lf 47832446984211) (lf 92369446043676) (lf 47832446984211) (lf 47832446984211)) (lf 483379) (lf 123709622493385) (lf 16980484317)) (node (node (lf 990878240020267148) (lf 109964048269376) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228341791) (lf 1004422578034032798) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (lf 30239724199971) (lf 1794253) (lf 1117024664621220008)) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (lf 4228259887) (lf 1744981) (lf 132507192107217)) (node (node (lf 48930482233367) (lf 105564391079976) (lf 48930482233367) (lf 48930482233367)) (lf 11437512784544503480342) (lf 104576584825608357357961242) (lf 141304224686273)) (node (node (lf 12819095707) (lf 15033983072) (lf 12819095707) (lf 12819095707)) (lf 4362477601) (lf 123710025212065) (lf 3244331))) (node (node (node (lf 40134925950981) (lf 3539297) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663433) (lf 14027432133) (lf 8389501005)) (node (node (lf 84672462880915) (lf 14227767303) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 1007699)) (node (node (lf 14563877001) (lf 116559775957036) (lf 14563877001) (lf 14563877001)) (lf 136352328237224) (lf 68725987057693) (lf 3326211)) (node (node (lf 53328528744465) (lf 16644636744) (lf 53328528744465) (lf 53328528744465)) (lf 46734412161093) (lf 6644342821) (lf 3473719))) (node (node (node (lf 7379454313395251101828) (lf 3195245) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58826892337187) (lf 1695943) (lf 7584211047)) (node (node (lf 117108525670547) (lf 94568200896536) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 53332287348761) (lf 2105593)) (node (node (lf 981886983952621714) (lf 123157516910646) (lf 981886983952621714) (lf 981886983952621714)) (lf 532509) (lf 9298167940976811344076) (lf 3293455)) (node (node (lf 123708011454617) (lf 117661971955796) (lf 123708011454617) (lf 123708011454617)) (lf 98530627489893313900199942) (lf 108203214782563847118569510) (lf 3195205)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 303109) (lf 114912455614601) (lf 62129453998121)) (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 130303739125925) (lf 132505178546321) (lf 62129856913457)) (node (node (lf 118207768879251) (lf 109961632350236) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 119311307448473) (lf 7986733119)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (lf 106115691405495) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 1794243) (lf 109412288176133265261609002)) (node (node (lf 14026940553) (lf 10470088732) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 48933972254741) (lf 132507057660081)) (node (node (lf 10330573015638421454868) (lf 11274936360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 104465886920854) (lf 122060556427418) (lf 141303956119745)) (node (node (lf 14966841503) (lf 16107724912) (lf 14966841503) (lf 14966841503)) (lf 17248559295) (lf 9445746397716005191840) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3457381) (lf 40134926082057) (lf 40134926082057)) (lf 10920940888539839889416) (lf 14832738501) (lf 132507057873069)) (node (node (lf 46731190509587) (lf 15033171975) (lf 46731190509587) (lf 46731190509587)) (lf 62125695688745) (lf 122609976533143) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 131952938975276) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124557991190806554) (lf 105181121531399715726917660) (lf 3514795)) (node (node (lf 87046200935750735069642768) (lf 14362001487) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5704884293) (lf 7315431461) (lf 3195197))) (node (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (lf 129204361732267) (lf 53331750395977) (lf 61030076833839)) (node (node (lf 702645114753925252) (lf 10201096216) (lf 702645114753925252) (lf 702645114753925252)) (lf 132504104607919) (lf 48933972287513) (lf 17249018073)) (node (node (lf 88521223397517) (lf 138550679928886) (lf 88521223397517) (lf 88521223397517)) (lf 1024045) (lf 6510338135) (lf 3522835)) (node (node (lf 2617548835) (lf 16644735060) (lf 2617548835) (lf 2617548835)) (lf 7896134315035445444742) (lf 130857454854342) (lf 3342663))))) (node (node (node (node (node (lf 548883) (lf 3490121) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 918820095555379332) (lf 3457393) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167055019) (lf 62127843385361) (lf 132507192090799)) (node (node (lf 17044108140563) (lf 116558433779736) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607917) (lf 119311441764505) (lf 1007707)) (node (node (lf 121506840682645) (lf 123157785346106) (lf 121506840682645) (lf 121506840682645)) (lf 35738356211759) (lf 105784551419033653416149022) (lf 3326231))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (lf 94569275629700) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 2214731785) (lf 3506557) (lf 2214731785) (lf 2214731785)) (lf 792728653582860428) (lf 8855446076609906966672) (lf 13577312605488510992432)) (node (node (lf 118209782210711) (lf 126454307012636) (lf 118209782210711) (lf 118209782210711)) (lf 169328146415636) (lf 136903761928345) (lf 1720442135247568958)) (node (node (lf 6375596055) (lf 138551351017536) (lf 6375596055) (lf 6375596055)) (lf 105015911309487) (lf 53332555735073) (lf 3375401))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 5436448837) (lf 1941613)) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (node (lf 10805780631) (lf 126455112319016) (lf 10805780631) (lf 10805780631)) (lf 16711606441) (lf 68725718605909) (lf 3187075)) (node (node (lf 53328528793625) (lf 13422420040) (lf 53328528793625) (lf 53328528793625)) (lf 565315) (lf 876643) (lf 3424565))) (node (node (node (lf 92919001325701) (lf 3424615) (lf 92919001325701) (lf 92919001325701)) (lf 11342766217) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 46730922074117) (lf 16107233392) (lf 46730922074117) (lf 46730922074117)) (lf 35737416572945) (lf 999917878962077846) (lf 16913465556)) (node (node (lf 102814874558611) (lf 12214362166) (lf 102814874558611) (lf 102814874558611)) (lf 104466155389082) (lf 123709890928845) (lf 3326217)) (node (node (lf 123708011454623) (lf 15436734566) (lf 123708011454623) (lf 123708011454623)) (lf 117111478853765) (lf 1603340847951675428) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 138553498501216) (lf 303139) (lf 303139)) (lf 99135754527527676485877828) (lf 7047274537)) (node (node (lf 253959) (lf 3359091) (lf 253959) (lf 253959)) (lf 1053944579064422562) (lf 123709085556937) (lf 1080995317913600174)) (node (node (lf 47830836387863) (lf 131951596797976) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 136903762043081) (lf 8389615725)) (node (node (lf 8117288054694580748428) (lf 138550948364346) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592287) (lf 122610245099679) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 12175328519692063703106) (lf 132506789159081)) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (lf 1062946280693858444) (lf 6107619411) (lf 13577312604388730732592)) (node (node (lf 1253401) (lf 94569274638376) (lf 1253401) (lf 1253401)) (lf 11437512784544503578662) (lf 9150593986187708924056) (lf 141304224751841)) (node (node (lf 12819112095) (lf 14228676692) (lf 12819112095) (lf 12819112095)) (lf 1581121) (lf 12986944728738600452128) (lf 3506473))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 7315497029) (lf 7584194637)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1761367) (lf 974931)) (node (node (lf 14563877013) (lf 100067101294636) (lf 14563877013) (lf 14563877013)) (lf 16711688345) (lf 53332555767837) (lf 3260675)) (node (node (lf 53328528777233) (lf 123158724870216) (lf 53328528777233) (lf 53328528777233)) (lf 1614019) (lf 7047241797) (lf 3359031))) (node (node (node (lf 110512261177481) (lf 3359083) (lf 110512261177481) (lf 110512261177481)) (lf 15637815465) (lf 778319) (lf 62129856929895)) (node (node (lf 5704425477) (lf 16912539772) (lf 5704425477) (lf 5704425477)) (lf 91880723694654925561987088) (lf 48934106603593) (lf 7986798679)) (node (node (lf 120409073901723) (lf 13893025846) (lf 120409073901723) (lf 120409073901723)) (lf 483357) (lf 139103322218653) (lf 3211535)) (node (node (lf 106113677893777) (lf 2031823) (lf 106113677893777) (lf 106113677893777)) (lf 954875284410613892) (lf 108203214782563847118798918) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 335909) (lf 16644964464) (lf 335909) (lf 335909)) (lf 99135754527527676485877768) (lf 7584161865)) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 132505178579089) (lf 62129856946257)) (node (node (lf 47832447049751) (lf 100066027552796) (lf 47832447049751) (lf 47832447049751)) (lf 417827) (lf 136904298930389) (lf 140754468831452)) (node (node (lf 990879889489035404) (lf 12885549120) (lf 990879889489035404) (lf 990879889489035404)) (lf 4228309039) (lf 1843297) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (lf 56628540137507) (lf 1925325) (lf 1925227)) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 51132995625029) (lf 132507192107185)) (node (node (lf 48929945329673) (lf 11274838056) (lf 48929945329673) (lf 48929945329673)) (lf 12819292327) (lf 14967087323) (lf 141304224555201)) (node (node (lf 14966579355) (lf 15435874371) (lf 14966579355) (lf 14966579355)) (lf 1441187619047604256) (lf 141302345474257) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 3375461) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128457) (lf 14832771277) (lf 8389500973)) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 103367511432038939215052822) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 117659287601196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136351657033880) (lf 68725718556749) (lf 3350935)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (lf 5167980613) (lf 7315726405) (lf 3506487))) (node (node (node (lf 7379454317793767399558) (lf 3309933) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10994520702001000833058) (lf 1827023) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 48934106505241) (lf 2040041)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 1024065) (lf 8265136760400524181660) (lf 3326223)) (node (node (lf 123708011454609) (lf 123159530176596) (lf 123708011454609) (lf 123708011454609)) (lf 98531217785703672605851654) (lf 108203214782563297027211302) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 128107668906183) (lf 136905372803303)) (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 130303739125901) (lf 132506252353681) (lf 62129856716849)) (node (node (lf 118208171548823) (lf 13892812828) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 136903762026649) (lf 7449862207)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 53332690018385) (lf 3211559))) (node (node (node (lf 73735) (lf 3195229) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 1925315) (lf 16040960235)) (node (node (lf 11879587985) (lf 11274616839) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 51132995510293) (lf 9445818464107210014928)) (node (node (lf 10330573011789929414664) (lf 13892911144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953510057) (lf 1810525) (lf 141303419248833)) (node (node (lf 1318945) (lf 2031683) (lf 1318945) (lf 1318945)) (lf 141300197744801) (lf 9445746397716005126304) (lf 3309873))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940892388331929608) (lf 15906480325) (lf 139104127639725)) (node (node (lf 5704425491) (lf 15033491552) (lf 5704425491) (lf 5704425491)) (lf 62126769446959) (lf 122060287959238) (lf 13651140118577370775602)) (node (node (lf 10404369013426501156891) (lf 16644407340) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015911211163) (lf 139103322218715) (lf 3547567)) (node (node (lf 87046201075363972919820304) (lf 14362992726) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5704818693) (lf 1603340847951921220) (lf 3244349))) (node (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 62128917192781) (lf 7449960495)) (node (node (lf 954848893111279762) (lf 13087473688) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766697) (lf 53332287234073) (lf 16712016089)) (node (node (lf 121506840682651) (lf 105565599039546) (lf 121506840682651) (lf 121506840682651)) (lf 1024029) (lf 53332690001951) (lf 3178773)) (node (node (lf 11208532131) (lf 138552693194836) (lf 11208532131) (lf 11208532131)) (lf 8486430125394151096454) (lf 130857454854310) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 24741763391523) (lf 126458870415456) (lf 24741763391523) (lf 24741763391523)) (lf 44535120453641) (lf 1908841)) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167022243) (lf 62128917192721) (lf 132507192058031)) (node (node (lf 30238247673875) (lf 117657945423896) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833297) (lf 123709622509769) (lf 1007675)) (node (node (lf 121506840682637) (lf 126456320278586) (lf 121506840682637) (lf 121506840682637)) (lf 35738356211743) (lf 123710025195735) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907620) (lf 5839167571) (lf 111225344864161882050265136)) (node (node (lf 6715326495144419672198) (lf 131951865233436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 9150593986187843240136) (lf 1720439936224313406)) (node (node (lf 6375858207) (lf 13423370312) (lf 6375858207) (lf 6375858207)) (lf 105015911309471) (lf 53332287299617) (lf 3408169))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 6241787981) (lf 7584194667)) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 12544200349672429617172) (lf 9445818463007429755056)) (node (node (lf 10268893321) (lf 131952670539816) (lf 10268893321) (lf 10268893321)) (lf 16711606425) (lf 51133398294557) (lf 3195139)) (node (node (lf 53330676293663) (lf 13893173320) (lf 53330676293663) (lf 53330676293663)) (lf 581699) (lf 811043) (lf 3473717))) (node (node (node (lf 110511187370117) (lf 3457383) (lf 110511187370117) (lf 110511187370117)) (lf 11342749833) (lf 1695823) (lf 1080994218401956012)) (node (node (lf 5704458261) (lf 2031623) (lf 5704458261) (lf 5704458261)) (lf 62126769446953) (lf 122060220711062) (lf 974951)) (node (node (lf 120407060603027) (lf 13087719478) (lf 120407060603027) (lf 120407060603027)) (lf 12550750362) (lf 123709890928797) (lf 3178765)) (node (node (lf 88521223381137) (lf 16107044943) (lf 88521223381137) (lf 88521223381137)) (lf 954875284611965122) (lf 1892455) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 3020234789) (lf 131956831289446) (lf 3020234789) (lf 3020234789)) (lf 99135164195684672269221896) (lf 62129454243913)) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (lf 1417261) (lf 132505178579145) (lf 1080995317645164718)) (node (node (lf 47832447000599) (lf 16644243480) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497287824) (lf 119311441666201) (lf 8389501021)) (node (node (lf 990879889489084564) (lf 12885450816) (lf 990879889489084564) (lf 990879889489084564)) (lf 4228341815) (lf 1008928926708908190) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 1695949) (lf 136904835670185)) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 5839151123) (lf 132507192107241)) (node (node (lf 18143619768341) (lf 100066832859176) (lf 18143619768341) (lf 18143619768341)) (lf 11437512784544503578646) (lf 1794139) (lf 141304224751809)) (node (node (lf 14966595743) (lf 14362894422) (lf 14966595743) (lf 14966595743)) (lf 4362592305) (lf 12986944728738332016672) (lf 3522857))) (node (node (node (lf 22541666164741) (lf 3490145) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 5167947789) (lf 7584194605)) (node (node (lf 10403094675) (lf 1695751) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 103367511432038939215151174) (lf 974899)) (node (node (lf 10805780617) (lf 105564659515436) (lf 10805780617) (lf 10805780617)) (lf 16711491737) (lf 68725987057741) (lf 3285391)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 1630403) (lf 7315677253) (lf 3408183))) (node (node (node (lf 110512261243017) (lf 3441003) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 909391) (lf 7584211051)) (node (node (lf 83418980732527781374738436) (lf 85772107743256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 48934106603545) (lf 7986798647)) (node (node (lf 120409073868947) (lf 116560447045686) (lf 120409073868947) (lf 120409073868947)) (lf 1024059) (lf 121510330736797) (lf 3244303)) (node (node (lf 123705863938193) (lf 16912449615) (lf 123705863938193) (lf 123705863938193)) (lf 1630279) (lf 108203214782563847118798886) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 2751766533) (lf 138554572243056) (lf 2751766533) (lf 2751766533)) (lf 99135754527527676485861384) (lf 7584161833)) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 84023517438318590189256710) (lf 105563585773596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 417811) (lf 123709622493337) (lf 8255299679)) (node (node (lf 1302559) (lf 13893107776) (lf 1302559) (lf 1302559)) (lf 4228309023) (lf 53332690051161) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 1794255) (lf 7449976939)) (node (node (lf 10805715081) (lf 10200743943) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 51132995624981) (lf 132507192074449)) (node (node (lf 48930482233353) (lf 13087604776) (lf 48930482233353) (lf 48930482233353)) (lf 12819292311) (lf 14832853147) (lf 141303956250849)) (node (node (lf 12819095703) (lf 15436636262) (lf 12819095703) (lf 12819095703)) (lf 12953575601) (lf 9445746397716005191888) (lf 3457325))) (node (node (node (lf 40133852274697) (lf 3391845) (lf 40133852274697) (lf 40133852274697)) (lf 10920688686960707141640) (lf 15906513101) (lf 110016824881924623630434348)) (node (node (lf 1677893651) (lf 14362001415) (lf 1677893651) (lf 1677893651)) (lf 62125695688749) (lf 103367511432038389123694614) (lf 811091)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (lf 136352328122520) (lf 68725718556701) (lf 3449251)) (node (node (lf 53330676293649) (lf 14227767375) (lf 53330676293649) (lf 53330676293649)) (lf 5704851525) (lf 7315726373) (lf 3522871))) (node (node (node (lf 9887797112474236461060) (lf 3162479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 1958095) (lf 7584210991)) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 53332287332425) (lf 2040025)) (node (node (lf 85837127537679366701088780) (lf 131953610063926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8389140509) (lf 1826911) (lf 3358995)) (node (node (lf 7084274890716363292816) (lf 126458065109076) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 98531217821735768159698950) (lf 131407277777095) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 130304007577765) (lf 8855446076609906966728) (lf 62129722499121)) (node (node (lf 118209782161559) (lf 116558702215196) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 136904298930377) (lf 1720442135784570974)) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (lf 106115691405471) (lf 53332690018337) (lf 3227943))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 1925339) (lf 15906726059)) (node (node (lf 14027071633) (lf 11275395112) (lf 14027071633) (lf 14027071633)) (lf 11879702699) (lf 12544200349672429731908) (lf 9445818464107210014896)) (node (node (lf 10330573015638421454856) (lf 116559507521576) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12953510041) (lf 53332555817045) (lf 1157563659344281824)) (node (node (lf 18144022470681) (lf 2031811) (lf 18144022470681) (lf 18144022470681)) (lf 12953460897) (lf 9445746397715736690848) (lf 3326257))) (node (node (node (lf 79791760605864921497911300) (lf 3539301) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940892388331913224) (lf 13758931085) (lf 139104396091597)) (node (node (lf 1946361877) (lf 15435874311) (lf 1946361877) (lf 1946361877)) (lf 26941055115281) (lf 999917878962077846) (lf 2072825)) (node (node (lf 87421711769747) (lf 138550008840236) (lf 87421711769747) (lf 87421711769747)) (lf 104466155389082) (lf 123709890977949) (lf 3178761)) (node (node (lf 88521357631641) (lf 15033172047) (lf 88521357631641) (lf 88521357631641)) (lf 97926090784102505085681668) (lf 1603340847951921188) (lf 3326269))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 53331750395921) (lf 7449927727)) (node (node (lf 954846693886673028) (lf 109961363914776) (lf 954846693886673028) (lf 954846693886673028)) (lf 97318390276241) (lf 123709622509781) (lf 1024123)) (node (node (lf 86322065875085) (lf 109963645616186) (lf 86322065875085) (lf 86322065875085)) (lf 11658900736126495326236) (lf 6510338079) (lf 3211543)) (node (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 2751766563) (lf 131956428636256) (lf 2751766563) (lf 2751766563)) (lf 44535120437257) (lf 7584161895)) (node (node (lf 253969) (lf 3506545) (lf 253969) (lf 253969)) (lf 837765199746654370) (lf 101553310987325458780586000) (lf 131407411994799)) (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607913) (lf 136904298930391) (lf 8255266875)) (node (node (lf 121506572181645) (lf 131953878499386) (lf 121506572181645) (lf 121506572181645)) (lf 4362592311) (lf 123710025195679) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 5435957257) (lf 3359103) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907596) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 7895918115861830975622) (lf 16644276252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 9150593986187843240088) (lf 14093861976347205419070)) (node (node (lf 86441664369572614550798358) (lf 1695811) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 864796144030826654) (lf 12986944728738600517712) (lf 3424553))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 7315529805) (lf 8389501035)) (node (node (lf 1812127763) (lf 12885426183) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14564368533) (lf 1007735)) (node (node (lf 10805780629) (lf 16644374568) (lf 10805780629) (lf 10805780629)) (lf 12953395353) (lf 53332555767885) (lf 3227907)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 680003) (lf 7181492323) (lf 3506485))) (node (node (node (lf 110512261111941) (lf 3506535) (lf 110512261111941) (lf 110512261111941)) (lf 15637749925) (lf 663631) (lf 1135037413930401964)) (node (node (lf 46731190509573) (lf 2031751) (lf 46731190509573) (lf 46731190509573)) (lf 62125695639569) (lf 1777753) (lf 974935)) (node (node (lf 120409073885339) (lf 109963377180726) (lf 120409073885339) (lf 120409073885339)) (lf 532539) (lf 139103322218701) (lf 3326221)) (node (node (lf 106113677893785) (lf 16107823216) (lf 106113677893785) (lf 106113677893785)) (lf 918844288368394372) (lf 61029808365639) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 3020234789) (lf 16644882534) (lf 3020234789) (lf 3020234789)) (lf 99135754491495030974873608) (lf 62129454243881)) (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 114912724066449) (lf 1076488969238724782)) (node (node (lf 30238650327059) (lf 138548666662936) (lf 30238650327059) (lf 30238650327059)) (lf 450611) (lf 136903762043033) (lf 1711436586065690716)) (node (node (lf 990879889489084556) (lf 13087801408) (lf 990879889489084556) (lf 990879889489084556)) (lf 4228341807) (lf 1008928926440472734) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 1679555) (lf 1117024664621465768)) (node (node (lf 9731940489) (lf 3473791) (lf 9731940489) (lf 9731940489)) (lf 3288719399) (lf 102157552558725185994768402) (lf 141303419363565)) (node (node (lf 13745439023113) (lf 102265856147496) (lf 13745439023113) (lf 13745439023113)) (lf 11437512780695877238806) (lf 6376104027) (lf 141304224686305)) (node (node (lf 10671579287) (lf 15033172035) (lf 10671579287) (lf 10671579287)) (lf 4362592289) (lf 12986944727638820388896) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 7315628109) (lf 68727060930637)) (node (node (lf 10403111059) (lf 1105999) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 103367511432038939215151126) (lf 1007715)) (node (node (lf 14563942553) (lf 109962706092076) (lf 14563942553) (lf 14563942553)) (lf 105565331456152) (lf 53332555702301) (lf 3293443)) (node (node (lf 35736342700049) (lf 131954818023496) (lf 35736342700049) (lf 35736342700049)) (lf 1613893) (lf 7315677221) (lf 3424567))) (node (node (node (lf 6198790635083801870468) (lf 3506539) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 1712335) (lf 62129856929839)) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (lf 91882494649641645491191824) (lf 53332287348809) (lf 7986667575)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 532525) (lf 139103053652125) (lf 3260687)) (node (node (lf 123708011454621) (lf 16913129596) (lf 123708011454621) (lf 123708011454621)) (lf 56630687899719) (lf 108203214755541699262988326) (lf 3178821)))) (node (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 368677) (lf 16913465468) (lf 368677) (lf 368677)) (lf 119311039013063) (lf 7047028777)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 130304007577771) (lf 123709085524113) (lf 62129856913489)) (node (node (lf 84023517546408279781031942) (lf 13087506460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 136903762026697) (lf 8255299647)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (lf 96111964126363120197550110) (lf 53332690051153) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 1925327) (lf 7315742819)) (node (node (lf 11879456905) (lf 10201653272) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 46734814781461) (lf 132507057856721)) (node (node (lf 10330320810210796666888) (lf 109962437656616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282290327) (lf 14967070875) (lf 141303956250817)) (node (node (lf 14966579351) (lf 16107044931) (lf 14966579351) (lf 14966579351)) (lf 12953575585) (lf 8302034753247350751392) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 3424613) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929636) (lf 14027432077) (lf 139104396091627)) (node (node (lf 46730922074131) (lf 14362402902) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 122610110881991) (lf 811059)) (node (node (lf 50031738740763) (lf 126455380754476) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 105180088500219139439820828) (lf 3482023)) (node (node (lf 87045020344130017658339344) (lf 14228774996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4899512325) (lf 7046996005) (lf 3391803))) (node (node (node (lf 9887797121270329483268) (lf 3211631) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102816082665643) (lf 1712209) (lf 7449960551)) (node (node (lf 117108525670533) (lf 105563317338136) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849705) (lf 53332287332377) (lf 17249018089)) (node (node (lf 88521223397525) (lf 16644489270) (lf 88521223397525) (lf 88521223397525)) (lf 368669) (lf 6510338139) (lf 3490067)) (node (node (lf 1335331) (lf 131955623329876) (lf 1335331) (lf 1335331)) (lf 127008023060679) (lf 131407143297191) (lf 3260743)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (lf 94569275629730) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577741) (lf 8265082710607389065360) (lf 62129454063665)) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (lf 417829) (lf 123709622395033) (lf 1720442135784570942)) (node (node (lf 6375596059) (lf 131954281152576) (lf 6375596059) (lf 6375596059)) (lf 106115691372719) (lf 53332689952801) (lf 3309863))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 14027202705) (lf 11543085063) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 12544200349672429731860) (lf 8892402629997261095088)) (node (node (lf 10330573015638421438472) (lf 117659019165736) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16711688375) (lf 68725987057755) (lf 1157561459784024256)) (node (node (lf 53328528793629) (lf 16912449603) (lf 53328528793629) (lf 53328528793629)) (lf 17248559265) (lf 9445746396616225063072) (lf 3375413))) (node (node (node (lf 84122371432581) (lf 3359079) (lf 84122371432581) (lf 84122371432581)) (lf 11342766245) (lf 15906611405) (lf 139104396091565)) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672361) (lf 122060287959190) (lf 2040021)) (node (node (lf 102815008792731) (lf 102266795671606) (lf 102815008792731) (lf 102815008792731)) (lf 12752216234) (lf 121510733455517) (lf 3211529)) (node (node (lf 106113677910173) (lf 15034081376) (lf 106113677910173) (lf 106113677910173)) (lf 117111747322053) (lf 1603338648525766692) (lf 3277119))) (node (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 62128917192777) (lf 110620845065368920025317422)) (node (node (lf 954848893111279748) (lf 10201194520) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030833321) (lf 119311441764553) (lf 8389615707)) (node (node (lf 121506572230805) (lf 116560715481146) (lf 121506572230805) (lf 121506572230805)) (lf 1564735) (lf 6376087639) (lf 3227927)) (node (node (lf 11476983971) (lf 131955757547606) (lf 11476983971) (lf 11476983971)) (lf 1646665) (lf 127558852591782) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2294978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbf404f488b9152222a17ac30505ea027a5d3c0db0e912e9613d835e90ef09f41004809885619fc404889710ed2e8e1ad82a2974315d426d4b9f88be11841534b9d823a13725cdc27f06bd2e6610988ee972f0c2c24d86c08b0316042bf8a6c972b2e1425e47998f32023a200c5a7080213320ebc08f03ae1e663b488950f312e4e239846f0b79138e1fb84e297230404025815295e72bcc047476f90f21dba5c7c70f0406190c1554a41860607ac5204b8d861e2bea5bec53506c1290624c8a4096e72dcc5be43eb87960faa5c5c3f709b52e2619187a904ad2e1e0da80d0970b1b5425b85de9707129425f4b818cd21b0a5bfc3ed16e92df636186c508be18ec21f4b7b86fe19a438f4b798a66136a5bbc45908a6107252cc66914b10e861d0839f013d2dd61e7841c96e70f2c1e6841c96e311d423786c296df1b242ee4b6d8d9612fa5b5c3ed16d312942684b678c7e0a225b2c21b04f60a8a11dc21b047609ec1004b6382c606325b0c23d0d0a17ea5afc6fd0e412d6e03e8b5a96bb2b3456a8b5b83ca064a3a0c8950e8200125acc2af06552d5e15786a296ab0fb4268476191221d825a9c6df134120b608681c9099e16a43aac75510592d4628384de969f217c3d14811902210aa526c2130c2a09723e0c4f701ca152409f8a4d0f812d362e0860b15ee2c842ee4b4b861e0cba5a4c48108252d1e2a484be968b1b4425f4b43821204143a44b4184262c7e1878322903f0f5458f47c18f82207c54cc3230db212fa3d4ca990f512cfe28584de967b0434377832c96770e741aec15f06b92ce61f785ee966f0c04179809e966b0bac511ca23011d2c2642c85da954b07242d74859954a21623c7c4fb16111e2644987888eb71d6c3c7476b8ed6023a599ca250ff92cc61f78b2f8b8217aa0b8c1b302e11d5e3ab87a8965b023c40988950ed11e9e44987a6965711fc2d74b29844a0fb42ff480b901610aa593c13f0f5222143c54b25949a207a591c5e3164321543d24b1f8b82176a58ec11d09c12c6e2cc813896330f5430985e2962f13dc0e98138962b03a4589c54b16192c462ef86d509812c3627a8b0c961f0f545484b0d87aa1312584c1c916112c2e27c8b0980b204fa583c0e509812c1618386c4960718ac362480d907a1d36215874d10192c0604082aa85231934148478d909e1e32518ca310f112bfe13f82a895fb186423f841295f71bb4117832a95f300f401f832e95ef182c117825695eb08bc3088258905322a4414422387320d8210fc21f0016088a579c76f10f21f7a3bdc1ad0176027a076c00501da1d0444a877a947f16d42df81ad147d2bc632b86ba95df1a042fc4aed8b0a136a575ca3311310bde17b809e900f0c2c17c809e8e871d0c403842a95d304745534ae78ce215e43914ae58b821772571c3fd0c4a0fe2570c63b0d160b3c164835e95bf1ba41c386710c1e286a56ec0a501460eca56dc1b30a6e163256cc4a5099d1c9620880a708151c8e39286c70e452b5e36686d30e412b5603e8acc95a7079c0f4899a95a3227c410c89310412b3e374838d06592b363ca809f1597057c1d283608f2b09dc3ca4ac9894e150c2614ac78ce21a82562c3f709c92b0e0b180d095832024215479587460d7a3acc7590f292afe4af836912952af613d836495770e9c1b0428185020d7a54fc39b153d2ae62bc872095570d841b281ab15552ade178809e956b122c2df4ab38a9216ba558ca4b09812abe1b9890e955b0dbc1b9895c95570b1c04f4aa98ce217b23fbc8790fed2a9e1fb84e0954b22144504aa38dba268a550c3cb079a108a54fc39d013d2a7642c888510452a6e16081ab013d2a663ab87c4952f11bc23884248f6b22143da4a958d56178c549c87f10ab227442a4451884a108c22883ea8eab1d544254a91894a1302547c3f70bfd1e4644b8790951b16bc535ca6b103d2a2e1a4890c92b3256417d82ff133d25664a6830712b12a261a58946950f28943f247af912e1eba4d5c9ab00312a1624a84249507148c28f8a0895030d341a389a094ff234c4eb809e94fb148c28c89f890af224c42b4a7b8a4614345004a79860e1b0a53bc8a7108d29d61978a7394661e8a538c38d0e4129be09c87cb8f9622a43c24a6d811e10ac3b5889710112136427884c9137226c535c89d109129a651b887e94cf1a8c38e8a65914e21f2431c89310c51f563ad87d494c7152c0e685a8914f22a44534a6190c6224c4564a5f835e033c0924a5d8ce21a8a52dc5790b5129662ba871c94af22b43e7c8930f9d295611f85fe94a722b4528c8931059293e0d885388f931d6c3e44a4d913a1e1a525c8250f8d222e44586da9493023c02e8769112a1d72523c15f06c1291629d870e948701f415547738ff21d4e04787530ee5290603e80c0947f07cc04f4a3d8a1e272251dc7c3113d20963ac88249473012c0604a37913a226a51ac85310bf22a442f4a3391521f2a518c8930fcd1d26002808f0e8a225c3b54747800a1d243a34a2f8bba28b63e28a2b910a21623f5c75b0fd528a644e881e944f001421587471122202a3e1c7550f85289644e87c094471da444a87b694430d6c15341e183da078404f4a1f83de0f0250ec3d5097910ee21d8018943708bc2f686d7065515ee11a86730bd90e16089857b070a286626786d90659153e23d854f0b5d) (q (ReplayFast.packedGroup 6 0x1d3c3fa83f297931bb4117860b17911f5e08684a509ee1efc3e388290f1a20943eb4bd1845e2f262e085ee9637142c31083f70846012c2ff822504b10ca631083f70a1617fc270822502020ca23ebc88d163612fa0acc0e5062e27b44df86e90e0a0e343eb8a0b09ee056450a8bc915f60cac50882250c362f44459871f17f719a42fd4bf98c2e0f545884bd1862e1d6c3e48beb064608445e84bc98f9a28945f747d7871a1c1437483170fae16e42ba872111662cce3e48bee8faf139c283851d1406274c0868bc88a9f285c4d187390e6e282c50a815993da26fc474854f06d205622a7c0e509ee0e3418b8b3d15f62b3c5018a1102022f0c4e980590c3211fc599415981ca0c5c1c6870517b613dc37487cd0fa628cc3e78a250fae28a43c6854f115a0c8c5f587210e3e081c108857d0aee19b45f481590b322f925fbc6210bf52fd636e8bf3864a0d4a5f8c1b1037214e25e6c65f0e251ece0068bcc86b326ac19142758c861c4a0acc08f0ede1ecc3c9827502b20d625f7c21306452fb62bb857d14d92fae02981d1027d2db602c861904b9153e2a581c917b613dc3748785103a211c5b6854f0b5216bc3e78577115a1c7c336857d090a29b25f4c13f0272014c5704be7809a09623b8c4a9020a1dc25b6c4f70b2607245b64be5895212fa599c21307aa0c8c599841497c7005c00a800d10d92f864ce8bdf87ee18842fc4bdd8f5a20125edc6e9045619d41958bd994ae1c7a5ebcbd706ce26225ebc6dd06ce262a5eac64d16310a7e03e8081093e1b0c14f86ba8f1720043c54bd388f629b25dac61717692f461c686e9062e2b3c5e5832a909f005c00a884e96db037c09f8139009a014c5e8854b0b5e131423383c317962db41954bd1935e27745e589c0979f016427d8afc912b005c44a4bcb84562f2a5e4c05917912f3600b801510e12f2e1138ae0979304ec3c28a33159d2f1e16f86aa978b1aac3d38880977711a43b983f496e71b744e94ae382022f0a560c20f04b92706374832a937b24e44998748937306bc0678128936b01f415149b1860226b624b80c0935728943e649a582ce088a4c7c313062a1d1a4b2c16b044524d621c8360922f057c1d2836291f70bcc180835c91b7170c44548d38c9225121aeca9f06ba027a45cc53506c922a61098910913b0c3c1964897861e0caa21cc16d0871225600a888491271d1c328880a91230a9c1518659002e0034110488f932a09fc006899504f609fc00a886c911b1bbc5dd401991c60062441c8db110521e6475887890eb22dc43a487191ce21c2437c8c310dd21b6464886c910b234c4d5486b91ae21aa432c8df10c9213e45c884e908722f442147e191961f8221fc47115c50f3602483cc87fb11c41fe43f988e20fe21fdc47107f50fd623483f487e711a41f943f188d20fc21fac3c507e90fce1e283f287e30f141f84017802e10fa006c00d087d005600a843e803326e400c48839362006243cc9c1003121d647d801890e326f400c486f92ca0062436c98f003121ae4d6801890cb26d400c484f922e0062421c93500311f864d28018887310e400c43cd879a0062217c42f00310f2e1e580188ea31f843a847dd8fc21f723dec7e10f791e863f087a08f071f843c147678fc21d9a3b1c7e10ec510ae421842a811f210c04740059086001240bc843102d1d2e43c874a8f3b22443ce477f91221dfa3fac8910fe920ee44b8ac08e8b225c3a24837912e21c241ac89710751fc644b87f08fb3225c3ec4769912a1da23f6c89510e9069e3f681a681931fb406447ad8fda1eb23ffc8930ffd1e5e44e87968eeb22743ba47d7913a1f5a3b6c84f0ed920c642788309007213c401481b910a220a407c88510c9200644288008eef22a43bb4531915214c23b8c8a90ee11b6e44786da8f2f223436d463990da18e23bcc86f0c711dde43586388a6320d42984775906e14c2257c81b095d10ae407842a834f1e5c0d340c98ef203223b8c77501911db63bb80c8811f1dc404747698ed2023a3a7c76d011d00163a780048e971d2c00247518ea20012200c4ef08012d0e5b88b7295c300f45a143858dde0e12404c46d10112a8623a8ae088a32a842284a49807629225ddc4ed177515ee376857a9787142c5534aff8cb62bfa571c3cd15c52b3e18b8ace847300fc11c4237807e08da257c3c7095d122623384888cff11b433f458388d6160a1eec3c307b9017601d805c80b700ec02d43f580820fd21f9c04107e50fc602083f0890f119c2434117807a045a08ac03d02292d8630f8b608ef711cc3bd4071808601c2037c04300dd01ce0218072894311bc250449f88de127a251c46f09451276237849c824f01140934129808a04a2092c045024909260238248848f011c123424b808e092a2c6c4730b190f961e583e487cf0f2c1f343e987960fa2344c4750d111a2e23a868a8d1b11d4346459188e616422c7c4730b1d0ff61e683fc87f30f341fc468f88ea1a3a1fdc3cd07f52d9e1648b6695b711cc56d4a5f808a297a5e0c671177f17042f64bbd87ee17e25ddc4a5021a133a5dcc7810edf1dbc0474bb78e3e1a8c16c871d0d4606941738af395e60e5a11ec23d05a11d163a28004976b0f542084bb3845e09625d8c6a10d5619b41738a6c975f09f41524bad8292030254dc0bb15352eae36b83229753) (ReplayFast.packedGroup 6 0x153a67cc2e516d933de40d87e899eb0db44bd45018a02136a679c48d08c533c61ea8617161a2a742f14ce9858a33a2677c2190645339600e801f19c933b60b1836099d72cf465d888c99d307fc14442f786120bda666cccd0b59339e1878387065930c61098c310dae1b54672cab10645338e0dd85b899c3217c5544cdf86e2268a66ec3f10fea202a618c21318611dce2f685eb045a1dcc1f84cdb892a109a66cc80f0fa1158e2b184910b7d12b6369871e895712ac2568a26850b0a141004cd78216041c3a44cd5841e0b7c3268b4c99a70c6418d87448fe30f743f8875e99a31bb43088cd10dae1b5457d8cbb09993346376822f0bde21a443387d510622bec36c84cc999f1c74532ca650d4133363c4884a99970c0c1e04cc98dce15e438e4c298dce20a445384cd18521c72663c4f5098a311c1e88a6c998b194c60a4cc38bfe17e4660c2cd048d32fe2608b25027532f639a84950a3a16fa65dc8310fa504b627685490e1e226444f88a310522084426812c824304845534a9189da2a42658c4f70a9232c43874cb99002208a65bc4ed17052ace27b848503a22aca096c549094a1b9c2bc8b47099e04b42d44cb589ee2d1a659c317071a2bec52b8c089963227c41084c4995f0c045214cad895213024d8c07d136132ae2ba8b5e9953065c0d185a8994f070c09e4ca5855e325218ec31d09521e5a651c2b90566095a650c2b3101119be16c866e993f202c2e2874698a320ec6398c5114d9327630e8c9b848617ea64cc1170279325e1c6871e992b023c649c7bb05dd2036336871e8aaf20342ab45538aa63246327870e991f119c23585a6991b204c2434c8b88ce11b435042098b8a0822644c07518ba29b2335c66b0bd50816102822704ad2f2e1958bcb0659073e0e7874e990f013410a825c990b09740fc825a990708e412d4c818102118a337c66f0d45313e6248c4f0c9620ea63fc64b0c8a176440887510952035c2604b2d965a121a41cc8390ab131f64f78017001a005443c4c7b8aea1c8244ac9d7112931e616e825c98ef014c0e3813e98eb197c33189e7002e003400a801898e70e541c9876a841308242ee4c5b839616ba5ebc6ab17ae12143b5483d98b612fc630883c98e314f42d44c6f807a00ec09e4c6d88ce11b43544c6b888a110c2624c69891221342d64c6785b21aa435582b90bb2095a632c46708d616b2631c47b0a8e169a630c4bf0892130241ec74d107a156262fc4a7111531761e383c3098130f6382819b187a04e262dc4a70a5e12fa62cc579022d14c6253853d0aee14c261ec705034630f20cdc19903361c820edc79903b5315e236846b0e3931561e383c91115314e382857d18792f5e35586a308f62f5a1c7c705071e314633a871e989f31242f183d9107505660ac8c4d929230b636e8946872324ec1c848178c96202a1c8c00d002e0054421415982b20e444bc898b102e285a60bc0e5042630b240bc33f0f430d9c4d1439f820213821c8c1590dba26241cf8a1307221c4c32f836912b50e7e626869107220c4448689f901ca25dc47389eb0e0a1e84504881705a60b7c4ad87130782190c32d837f073e0e8419982130d160c8c3df87c5114e28ac2a78b19141e27442fd8603092e305a61dc6710dca1c7240bc31101ca1c4c32182130c2a0c8c3e287571456206c5268b6d0bc61774355805307b217042e28c3b090e205c3cf47a18e0a1a441c88311121a27e4072897709ee1e8416982df12b61c4c1e0865b06fe0e7c19982130d160c8c3df87c70f8a229c4128a2b0a9e2ae45fc8a0f140227441fb86028f4327e448684f707220c4407289e913761c4c32182130c2a0c8c3e387c5104a28ac5888c47189217741ec88110b8217143d08c3a87230e445098731189b0d9c4d0439193f224341c889769887033407e439181ca0d9c4d08733141213dc18889e911ca26ec109861506461efc3e387c5114e1e34412884d14562fac58883d9188e310c16c8c4910222fb43a981c30722312e2d6869b0e45312632285c30bb9310e19187c70f1a2fac3e2881b0f7e229c30a8b89187e08944088c451886040409c4c47894e14f425f4c4587720ce2621c1c30ea60adc33a8c418d52167c3914c3f8cda19143514c3d87221c8261dc3230f8a206c3518b89057208e2533c60f0ce2299a60bc41b07ee16dc5008575182d30e612b82250bf5027604e8093061930de53286a2986b0b3c3454c33809604fa44ac00d112930c62ef885d10b61f2441283230db22c1a617c82514562fe25f1c99517c530b627c8bf8985713e41ea882514562c42427c00d109d113624886c480eb00f401d813a80432c1c010844d00e9303e60784e0984b1b946124c2987da19a42fc4c278fc6229c3914c258fea263c1f883230bd6308e40787c498430e241c5874e964f2c9c5264c1f8b82182c2ee4c1d89121d0c4094c1b8bbe306642a87fc982f1b9c3904c15841e1772609c96b002e003400a886e982320a43c24c0f8246163426d4887909a221a606c4f701be152c25f4c0b8e0a2ae2604c7050a9d301e2ff833709c13016166868a9807036c0758a2698031c7452984cc952b0b7c326847f15292ffe29e85471021297642a887f14b92fd6240847917d92f5e336883a95731b9c55c454f8dca19c438f415997ae2fd44fd890f1316285c2a7815897fb))) (q (q (ReplayFast.packedGroup 6 0x2401a802705260a641b080c108c605ec0b749358af233aa0b6c16d0026002421e89351b6a0d926f6c0f710e137ae4fc8de98dc2285a532ca650e45379e1b68a169bcb08fc3128a8e99bb15e42bb8cdc9a43184c23f84fb0dfa1924387889b113e2284451857d0ffe206c42686a10b5e19b433a81d11a413026324870e90c7218c4568c089bc71b745084d75841635d26f0c8551b650fe602483f89bbf1b744a44ddd842e19346d54a8d8392152c54680df1625120624081d50b5d376e0b18190967318242e08b389bb31b4453b4dd787a60f5c5134c1987aa0fbc30485c1183137561b6890e9ba71bf438e4dd18d8a36843614dcf946a17aa65cc3d508fe32e45864aeb95d61c3a6e6c6dd1415372e36e89fa9b930de44a64dc786da0da44ae4d97879e11dc0258420819f033c6cb4dc5955e23da534c6490a921a8c534870e94b30fdc5de8a5909b5370e37283890cfa1c7a6e0c3eb08b61b12687c1cd0a96343a4c3c6fd0c92261a416c4a5105936fe22d83ea9b7b19a42fe4d098e6a1ce44cf4ad989ee15e469e8d0915b136ee42f8b2e9b730de44a54db790da1cdc00c4db5858e0a226d9c6491b5536c61bc890e9b5f1ba4639876b1b5b15f43904dab8b82181c2ee4d0f9a1e16a26d4c6fd0af236a4664869b0d2a226a6d4c8ab116228dc426870f0d3a169a6d3c6e51781369636f89029b47266c39b8a069b4318ec347482d8a9620b2685c5790ce2367c4338863106222b468584ce9b3f170430385ec9b3b36746cf89f309e227c26cfc4f709da27f26cec903120e13a44824d9b885a11bc2388d93083936661e383c3098536160e98d849b2f06bc093441b8bf6106c301404f81c2013c09f4d958d02180a6c9c02907d5362e66f8d8a9b2325046a6c4f90c2e35326c7c5910b6d3636004801304412ea61608ba899bf0dec66f4d8b922a0dcc494491b847e188c2fd484f9236213a6c4ca6b0b4d29e63988a789b0f27ac32e86570f65180631283f70c01361602c84fb027d31ee3688c7b0a71360e16382cb0401360606685389aff252c106892c975f19645d74b2996520cba6becb450e1d35ee109831501aa0c8a6bcc4c11aef1b542ed4d758bb231fc25384c08a8315042bb85a89ae711fc2d34c9f8b86327a3f7cbab0bbd0f763a087ef07b935c615982af0bd9357e10587469abb084c2f1498b83d6262a6a5c6811779352634085fa931323144c44d4785fe2c024c5c1df013d25f605280a70d5524be05380a30b592316462892f0dba25f44c54c1787b232c24c3c6071ab125f61a48d48918b261c30288c5130a18846ae897c8e9308ac11387489653093c09d49879a96257c6a38c17021a1bbc4c388c5130a1b7c4bf84ed01ca2d043df8a3310520cbc5948b68982f23144c28d471a96257c126812b13021b7c4bf80e516821f1c3e288251456305c4be86210a160fdc5538cc309b6004c69bc1b70249261e6a5830f12bd23166a38d4b12be1b744c586ed045e357c46284e70a3a145c285898312fe2604086830f1a7a340c19748c58c1634dc46289871a96257c6a386dd131603945a08a2d1aa135be1e7804b084523166a5895f061e357c11786ed0bca351c126812b0dba262c46286271ade26041fe810d1ac60cbc4c187cd09e228a469e8d369adf352c4af830f045e1bb46a386df12fe17040728b410f7e28cc42f832f0bde35b60808d6b87da13826afcd5f12f933f63768cfc9ad31bb408684f307de35a426886d90daa0cbc66c85ee9ad31bb4419882f0faa203c19786d70bdd359e3f588329acb13dc2a485a89ac7147439a8495083a1094014806f016a02dc65e85bd1ac314cc5a14a778e4229dc2d44d5f8c2235766a386df12fe13e46a64c37986e1c7a198c25b14e60cc26adc13b01ae038c3a24cd399a60cba6acc54f0ce230da6abc81b0d452f6637485ff0bf208943348bd9112d30662ed8c190815351e47a834b1a8d3556376822f15ea100c2f74d479a8e25ea6a9c80f10453546324821315c9353e367870e9a9b0f546184d4b8dba262c19f8d4986e625ea6a3c6dd06e6262a6a2c6150426095a6a1c66d1a8309cc3bb4d3f8cea19b45364d3d894a03945a34d3b88fe18345634cb999721052687cd0f1091100642684010979226e387889b0b4d2cbe30386e50ce22cba5e0c60717812cc63738671166134e612183389a6f1b7c4bf4d3588fe16b2537ca6f113934be697884a9a67153c36785ea9a631a6c5e987010e3d2f5e3f3884b110222b41d98723157207140ea86750cda1c0c5368bd717a6113c2d34d158fa61f3c41888ad1a2934be3d38789027e0c8412e4d2d87fa142c1fd4d2b8a8e0f446318a6b94d612f2691c7011a4534a625284cc9a4f102c2f5885f0ff534961c482db0765205e32288169a471c0c5364d218af22fb45dd83d30815347e08084dc9a3b1c0c38e4bd3890a2f4a68dc10d09e22cf436c84ce9a331b542f04d178d8a1aec161868e983f084c60f4d15899e1b4455c4c038a7a151c6014d1388fe18643544d118c9a1a8a687ca29097d34360e983b29a171b4466440ff94962c3207dc0fb001203fa3e5c32f0f9604ea684ca291055341e07287d71681341641887c69a0720943e94c3181ca30c2680c4c30daa177a67fc4cf182204e267ec60f045e19c41978cd90bd933ee0e4813899a30fbc6684a5794ae) (ReplayFast.packedGroup 6 0x13e05e861b142218a44a4862713a618140278101023625e408e890f1a9a06be36f89fa8237084c2e0830f0dda08bc19787cd0fa221543ab880f1aaa177a05ec04f0dbe27ec05e8343068a0cfc19b8949121e35344e98a8f1a9a2fec4e940bd817a1b7c4fd804f12f2046c1a58349121e25240728d4d1682274c3e28a2b035e06dc20c84da835f252447589ef024a201c00986c50c86307c508814387ee330a08dc0bd009e06bc1a7811b028605044d188eb13de337c1b3836f125226244ae82f50d8a0a7c0b3818905360d920d7c9a3069a297c1b3898906c206d41c140bd817a25740d78349157506be05e895d035e0cfc55d41af929202f44ae86df009e25e40d7844d06962aee1b789a2889b25e44a489fb121e04940728d4d0012274c24c806f08a210661f683f70f1e28420d7c6df13f6013c0d781b5036e046c26d890f01ca353455d89d2817b013c47589ef017a0bfc18182f50246046c1a740bd8dbe27ec02780bd09b611340d781b50246046c4bc890f01ca2aec4e98d4d08312aee1f683f714221e3c20cc949069210644d1478f8c162aea226c3ed0f1e040447589ef0706027c4a48c2307ee2844226860b121e039455d8979067e268c1b387951311308e4e983fb07aa185c6a68685121e1af41a583450c86268c4bc8d5d0dd20e1c44e88678faa21723c7c4770202024c24c849b0706274c505894907aa185c6a684f5121e102c1a583450ff6268c4bc8a3303171ba467340bd8dbe013c26c81b713f623ac4f783831292219c04f80b30932126c05e89d314162b6c2c68d4d0f1e14cc48789290282062a433c1b7070615d404a8867121e0d2c4d18367131209dc1b2835f0a6e0b3c14f86bc90cf252423b89fb020204ac6a680e513a61254505886713460cfc092800900de1142433c4f703a6333458b4383869a0d241a18a5f13460d9c4c483611bea0d92027c04f09be2a9c50883830c1625241a483431346219c24a8adb06ce26241b08365037237d2433c04f0c4e2a9c50883830c1625241a489a309be30bc1a489a305fe1b143618659053e14dc34782cf08330d9c1b089888707013c31386df13f613841f68aa71422113448785c109be15d46118203042e084c4ae894905fe0d241a189a312f21bb420c8867109a0d9c66f89891252337436286c3053e14dc1c182cf06c1337623b8495141613dc0e985ac88330fb42f785eb044a19a413684190d85308e02786270dbe27ec27083ed154e2844226890f01ca170461183490686268c4bc86ed061e0c8c3df87c510be28ac2f585dd0cd2190c35e82ff185f0dbc4ae4c23809e189c36f89fb09c20fb45538a11089a243c0728949157625e419f8bfb934623ac4f7836719be0dbc4c4892912ba2b343ca830509321b0c36286590d1d2aee2e086ed045e2d0461185ee889b17041a5834d068a268c4a489790426182c376830f045e17bc43487d50f5a1132027c04f09c1113657d83ad15ed013e4e988eb13de0fec30d86df09be27ec02785890b0a2aec4a48d4d121e0d2c4d1836706de26244ae840905ea0a7c2268c7c9577186c47589ef06922d8417b89a3013e0dbc24d895d053e1b122c5c22517f50a7e330865918f9013e4e9861b0dbe27ec505878f125223ac4f7804f01a60394487834b068a268c1b3836f131225742048abb053e162c3308c7d0a66059c0c84abb8d0a2b6c1c1877b86c206e42c6458b8c3617ec35e829f057e1dec17a81b30311013e36f89fb0f1e24a427a85750c3630bc4a4834d06920d0c5b0890f134625e41b3836f061e26244ae82ff009e0c8c1018d47070631f4204c27f0cb21a04320438382ce162c55d404f861e074c27a83d513da26fc3df87c70f8a28cc3c68825109a28ac58b804f027e130402580550d961024101820b04da2b8411283830655102627a83d5162210242d64c2f84263534487834512f22d043e38c2f0f891e3e0748b13104e1d6c66f834b0692243c3c7894898bb059c29c446788ce34c2628c6e918a120f662e883c952b083c54a4cb989ea32e2416c6ef1059315e1e28cdc8ee3035c3b8416d801e05b25ebc57917ad2ede62b8bb698a3315c6284bb199162ec2663cd99198d20f6235883c9a171bac6854d558c223552633c61518cd2a5630c8a949baf0f0c6eb4c7b8d9631ea65cc61319712fd62358bf4905b13dc4164d3f88da34fa5e9c46717a528663778a188e9300fc3a44d1b8dde346a50dc6ed143534ae27a8d2a99af00f466b4ce581d63392533c6e514cd1606235858098031b9c6004bed88d62fb266ec46b19b92a3627c8a8c9aa3183c6a843dd87860f72255c3c7095537ee1268158937b22ec4de4ae98a1a2ba2598c6071661351e3308d469a7b13dc69e4d638c4e358a4d8c1f313611dc618d8770903f182440f4d9b9b362a5a67ac37319e914c63818530977701045dd4da39a12368a6a5c61d1a9531d632d8c74979b1cc45e647b393d61eca696c0491a5910fe024843e87fb01241fe43fb80920fea4d6c07d135919ae25384a90ea21fe440883f10cd537e630782e504ad0d6618780e506b20cba6fbcb3d0db71f5436d4b7582561144025806f197e02e45ba4df5858e0e9a6f9c27706bd354e6a984c09be309fc1b24def946204e26b4c22f1ad136d61eb82190bbd35a63088d6885331f9c1d942938bc618142fd407b80f6)) (q (ReplayFast.packedGroup 6 0x86c28f8a1700220a9c47d81fb0e8218842fd82c3061a02dc05f8ae89b1f1304686ca4b16812ba6420800b0eba10cc1f586f5084d1d063a08ba48ebb0b0c34547418a3e385c13d82a904362524008884113f6274c6a6890f054e23ec50b82c1061a024c1a28e068a3f09ec0088e17054e23ec2cd851f0c5f1b744d045a591ee35344c8459b8dba284a28fc27b0022385c15388fb0552086c1af82c1061a02fc05b836503622a6c1bf88410016308c0fd82030026166c0c987130dba034c07e89f9128e18541d3873f0b4a18bc3468a0f0c82170400b8463079e0fa42ef851f084a214c1f68dba8b4b169431889d1193617fc1ea866907f2047428484df0aea1c8c45988ab0f9221543f745a58a3e2ba46c7459b84f6004470b82a711f60aa410d835f05820c3405083650362055416982031082308c0fb853b0ad615bc00b86410cd218cc1bf86dd13f226ec4728947141218541d3868d0b361e8c3df87e3103a21f412e83b31a1a344c35485a5153203ac06d805b0b3b1d043ae459b8c2a229c29887230af2280462087c31042215c2ce87e91036344c35489d10b362ba454c8e3781ca24322cec8e513d20ecc686859d121a2a6457480db170a27446eb84bc98831f9c4408c41076538d657b8a73171938c612b8225040128e615382a30c86080c355825d08ee28e2646c74319192af606d875090831b7c3708a1704f6385c71882a70c8600446118abd047622445d28e250dbe0dfc4dd89e911ca284c30a837313420e6454f8977014207ac37e86e9061e2f6c71987cd1156225c44e87210e3e068c336876f0ea6210471a870f114a227c3e488571682357401180c50e9138d60d189e9137614ec2978193102203d42a6890d021a160a719ca25146e2d0438780d30a76064a718c27b0dbe004447d8e2d1c5f1b8436f8a169c5b0dcc4d04e2b86e6258270bce171749389636f8946956f00445b282fd156d2ea615382a30c86080c2ee4abd957a2e92516ca2d16812af670b8011157a06c47128ba916c9389636f8e250426251a714c2131289389670a86df1c49389e5098649142d3896370837f142e284c5078de18dfa153c6f088aa9c3f268c50a82e51c3d388e5a08972930f25144c389429c43229c37e854e9c3f25244bc8b4d142138760d88a9b0582027c05b8153066a26e270ac27b06be0d940d88e170022308c17a8e151121386e37e8ab8955f2abc1d94e19861e2cf2557c1d3155d385e13d80111846020403e8017153e0d940d88acd074e360c16782a10c81385613d8011043626d41b28d830362027a709c6630cb6005a448c2a70cc22242708c9311c1f0dcc4a44e078582381a705ce0b1c1b182c30a8a0c9c17251430389429c130c3c4338afa9c0f23ec1d34e058c2a185c4e74e038c92178a6bfc99f11ee26444d189310c2e19245918b6c848307ec0ff8241136a0d726bec50f0a460fe25a4c057169135d61c689c09847059c55e4c1381ca33bc6ba8322967f039425f40d781ae2f9255fc2e705b22fb2349c7030aee1c7434985a6952b1d141dfc79b04710a061cd836283fb0f5454a407392ee25ac59f81eb118601cc54f895f0dba07f2039c073157e35f4039cb3f118625ac03981eb1555032e36184550d7901ce59f88c312d6262c0ef88071846252c0658073077e1c4c1bc897880e72cfc0bc816302ce05dc461896b1316077c4038c2303de25c40f381eb0376032c6668c130cba116c4bc8977069235fc10f8073006e0a04437407391e6012c03987c112da145c2644c2384ee0d8c0b381791c0a0a9a59fcb3f1846380c59f83030196230c4b58a9f00fa063c51081671c0b198432c8c129847308c6654e03967e35f60658bcd1afa25e2700c167031d37fe2a484c49bfb195c3894db980fe0aaa560c72105761c72141c1d100a604f20c1c39b05060d7a065c28b1b722b0414581831846032c1818ccb1afa230c4b58a9f00fa0624510853508be304a560c18318462b041454df592da36666a689669a630d2c6b14ac1918625ac1b6837912be252c1818ccb0cb209fc5608a9e8307308c14581ef0e12060c219843d0ae22c2e36f897683070a2c461896b1316077c40381ef12e2079c479817b037614ec0c1896d09ee03944bb8d310c8635543c388490b5e11dc58586c3059e0b241b18d7d86da257a585c0e50c4e18a44b38b0b125935565148a371af934c64bb81ef118625ac4c581df100e05ec0c281eb1a62355436086bd0c4e127a6aac2cf05920a9c1b18abe9a63230c4b581df100e25dc22986f30d89308e39b89768197032c59fc94b06f20a2a45cca2915310a2e6118978830715b42af8c128197032c4af81830cbe07f61b689788307060c1818187054e0aac0fe828b12ed032e0c18303030e032c15382ab12ee09ec145c3490441032e06986430cbe117c32c897918261bf445c85330abe157413d896d12e221bc07780cb11e632c409683d512de25dc59f896683070c0c0c18187118625ac00580f301ee00c401288f312da0aac151865912ee1cdc66582c706920a2c4968a9f1a9a29044b34ce784ee0a8a66ec16706c1333631e835e985f07ac03c819298471b744bb4bfb9602124c03d4ac180fa0a9a55dc551039a15e42778a768f3308441038746889b0fcc02d87630ff110660cb822b03b31e640ec438395ae2bea05ec6171581) (ReplayFast.packedGroup 6 0x84c03883731c2a0a4c087827b1c2e267c05d82d3054609044d040bb8016308c13d8e17021e0a4c70a899f0c2a01c4324809d12c20c3c420899704761c244d0824105460aa41008dbf044a0afc6a28b89061a1e9406980bb016e02fc42a81931632117c2b88991053b14743108426848307ec1204293821e08ec2078070813b127413d82930486080414e810f047601c404e840e893b210403887090dc50a4e13d810f047601c44208c231c2e0a9c4488293093a18c45508c9a893b08ec13d8243054e1d74207c37312610a4e611827b048608ec70b8891054e01c438488410a3e1b8a120c10f0b4907de03489ac821f043c1cc8ba4821f09ec70b801100162104038823b11f60a8c37e8b6f04060a9c3218013093a043c496894706962c7c07e87c30326227c522410f8526127413d8e170022210403888fb0546103c37e859316de080c1538643048207dc4bb8b1f061e27e44dd88e513d21efc3e387c50f86185437488a70eae28ac44f85531892380c38784b307b614ec2a1818f189e20440aa883f0ea21db4088810f18a2160c1738b5f064e3512120c27b1c2e0044611823b11f62244153824115421bcc2fd4293893a103c0088c2304f623ec11d8e1705462244420820304820a9c4a2897516821efc3e28a331456284c39c8a1f153e02841bf830f0dd227dc4db89e50c860d2c4858bcb07b62a84149449d84f6385c0088c23108201c411d88fb11221bf45b78ba5153e02842c0849d13ee0394485834b1425160649e80e5151223ba24ec37f004625b407288f3069625da011c30f0c2a034c0c9853b0546080c15386430e1e38cc44f87cd10fe22ac42b8c8b1c062ea41e180230d92160419680c50e42068c3a4440f80e21bf45b780111082002c009827b1c2e23ec61180710e1230d40c980fd067a034c11d8891054e190c207897513ee251451d8a06881f2dbc00888410016004c13d8e1711f6308c0388709186a064c07e823b11220a9c2078455093a2b4c39e449d87822eb454f440f96de0044420800b002609ec70b88fb0546308c0388709186a064c07e833d01a608ec4488203054e190c1208017174a18cc31d837f153e103c060849d17ee251c4fc8a090a921c3c45287c9168225da207c0a101a6012c03485fb0c0618141f68c37081e24f44a089370a9232e2207c69b1c0e103a34dc9f312e2272c5168b18881f22ac3fe8d7f0d36384c57e840f09ea0f0c468896d07a61ba455f87209c27271c4b38a3b8a922d0451d870e9aff1e9412e4c37986e381c43f86a30d4211ec23f8d7f05b224da703ca370e1e1524703893c9aff22ac6bf4e0790aa38cc701896d07aa259a6bfc71f0e461ba4235857d0aee23044b18a6c986f25044b88e330dd222ac38f4c35973e15c25b7c01113160e6c5d24b3b81ca152427b870f114a227c3e4882115312b4e005801303260d2c07e45a5813a0a742d286210bf618ec5d2827b1846086c70b88911869169670b884100e2080c10d8c2304f6027414e88910eba190c2d28373132e25844c886fd1632217442b87c9113e2d0438780d30a76152456981928ebb0cfc28f83450b4b0dcc2d289968a3f188455085fa813b2104008827b1c2e01c415388fb1c2a027413d8203054e1344169821b0e12147c3ae8c9b0c420d141b9899713220f546bf451f8c2a19245cd864106fe19a435186fd10fe30dc42a8b6e89a30dcc4cf42c384f6385c15380110585027613d80111c2e0a9c47d821b1c2a0274161ce07174901c670a8841184609ec70b80130586384c4fd8a170a3e2d94151894903f601c459d833f12f21ba4321834b12f2243c09280e51a9a2d044e987bf0f8a20a45158c1f142218845e185ff14060fb427684d080e3308c1618e131c2e147c5b28949142a190c4d182e500e238e4508407184f601c41af8c230586384c70b851f054607ec1018b651082285c4fd8643154206ec1bf89491346285417285fb0c42274c58c885d02ff1fac1d9407184f60d941af81b10016308c1618e131c2e147c5b282a303f6080c50b884113f6190c7188b9f02fe005c31d8949134628541728e39142238ec2fd860312f20e9c70f8621012a03944e9807107f2243c58c850f10a6054c71eca330202062a71dc5fb0c42274c6a68345121d38e630a8a5d183d38c613d8e170a3e0a8c0fd8b650016308c1618e13142e21044fd80130326034c71880fc9c3f252470f8a149c630a8c1018949142a190c55083451c3f25e470f8b410bf61f143108a2b1632274a28fcc2304f6385c1618e130c860a7428f8949156e057c1b2474188be063a28fc2d30a3e2852268c4a5021a13422c0c6d70d920caa28fc61504f6084c6dd8e3104261e8c3d28a3310aa307c2ee8a110d9208041128243112e25e2161c27b1c2e0a9c28f8a150e82284416185811b770dfc5d245b790be229c5978c3b07da2e822c0c011184609ec70b82a91b76080c15382d30436252447d89a315d225e433885c10c2a285c2c087e310a621f42ef86a9079e16da6ddc641002d16de23b84630ad2282c1a28aae8b03385c13d82a904060a9c16980111846086c4a488fb13462ba44bc86e50ce2285c4df88e910be229c6cf854f0e4608b4380857506be2b343208a9b014202fc00b84410b022fb45018a0b0a0e15a42db4ae9870e38d2161c2c30d191d0670b827b0552)))) (q (q (ReplayFast.packedGroup 6 0x10b412686f90216271437b80971b35042e34485790dce0d1448084f108ea10b414f89a7119a119430c847f0df6265439689ef04261bf429f854d0c92333c33a866d1076042c4288889116616b40cd8bb082170164278829f119a11943ad87ad16da0b9c3b5810b194d1be637c842c8df7074c172861900b234bc69a46898d1210b223ac42d08ea1a264ef85a58e561ce434489ee88eb0d14480857909e2169414f84750c2a084c36e89ef0dfa36a4387889b14ce229423f89e30f5a27143108c388b4b0a7c32485808a3f11c4239850f173911be1ea8649097a10d6568870e885b26cc4ca8435085a26cc2d289ad0a02277c28e851308dd14064b5838d0dd22334232850100a6016463989c50fb2142c28b89db13ae04342bc80e5105a1f5c56c8b1f041a0df2280c96b0dd20c3c14f869108e211d4280810d0a3e278c25a86211c0a084c39482250c05147e086830f09ce147c11789d701ca1f2a280c47108e6276c280850b08df11bc4eb45a59366265419f896b061e11c423984db13b61bec4f184b50c4227146a685a48e530cbc53982588df7043414f85c119f910de0ff8246885b10b421b8667920211c4239850113ae136c285846f9a9a271221bc47108e6143c26d442d93662654216843586962402216c9db085a277c4d989950df615e41878ceb0b4910b64ed89b3132a10d421b846f08e610b433389010e5226b44b58b3d021a1f343e98a250f1a27044e2851d0b7a07bc42780dd168127064d989950cce24042798059027a04ec0dd80e51726144c4eb49ad93660cfc4ca4729861e1bee19f896a8dd733dc35444ab8ea2192c408429f88de11d44f3829f13d627044ca84ab12020d341a2893b12d626b410989e30dd61b041698ae88dd727ac4e089950dd6279a255c9c1132a27ac4f384ab0dd71ca41b989ee895727ac14f89e7119a119423784750d761b0430286290c36189c169893b13c627142e080590df6276c37583ef09e6084c12e87a30f4a1eac414885f144a215440185ef0bd635ec60f85df1b6a104c1148635088e12ac6eb857f09991bee4f586fb08e211cc26d49c193d60a7c4f3847108de11cc23a8737067e0d241a586bb12d626b449d89010c4e278c4e28d691381199e29086669383276c2808d4d13ad26ce1b98580935b27ac4f3861b0969261e014806e922f15e455c8ad70d9e0c8c25d85de8ec3016c3b0874e91bb263c3a7484182c633b419a80d0907f07543a9476d843a36e23aec21d00560aaa34dc3171ae90a7e14f89ea8ccf07c45c9451f8a36145c4808d69138912766b384cc853f10dc216829f0dba199a14fc51f13ce11c421a847518ea0a7c34d849d13c51a6e321869a8e83084c12c409788e2025c2378517083a2a5c1f1806e8d371bf421a843708de10b423a8c1f10ae227c1b9899506061cdc361837b109e1a6c4ef870f0a92169234dc46f08e607bc37d85bc8a3f279c21a893b0a3e31d414f89eb05fe18a45b887370d130dcc4ca45a58dbe275a2c0c6dd13dd15c618783871381147e28f8437085a199a2a9c4dd13b5147e36e89ea89a30c6c082832e896b11c423a85f8893b186c2fc42c18ade158400b41f78a3a141c1fc410f9632184c42b888108fe1a82011c0bb002209ec70b8023021e245c1608dbb03ed103e0d0813886bb29746d5430d8016004c0a080fc85830bd433082a683ef385c13d810f122e2adc011843300e20044344830d03ee080c1518213058107de1b981f6861b0e641ae41f7933a37844cf410f804610cc03888410022002c13d8e170026043c47d8b65054e0a8c5cf86430cc21154101868906ba0dfc54f81eb0182064c06980fd00d20c340fb8974861b0c347058b410f7e1f145198a2b171a178c4fa83d513990d7613d8e17002223ec15181fb00460a9c22a8b9f1082002c00982d106ba262c0608193029203f2186c93d128624b44a286fd0dca17046d5830f10a6217442b888b0f92227c38784b5163d043e0118071002209ec70b810f061a127454d840f04362adc154815f0e81103e038810f081d12765b2840e861b043c038870904f6385c1b1815f156e3842160c2d305ea261a087c10f05822e92087c10f004601c413d8e17054e198426842c1821e0934011827b1c2e0b4c16082a90c86198450689751c522d32160c2d306fe043c1018e150939043e109827b1c2e01c408782a70c860dcc12686911c1626744b08dab0b8208bc3768ce110a5043e03882d3061a26743248e3880470044611827b1c2e005c5d2836502be008c153864105ea0b04087868c893b283471a8974858729cc57b410f804609ec1b2815f013a0b0a011ce1704f600441b2815f156e2e941bf8071061a1274011893111f6043c151894304063782011c49d0c2a084c24e830d174a0dfc0388023017637844ce4023893a004461180170c86385c13d8ba506fe18cc038884111f6043c1cc8023153d07de6f08972804707ac05080231b562ea42f189e112e627d44d988dd0dae1b2436783db07b20f544e68e330f9a1e9443f88ab179628e43908909157e07dc502402390ba1f244298e2112e6388c37e8022893b0c340088c23002e19643218e1704f60d940af8ab7174a0dfc4cf894511f6043c1cc82a31c1628344ba82030b8238242ee430d86e601c2149c615042a0f6c7014241945221546bc40bb8526) (q (ReplayFast.packedGroup 6 0x177432489d284eb03943668bef035e13dc2c980e505121a4401086e70dd21b2c3e387c50f1a20945158cb5181a2cfc29d82750dba0a4450142759c0a16c439686c9042609d42ee42918dba142c4bc829112510a2601080010dce1ba437286cb0d9a26744b08999132e03941098d4d064626443e38003104a266c65a8aa2835f008400086e70dca0a244ce8999132e267c36e89a301ca093409586cb0d9a084c6a6832313221f1c0d78825196a266a144c0210dd21b94144833f12e50a2637486e700421b2c144833f004116c610986cb0d9a03946a6832313a6272c3e3882519690cd64e48d4d13e10cce525832285130934095896f12ea25b430d80e51bea142c1fb81af154e330c4b88101001613dc5ba41599a9a2732058c6f7139d008600086e70dd21b9436586cd1342283c500897713f203943bd8a17004202c4504828912b6083419187c70f8a20945158c0d124e35344e8815914261cc404b861d07ee2ef42ff8685008e262c186c3330781056636481588513084c00089a113f21dec50b80210162282427b80e50d961b3419187c70f8a20945158b3f0a762f34509828913f200840588a0909ee1b2c36680e506461f1c4128b3f18c22c1c3e2881b14561d5c426878d0dd225dc3738a010dca283c00089a113d21b246a6861513a21774624830d027204045628c450aea08942d6869d1a890c3627b8c4717d6070c2d18c6719110a461fb812b181e2a9c4d281011bf606ec09c42898d921c4c32180b58c2a1772058c77b142e039437489770dce28043728a0f00022684126812b0d921b343998213064635343e289d114560fdc28280b5154e136c50986150bba190c38985b1066a0f02010c9f901ca1ba44bb86e714021b94507800113421b340108a090162256c10683230ef6285c00089a10e661b9c50086e5141e1f14515824d02561b246a689d1016a284c0acc64d0c2a3052058c0971a9a27442828aa7008a048c59b402193f21dec07280011342093409586cb0d9a13dc01080b10fb22cfa058c53b077a0562010c9f909ee0b4c3bd8a1701ca1ba44bb8001134226ec4f486cb0d9a0e641af826f016218cc5cd8ccd12b6083419187c70f8a1e3441287b517d62cfc606853b17fe1c4c3b3873100420a4450940b18dd225dc00089a113f21dec50b80e50d961b3405889270fb23032058c09707320d7c15e8223134a33b40af87b30ade1e7467482890672004418683bd013e02c40c9479d812e008c3ce477b81ca1ba44bb800113421b2c366836d06f60de44c4892712b60e644d28b9b0f661dec3d48a09196a1f6659988268f53025c040802303de15a40c9818f019a057c3cec871000e2cda3bdc6e912ee1e741cc8b9b134a1ecc04080e50d961b1c366877b141232d441388210f92227c5c783228ef7025c1cc8b9b134a1ecc040802303de15a40c9818f019a21c40038031004a1dea3cec09707322e6c4d287b30102008c29d8549141207bc0c9818f019a057c43880070062009459b877b855611540608acc816b0fdc282861d1a961254576877b0f6610941f08459156a02d4037400186e60002001c50700060cdc55341af87ee358a000c0010dce1b9436486cd0f3a285c5058a0314221ca438c8a1505ca084c0d783230f521f144e9875714560fdc3108615149a35bc2ef41af81ca06ba3cec6dd0f391ea636683230f5233e23e5cb210bbd1e76095824d07560d523bdc61d092a1072395cd4d13a11ca650b8a0b0a0e280a38cc735009d1bee36e86f986e2249a37bcd4d13ed1bae6e68a088003000427b83731bd6372c00084f706e61b7c6f5400184260002344c6df13e9199e38986dd0e7d000600080e506e6199a271ca1112ba102450a4239887a2b6c3bd40038c422a3a000c1d300061b9c37486e50d9a0c8c3e387c50f861e3442687570fce31bc6c2813917d631941d9838907161c64610876904a616b43bf879d1026122408b800104723512001c00306e61b2c366868906461f1c4128c610ccd094e2d484450b59000e17182e505ae074c37386e90dca1b341b983ad0d120c8c3df87c70f8a229c3c6884d145631bc6c28139027e040412980030dd615d437b8a17140628444e9850b09c51bde36e8a0f14022b144e846eb8d921c8c31a85dc80073194375857d17da1d3c001877f022d1bae2d68723091219fc3f688128d130394333cdeb0c9f1b740d745a58dc227e22c0c097047e1f243f583b305a60dc41b7892712b608ec32f858104da290c0218acc8b031b34101821d064621c406988408aa70dcc6f4451f87aa2c1a04bc09713d514062bc8d14896b207c54986a088eb1bac1d94097812e1602239c48518b511c63ee837c88cb1d443fc442d81aa03843a8409793d6025c1b983491329025e49d809713d50a7e03f8190821708bc5e04097885a025c4f7872d1366265204bc09713c612d437b842c812f025c4b5829f0dfa042c52b8b8c8217119443e89b3053e025c4b586710dfa08bc376860f0216277c18789a7119a0e4c1ca8471065e33f43e785c7115a30ec2bb8bd3158e1aa43278abe88e3265408589df012e25ac238847302020d2c4808501021a154a232c29f136619c437e809712d608bc376810b13be0c3c23884731466229c710832f199204044ed84dd0a1e1404480410b8b4a10b204bc0970a3e199a04bc9db068a) (ReplayFast.packedGroup 6 0xf92533c24507460ce204bc097031902ee1b883670176249a52ec0e91a1d2786006801713c1295e0f281528f3b2eec20946c986161b1205dc0bb13110006000879d121a1b243748a55867a25da3cec6c900020d2c19f879c948b256c33086590f6528fe4e0892694770f843d949e1802a21d22c5c2e50c321d5c40d82570b16278251cc3f70c42143c36f8cc309c2002c0a28450945f03cc516c0ef10e102fe05f86bc813b0dbc1b38a1f12b6262407980ef013a21c250fc8e706de0d9c4ad87a9131127be034809e93c30b9468946c98d922784374897693c31ba421a479d8dd223ca364c0010d920d0c1a0890c8d9327844d086c909fa000448686e50f3a283a4efcaa713a11e76473837106de0d9c493895b13121e740f4856b013a063c0c9816301e621c2364c9e1134213f44f089a1000224344f58a090dce28043728a0f128e000448686c914260b94109861513be139c53d850313a218c44fc847f07aa177c42e885b10ae1eb440188811a8a102c689822507da36f24efca130c2a084c5048001121a1b9c500811d0dca283c364855313f213841f683f713a211fc4ef49eb8e12239c1b8836f06ce249c4ad898900e2197c3b3830500fa290c153827f13822d6c079822093cf03bc43649e387f62c724f0c6dd00020d146e249df89ea0f5460d840a887f180c21f85fa93b703c46f649d78cb61eca4c0ca0306da26024e4c9fb06da25fa4e2c00f000e0044475837310d927062b0856f0f6526ce33187b2935b059c00a800d002e220a4d3c4890b4d265600a80170795262e00a8017001a21924b9c30b09322d0a2b1c65d091a1aea13ac54904e90116022804909c1013e2b1850b009d25ae1fb8aa70bfe136c0db812504c60024228493b9a9a27ea480c81f153a2332427c0d3079e213a47dc8491a69233627c851e9123266c19f8970909f14ec2644841842e084c49542c19a6e136a04bc0970581008e04b80228177025c05d409d812e0272416c0971121201e04b8e1c80e3025c03847ed812e262a17bc09705ed003604b800c802b025c00a47d9812e2cda3dac09711f5005e04b80168743025c1d042f5812e0bd23d4c09716b91e8604b88068f3b025c56a477b812e2aaa3b3c09715991cb604b8a9e813f025c04f41e1812e0782144c28914211bde71589788d9b09dc1d346c785b22eea35acadb09bd1a7604082a3173e00c40c945f5955a37244d145b1931233d43d0458186e6158e4a489fb047f35344e9413781ca2c5a000c1370002251c37489770676268411f84fd86e6285a135c5750e4508fe04b84fd026e00044a386e912ee0cec4d086e5141e1b9c5008de513a204ac36586c90d9a1b844fc80e509f2147c1ea882710461f24515832306ce0dbc1b882031312256c493823b0ad608fc302826b0bb6190c52182ab159a01fc0078870847f025c3ca823f14aa012456a8acd03c20bf40c7819304da033401280fc89fb04dc00089470dd225dc19d89a10dca283c3738a011bca274411f812b0d9628240e984fb09fa285c37089f90a5603941b3851f1312209c410875b10962c5c08084df067215d41bf8d351426187c2c044fd826e00044a386e912ee0cec71644c79456176a09bc0010dd204dc4968349086b25841f3c6dd06e625e2144c373133909d621a8cb4835f0dcc50a41378686000436e894906e60cfc49840f9932e000e1b989fa80031b9c00181af140203e427e84ff141200044e840f981f209d40d7828914261b9c0018a010dca283c09b89d1000228242b2829186f6249a000c0f904ea0a240d782130dd225dc00089a111ca27a400184fb0b6203741b68379124e26244ad855f0ada0e645cd87b2826f352c30e83f709b62ddc29987b281f309d40d782891426084c37380030dd225dc50086e5141e000447289e90522274407c84e709fa131c50485b101ba249c1bc80971342256c1b689890732008c111879519da21c40af8007185e027a091c36d131103e60d78003000226843728a0f0dce280437489770512284c14889d10c2e0164109869d0e7603e406980dd0992249c0f7856307ce00bc0c940f982561b2436683230f8e1f143c687571456097412c85df0bba0b4c11283cf0c8613243638123026e003c00380f8826f025c39d81370c061a1435a8a3e826f025c39d85f5172e0e8419c810109b2338c09b4123812e1cec2fd86c50bfe1a1424d80490742027c09183388d8f025c39d81ef143e03dc07885bf10e2126c00883a08d3b06bc001800113421b9450786e714021ba44bb828914260a444e8861700b209d410988e513d21b2450484fb0b62034c06e84c9124e0f3c2ef885b100610441b683ed1312269460745b18c2e016436486cd06461f1c3e2878d0eae28ac5f5813b027e097412c8cc5032e3292148c4ff0c3a0fdc6034289812e06bc10986e912ee00044d086c90d8e185413a85b10c92034c06e85dd06da0de449388571312256c4d2889f0732008c3878b9b0a761ecc04081931bb607ac4388007159909d60018de9035f1b7c0014021844a1f143ab825880071b9401081af000627d407285b11bc5000e14480210dd2000c19f896c800703940d780210dce1ba413a82910dba000c2d8c6c90d9a084c30a8649145e0c8a001ca0b1406000c4bc429181ca06bc34880210d921b3470282131a9a0c8c3e28a2b0dba))) (q (q (ReplayFast.packedGroup 6 0x1c04381867d0ce22ad40e2844280f301e428d8a0900f2146c0f289a0850b08bc59c41e580be079403c84b10a06146428d8ad512ee0e1c1428a0113a2162c50b42858dc201e60f280790802266a03cc1e509ce017c03c89151342143c4cc89971262258407680e91a1907363e48b40813b2074410884b114e28cc390831915ae1c8c2d38d730e021c0c1958479068101e60f284e700f2251c287809c80f30794273805f050a143c29186dd107e07341c38078839b0dd44bc40798df201e44f887a9138d01e60e6854b06ea26fc50189d30af2129403c8cd114ee211c42888490e021c0c45387eb14521c8c1d983d1097920fe273891315aa24a448f8919070e201a37cc1cd12c625b44b789670a9615e425285a914ee211c42888490e021c0c41488a70fd628a454f8723076612f41f783d185ca0f4465043e7838a20fa142c1e50df1087e02f897683cb079428d89a103ca146c2a941e583ca266c1428a0903cb0794291850f09ce017c10f8931125a24f449f8937070e201c6ef421f83ca148c287817309ce017c09583e71326231c4cb8999132212942bc89e713461bf42a4821f159a21245148a1c93cf1b740f243e79afa148c28784e707ce1b744f580f9122f12942bc8387061e0dcc48b89bf13da274c50f8a110c2e131c549861b0f9a20ac3d288ab142a225c1c28ab905ca34ac526822b00ae348a48bc03d0a022be20f2c94703ca268220dc5a91576169a122c0f313cd079602f81e5048909ae08c8ac2848b2684122826b13f20ffc2f284e700be26ec4728a7b12ee15e4109841b0f9a1f443e987cf0a02289442a8757106221344568113153e1c8c1f686690bf218142bc8723122e328c2d481d51539106e2bc83ff0bca139c44e889702220894113841b0cd21c8c45988b10f9220c45a08a9f01d6119623283f284d727e4292824509ce274402f897711ca26ec4f484cb0bca185c1ea8a930fca1f343fe88491156227444b8101044a08ac52b841107da180c272866904d51046208840b04a2168c1d94a57890232a45dd84110816094423c83b31a46167c39042498e0220220d5c1ab074d0916273805f048a0ffc12489f90af225dc25289e9137623945078b8d06321f3c28087e3103a211c456811315722b9c39187010e0619f455a844383aa1d4c6918bff0b4e110c25e424580be084c507824513a107ee2ff85f903f6330250fc3ef171a32ec54f48078af2152410f8e1a898f185c54987cd1156225c4038722874b208c36784c6815302a41d249e386560cb40888748900f19a411285fc8e7f01fc53946b5855a091a1c1c3db0bbd0d061158808863328cc4538382849329ec4e842458c2227a44dd88e513f225dc1ea85c10bbe214c42e8a3310be229c3d68afb14362bd418c831b15ae19f4028805715a507961c38976817709143428bf6815f13a44fc405f8682017a03cc4e914c5017e1a289a109fa1cfc5078371124e017c07980ef10e20dbc05d895a80bf2a3c02f80af00f2239c50f836f1382256c5cd827f0cb601fc1b28807144107760508766823b057c0ee40af9596047412484e114ce012404f81e502a602bc35a81888e7f1cfc4d042dd85ba2aaa39fc4fd0bca251c1b8873e874b02b42d6424993c613841248049074a0e8c04f89ef14ad1cfe39f892695fb15dc638405f8682017a576c4a507aa354c5984ae981e603bc4414ad98e3e370c33b8bec8df71b3c38a85ec80bf017c27386fb1342264c4c688c71262266c4ce850f0a46146c4cc8991132e15e425283ef0c221334549882a8df71bec1a284fc93d70dcc50146fb985a27ac37d45a58dba169256ac9270a362472569c7450afa1daa39fc73f141d27ae02f89eb15a31b7450749eb80be1b7439fc36713120dbc4f5895b14261cfc3ca82e50d1a38e43218713138209fc3204acd958216a42d3819b157702ac0eb4ab7875e16a2555c92f04b907760ee818884932aac12444d3807a01042694ab58766094c2d682e3183927be02189ee95570ce40ff835e84930ce41af82c5049103b62a580e91705031606280ec9543016c12a4a9f8af234a254ec46917f92a6e331866691ab00f40208b6911a92a5e3a78c2105ae0eca549c3d510aa28a410985df14ba2fe42e185c5180529761ea885514522e545864879838a16a23d4c9fb0b171bf455d405f8682017a226c82110962caa02fc34500bd10061b88920813b24fc49e89110af20272142c6dd04870dcc50542399582202438e421f894a22ac4588a2910621002100c0ef01e621e202fc9a100be1be204ec4a514b9017e0a589a106e6285c37089a100be2a3c29283ff140227e42528a091342251c1b98a170af2239c47289bb13d21794273812b00f2006c4f5836f013a284c4ad89c105ca1d9c5cd80a106fe18545eb87a714a2293422684cc80f301e404bc36f12b501e647380230ece21c40f2807d02c6062202fc14b0a1e268402f850f09f9017e28789a10a1a140c27386f913f227441ea89470426047402f821f151e27444a386171412239c08e87a90e22270411c8409173609fc2728a130c620dfc32083ed05ca11fc2c58669081622bc3ff8c4080bf017c54788e700f2079404b8ac310e1025e12182011a720a141ad809680bf239c02f8079151f0d9c4c4405f83ca017a03cca671596027a02fc05f00f229ce0c980370ade) (ReplayFast.packedGroup 6 0x1006157844287cf32a408084cb11ca26ec4f4840107ce08cc24089df141d0f9e200811504622ee2054c72308362ffc29187bd07ce19c41d980a905d9148e2a3872308362ffc40483e7098d146e0ea83b3015a16ba23ec0eb19dd053e0a789a088f3036c65644018ea21d2c3a28781022a02340438ca91b5e1c045ff414f880201e402f814f0a4a0dc4493846d951e0a7e036870900e203bc438821d00fe2bfc4e0829f02ce03cc51d8036829f1434200807900be1c241b88367124e262403880ef10e2018c10e80f3029d106e236846b0e45053e0a7873e8803256c1b789a08763206c3544385818621c210fc6dd043d06ae1788ce680f301e43ce8a0b06e6266a04ec387076206aa03cc0790dbe02721a8c6490c2a1c3c42c8d5c866315e42778d72813b02744d04319937e1bf462a426b86be10041b2409d80f21b7c04e414397a619fc404887b08fa1d4a04ec4fd0dc201e618c8385133e265c3ce89a30a921bf402f8961013a0e4c1ca88c713260d44095830f06f601e44cc857909d2129420d88471052229c4458a9f1ba6179c4ce861b185101e618c805f12c2265c3ce89a30dfa0dec48a809d071a25ec49885490bea008c1468385133e0e4c1ca88c7131a264c1a88079025609ac436801b04260cc44ce861b0286264427a861707aa20fc23c87a50ffa15d428d84db07da102c5a48bf50e92191c06d8cf08a37095c12c8057192911e627a883f1092106a198c30f045e182c19887cd10c20cbc6b68bd08663182c2e08213061e289442a83310f2d0e1618c879d1346017c04e89970256258449886fd06f615241c98395118e26344c983850aee1c6c10986150c9229a438782e7113e31cc42b8c4e870b152437e88c71326084c30a86490e1e229444f88a30f92215c4268b410bc612e420d4331970a2d0204ec319132e0d4403c879d1346152404e899f070a26642bc84e9094a386c40388ab116226445148831109a189c19843858632265c3ce835100f2017c4d185490dfa24c44b088c7131a264c095830f070a15d42bb8479042614645128855146e2d0438780db01d6194464f8797170a136c30b83f7132114663e6889d0202137a23cc6f913390e161bd8549118e264c5af88b311621f54426889d171a225c080899d04562f0c4c884f508f1027618c89970f3a268c2a486fd06a2017c04e8999070a386a04ec93112c2231c4c689930a46267451c89910a36146404e45238762148a28cc47f0c3213d441f83d50f9a1ff442488ab082a22746b98c630e46015c0cb85188a3711fc30c84f50af215f441f83d50a361ff420582e70d8d1ea6280889c86330c643ce8e0e8df72b8c0c544c798960eca24ec0db17c910d645987d51139104653b85a90da229aa18cc371063102761ea84f5013a376425e4401836205ba1e8c2e50ce2309c1d943b18df60ec43698afa86330c641a8837306eb1b7449443198f3a03e43ce843506ea0c621d8c6710c1e153c37d8a6114350dd62bc837314060dcc47489bf0aea01e41ba8a1107622e2c4e943b18af215f4235838709ea0f5430b883f0fca1f343fe88491156062c44b822b08010dd61c386f886331e7418c84348663169c25e8a9f08ee2dfa18cc35106620e1c0958373137e23a44f68a1506ea280c27484a50632284430d821307a20ffc24e84110fa21f4c51987cf0eae20c442687e3115a2a7c390872307da0fcc38087030cd21fe455a85fd0ec607541d882251541104618783870316225c0888113044e104224ec0eb07b6363a208c9e30e8a0b8c0ea87f307660fcc24e43d189d20fe448b431989d20e1c6688b8d06321f3c3f1881d108e22b40f2437586e60dbc4ae835113da23a44df8367118a008c1988a1500be132c1ba8a110c360f440a189d287a30dd41c384f507aa185c263883f07da1f943e687fd109222ac0c588970456104452b437584260e1c5c6860b07a21f3441f83748663017c1984385915628dc60443318662084c1b989bf11d227b450184e907090cc60d584cb051228e41728691070e381419886911c0a0b941c387a90fc61f943f488a710362d7c63689bf13a620fe27a8a928f530b941c38373076626fc4f689d3038a146a3cec6dd06a1031611380c48df71f3c45687d1101e08bc30786fb0a9d1be6109830f045e2e3430585c10f9a1f445128855101e2d0437d8b850f2d10062008a5688c7198c231451b89ea146a28cc53d1a7d06ae1c386710e4622cc45787d5101e2b7a077c0ef02c633b41b2827f04ee06ac0c4818d0102158400a4385894a0c3c1c382e50c2a14645eb87a70f861f3c5288d45149a2d041c2822b044e33944978ba68b17058c6f88014866300f401d803f0661148e5c686710f9e22b43914435886a0d4228dc61515260f5423f87fd10fe1054354840b00ae19d43388bba886b017c21a4519908e214442488a70fd62154390872307661c0c33a81d5189e07143b5450f87da347a281c22f177d12b6117869a88f332a420d4467895a0caa221c0ad011e119c3dd82ec870708541c144018b32165c1d982e304a21e721a8c05f06a10f463058b8d0b821f345128855168212e42ef4375870e08bc3058b8d0b821f343e887d314661f3c5148855101e21343f188ad183e177c2f785ed03ca18d41ec8c56853f03cc14f4341814e16ba135c0ef04d5079639087230da2)) (q (ReplayFast.packedGroup 6 0x1b7402f43e7904e1f2458f43e58cb609fc15243c79a4a0ecc09f82e9003a2b82159c5611c01022604481d309ee2b7409f87850f120acc4258bff0a350bb651182ec870b0f642624315988e0c8c54c86d315ae151c38f857d1a7d071651288b880bf017c27e406381ca311c0e98b3f07ce1b440e2405f806e24344fc8a0903a6017c29e854709ee039447289bb13d20dbc0318387061e29bc084810502062c7c5a0847d04161d44002874717fe1e7c137874f05661e143f18add027d0ace3808a33114e0cac38f8677046d09be38083870cf61c7c45987eb0faa2d641d94103870e1efc3e387c31466229c3c687e7065604fc1d982af15ba09443b48d230f6e1c7c69f82ec80c700dc48689f91412074c1b3898900be14ec2a5892706de256c29e854709ee239c47289bb13d225dc5658767014209bc1bf80630406084c18f894705fa105c521857515b6163432f8a13062a040c40e88271042229c3f582b2862b1e143c488a70fce0ace42584c68207086427b80e503a604fc08187e3114e31ec1f2410383a613dc072813f162e086410583b31a4a0acc458884d1a6a292402e81030b390ace10c84f718f6312c1f2884680c700dc48689f91412074c1b3898900be14ec2a5892706de256c4bb826f06fe239c3b380a101ca23944dd89e900c6207441388a70fd61f243ad83b306462c5c18a8ad70afa1002137c8e70ece2b2c384807119da2e6c1b0835f10e2059c00686630cce0bd45fd4063941227e402f854b124e239c1b7895b006e24340e98367131225dc3b380a109ee039447289bb13d2018c3c287870f12229c51287e706460ecc36986d915ae1c7c583857d05660f6c46e4063941227e402f854b124e239c1b7895b006e24340e98367131225dc3b380a109ee039447289bb027e0f1c03183230db209bc1ed8b0680c7251c5048037121a2c5c2a5892711ce256c4bb876701421c2403881d311ca26ec4f487bf0f86229c3f383b300c615d42be8417080208741c2406383a61f0c3f383b30f8e21343df88a70a7a151c27b87210e461c041598063191109be36c8313062a147c0eac7450ebe017202fc037121a27e450481d306ce262427b88e711ca26ec1b8836f124e256c20882030426251c137881d104e208451988a70fd6212c0ea85a90aea105c3b38977070e017c2b8441780fa0bf457f8a431382198c62e87b284df08641058203006e243450481d306ce262427b80e511ca26ec4f48c4701ae2cfc65b84c5161a1d1c3a286d10daa28041e783d90bb227443af880b0c6627041378977070e29bc53b81010aea317427284df0f66105c040846284df27444a388e70ece379405082fd141e01744da8677027e09bc3c6877888230dbc01b890d141227e427b80e503a623944dd89e9082220744138821114e1fac3e4875b1096075458f8323162e04fc1f385af0b521b4c18a80a70af20f1c08b877f184207160e2871e882313dc07281d311ca26ec4f48b3f196e13145868a990da228041ed83d913a21efc3e387c3114e1e3442687e7162e04fc1f385af0b5204040538575158a283c6e18ad914920e1c10f440d8da21c0441e440188022ae438f811705662ee2200c5470e02348c5ff82b30f06316439143e58a3e2c1c02e85d10ebe222c380883a80bf0f9c647805e878f00dc126835485871c0c2bb8720853f0f1c1e189a9160e23e2118c449089e178a10fc4f701ca074c1f385a9152e15e43bf821f104e035c54c81170f8e1e3409b421f8f921d6c6bd8117026d07563818577156e1c82054c0a916d1053e02b874882870b0c57d40a98fe60fca01bc037133602a412140c78ce2217c4538d3281531b74504803781522d4c01b40a9806e1b7c2a98036811b008c4364079811a227a01bc037069a01e2046c8571042346425e4037806e13f44d040378dba27e401b89a080db07e411b40638a7a02342be80a880bf0ecc20085ae806f087c1c3814f00f2017c1b88927018e28042bc84e9094a1ea4089810106de256c01b881d108e018c25f84bd0b52034c1ea81bb13a201b40a9403780f21294274857911ca26ec4f4821f070e017c5198829114e15c454f87210e46302c2f487010e060ae44c48143053e00dc4e8853b07aa3622063c371018e025c27a89d1124e01e402f846c818f087c1b88927029e01e402f836f12b6031c031c53b151e00de384829f00e203bc4388063043a03cc03f803707ca351c54d418b81d60f6c558847c818f256c2658371124e0c3c0bf80c70fc61fec40e8847093a0f9c0c5846d0461062e1c3818b03aa15c21f3c57d10f108c63e788ad12b60e1c1b8892711ca26ec4f48709049a27441ea8b0d097a034c36884a70e421c7c2ba84df023207140dd823110e201c4547423180c6087439f41c5876616bc1598442818f0c3c0bf895b09960e1c1b889271466229c0c58571018e2144424884b0fd628a43ff849d03aa15f40e28c53082226241ea829f13a1075647289bb13d204ac08a877d0f021dfc3a287f7046208cc3a7836707ea075456e898907660a7c05689d107aa1032063ca330ae2062c453830f02fe04ac06383e682ff03ac1ed847d14961312063ca33031632a42b888a712b60e1c1b8892711ca26ec4f48709049a030c06d80c7093a14c441383670f92262458f829f00e2080c438806301e61cfc0dd85af02fe) (ReplayFast.packedGroup 6 0x362c1b880e511d607741c583890ce2183c17281370b261dac3a98835108a206424386a910fa21fc42f88a7145230ec1a0857f0b821dca1a0c559196e160a18fc60f05ca37e412e822d00a6016459643158aba15a42c542ed8ad2064a171c57518010b6e6cf8b4f1a890b5e36186c50cae1a3a15acd77098509be516892684ab18ac5424253921e092636e890c8487083c326835c82eb17043058c14826f0eac258804c825b294c56b411795960bd203cc0790e1d040e5b48c110275030e6f783b2817311fc546407780ee05d2044c61714b9018e164868e80bf11441f5806f01721072026c03700be23dc4c9898d118e266c4cb80e50112268c6c585f50b620de40268203063e018c1bf80c3133e084c1058219126225646a381030c860a9466e888e8207152437e84f719621c3c6aa85d107b2226444f87871092222c41080a7026e129c25481d10e8a1d443b5881105760ad43bb40c380be00dc47b899b132e022402684f71346152418f86fd01ca231c4c689931342084c498820b043219240968cb10e1e35544cc85d10bae0f641ea889910c22644445862d0a1619ac4ce834312d5018e4d1831f0406362c2d885f500460de407288c7131a264c031899f1342084c49889591a8e082c10c81030c86191c15282ab111e01fc296886d0186224a081c5490dfa13dc463898d132604b4658870f1aaa26642e883d907aa226444f8787109222ac4c8888b1042029c38f87210a16129c25481d1038615d426d87510e8a0fdc408876b0cf22672031c0e5134219242a486fd09ee1c3c6aa889f109222ac4108062809b00dc4cd88f709ee268c2a4837906da1bf407288c7131a264c59d81c513421f3442488ab009a24c4081899f12b2045c09b86470ca207e40f28393043f0d0c4b041f981ca13dc2a481c5109207441a087c083cb29b457983e7188d045e31486430dfa231c4c6871f0e4219a431a86bf08ee16bc0e8865117da19f415c899d112e246c4b04103806e23dc4cd89a30dfa192459d404d806e23dc072899b09ee268c2a481c5115621243d287870dfa2cec463898d13262fac0818117026e3534323865103a60ac415b8ac104aa095c2bb804d0ba6202c262898f0665074e3a98bed1032269a09bc57d0332359208bc6491345040e07284f70a9207143c38beb1156268437e8b3b118e263438f8721157219a431a89991a9a19444c88bed0cfa2f8207cc2b70bd9029e27b84c50b5e04fc0538c6b080e122402e87631031022602f862e80c713dc62388c7131a264c25f86d10e421c7c2be86750cda018c5e989910b5e07446634063897e32dc36889990e42153c28585751716267202fc41101f21044121805f08220c541b989c51b1617d40318387075a25e420b821306e60e1c4bc8367118a07741b9838712f20e241c5837f03a627b447489bf09ee0394610877f02060c8c5438088820723a44df83c681131d4c27b80e506461efc3e387c510521e344268757026e36140808339044a095c305821f153a151c5ff8a9f1a46170c20d811680c7104402f82db062a074c2fa836f06e628544f688e9137e13dc072803703ca383c31482ff0206080c18f83430dee29bc129810504922abc04482ed04de0abc44b87cd0fa61f3c514878d109a22b409f8063003a2ffc10587508113039427b81d306e6285431482ff04060924537810513da23a44df8add027e1e14519832b03f208643a287510f360222124c7e30fce28cc3c4832b027e0894025826c82070dcc4f688e9137e040c1a189788207039458f87bf114e040a0f2c37313da23a44df81d309ee03940f282d7155e1f8c3f287e7114e1e2409f804d042628a46238a25038a0c8c2a386d3131e1c7c33d880a83cb039427b82e3080215f410980e504920792129c10914dd09263f187e5114e289456b832283cb0dcc4f688e9137e074c27b80e51276110c19187bf0f8e229c412884d0e421c8c62381e504a60922221c4f70da60f1c56b8a77102a22c42a38c688803084c07284f705c60dcc4f689bf03a610041878b1f0f7e1f1c519878d1796013409f42e385c62fac5188aae88030dcc4f688e9137e074c27b80e50e9e10043f28a25078e0c8a200c37311d227b43a9874f137e074c27b80e5155e0f1c19187bf0f8e229c3c6884d026e087c2a38bff0802348c2e1841b8952222a1e3c0e50db2263c02683db027e2c9458342db8822090c16d83870822017c1c58389062a0dcc4bc83ad0686383c109837313da23a44df81d309ee039430a8b27009a014c3b5874f131e0c8c3e387c5104a28ac6238c4e862b00dc6e242db8822090c01b805f08223714072837309ee074c4df89ed06de0c5420d86f7061e29bc16d88b30fd61f243ad87d5163e0f1c0fc832a85b70dcc1878935140603940e984f714de042408289ed11d226fc0818b1f19de082c3a287470ea21fcc3cd82db1422110c3f187e5146628a419586fb046e274c1378bff1619110e3cd81d31a4a02243b542db8c0e153c16d87010e060fc44058bff018e11ec42385ae85b711fc338860d0a9e11d436887010e060b6c1748a6d0a8e1134630410381ca074c27b8a6f02120c3c3e387c3104a21343f38c4700c6151c081441b806e371418a84178686383a18ac37311d226fc27b80e505ca2abc3f187e50fce229c5128a290f122fac10983148823))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c1b8807103b200a40778136832f065c0cd86d3065903be1d5890d124e07a42b5809701de008c063ca2f018d067e4538a330cea08ac233419d914e28cc0cf819d15ae0cb215ac3d90c960ad2038c071151d0d9e252836686e71ba428c407b886201ea121c2df04850ba637682e881db13a407642e589d20b921b7c45308aa1c4a0e9cc8f03a50d9e365866a80f7024c03d435d8c2e20fa1acc6ef1bed090e30582428683183425a431f87262f6a176c3c9193d0ba6305850285cb1b9c54f42858dde0a1216dc2131699042e372810a8237184408d429d80020d6214cc041153908fe1a48d30840f000444e42018002225a0eec2c5086d01c61b881d9005204dc0ee8709124e15ac04b88e700e21d9c5178b5a83ef1b5426141dd805224320ecc02909f9073e312896a829b008c4738cdd06be33b413b827f10e207840a687b2835f09dc168414d80fe0bb2063c19300fe21c2014c6dd026e00a4063834d0b260dcc487814d094a13b4072834312f20e1c18781d9167a33ac6fb83710f9a170c0e7413584d2019c6e040c7835e00a409b85930962080409580c706e623a44df89ed1422188c1a18979070e04d436786d10e021c0c0fb89d30a3a07644b58a0283b30c3c1c381dd19d5031e10081370ce20dcc0728207047e25e41c3830f03b2031c3918ceb116622bc50187d5101e22746b68b2e847f0d0c01442078b26139c28e872915da274a100c02906e60d3448741f7861e039427c83d50c2623340c5881d104e208c51987c914560cb419185db020a082c2554135861e00a43118137026a274c0fb88b30faa2cf437d8a0283ef0c3c07281370b261c7c39086690cda2ef450184a509da2cf41b887cd039f28a441e4135861e03944f689bf11d20ffc27c83d50c26073c38f87210cd215d40fb813504021f3428c8b3d140508065128a29182507de2fc81f707f2090428c40c78e061c04368830f0b82181c33885e501ca27b44df81370b2615d40ee8729140608041ff80c70f7e2074429887d0646081c1b8864b0bb21d0c41c84c2840f176c35186a107b20ba464640c79466031c287832c8403274c1fd88cd09ba38f440e41dd861e03942768b3d06e21f34514840c83b30c3c30389ed137e23a42a788b3115e073c3ea880f13a60cb459e8b2f0a3a04046b58a02839f0f5427c80e5116622ac3e48a2910aa23346bc86d9182504d60fb85f8826313ac58740298dba04dc1d580290e6a0dcc4758135029a132c0e786270a3a12546b1834f07fa02ec1b388c5155a04c46c541cf86e604d448781c1847e25220a6c5930e521c64501413586e604dc01484b1029a125429087190e6a1a441d5813507fa17941b78d8b0b62138c0f48cbd0b7a14cc2b48c7c829b0dcc09b80291292274c1a289790a421c641fc8a0307562ab46c585b100460534508861b198505361c384eb0df2334209ac4950a3a189c20e8425029a364c5bb8cbc82631d9c0f08305197a02762ae8b42805302741b98949142a04c401480e506de257417288eb13da26fc474813709620eac49d861513a60d9c4628d8b03822934643804b00a604d40ec8979061e2d044d58bca8383084c30a80e505ca1e8c3d287a7114e289442a8d7b06461b4c36b83130e3e0e0c3a38675053207040e741d9892e1d9a014c13106e628544a48029013904866428c8280530e04462838712f20dfc07282e511d604dc25883ab127618544e986210a3a2ab46c583af00e22e6c1ae848b026a012c59384ed140604841fb842f0052107209ac51d0c42109414e83f7079e280c2768c3082630dcc50a894913da26fc47481370756243c290813106e22ab46c585b103d201c4100834512f20c3c17281370b26077409a864b0c8a07643818811040e351452682270096054c080889d0f9a28945a0847d1579081e18787a30f4a28cc5128897168211f41138abc83b304dc2c981350c960b941d982130c2a0c3c0ec808715ba29343d187a51466229c5128855112e22743908b4108fa2e1411380db11161d2c64f87810afe04520eec7e30fce28cc3d3889d1722293209ac2130c2a0b941d9813503b21b3c2ee88531466225c20c889c83b30c3c5ed81d90336065c21a413585ca0ecc30a8add01562f145264131870e0d144bc40c983c2063a061c163062a063204ec1370b260eac1b9894911d226fc4f688eb142a2844172809d0c1e19c44bc834506ce243c46280e5155a0dc46c581dd01861d9c05082db0d9e1b44098822d019207041d984750fd2111c6ab41318bda21a443087eb0f5a28a41d9825b026a3182064c2e50c1e0b6c36886d308520394338876b0ea61d3c3c8884502b60c7c1918211040e1e64064844f088a11243518a6510fe160c5148a908193039433883410b060f4439188b3115603245148131167d0d0665b8cd70192209a18fc7bf0f8e229c4128723081a13b42c142db8ce2153c6ac88af088e0ec2061c0e50ce2183c17281370b260c7c38087030ece1d0c41d80a110260b6c116876b03820f4423a81a3090e13e4061431f8ce2183c17281370b26153c45988af0fd61eb440d83b30d520704109831e83bb0dcc50a8949142202744bc83ab11d226fc4f68345121e0d9c4628d8b155a23ac258837f07120e2c5cd858106ba11041a081dd1a450d7666e8c7c86830ffc47489ed013a25e41b388c50756) (q (ReplayFast.packedGroup 6 0x29c20dec109037a04e215bc54b154909b639b8a0e828f20840a340c394220de41bd836d0512255c491898503de1594011826910ca03c4061426980fe0eba132c0031339096e140818e84ab192430985da820f133c266810708c9093e30e86810d7909162d885f5004609140118193031a01fc0b1886c8497184c0b8c025134105060a5814109c102a608380a880db14dc0b8402f805e11741f5401d821a03941878001103a209c51988290f921d6c70c832f16d20c8c09d8139081e0adc594801d0146292404783ef0f3e01b208cc11909c107d61bd891c83c30cbc19581a10229073e1f183df132906e6112820080db093c03641b38ce608b42f8414985ce096a09ac705192d045e1068256820717041ea86170f962bd2012c6f50de60092064c4d707f102ee2468d16809b1c5c4454025809a02ec012899f11921b742d88d8b0192008c0f480c310da01fc0c981890ad215740af8be3111e0bd432c82a681770acc026408d83660d82026c04d011a2644012899f11921b7c36e8997098e0d3c05d83fb16c216c46c580c903c2008c17f8409018621b43b6807f0cc2064c2ae8be28177131c4b0859311ee16c466f80c90176266427084db14be06dc1b086cd06c902ee187800107aa13e407288c713261294098810d197e2074413805514661d6c70c832f0272103c15b81da811b1b7c4cf804d11ee265c04683431ac61b7405d899f119216c46c58117019102ee255834312621b744d183ed133e125446486c30d8a19a4321809d133a0fdc05d89990dfa13b425282e30b7a07846c5409d800217043058dcf183d02364cf804d132e125447b84ab11920d3c04684ed1332073c0dc82f7081a1b0c31d809d085e16145f186610191027624a81b9069e04940048dbf0976107403584d90b7a16d404e81f4811b267c02684ab069e25844cb88f701ca000424a88c9020626640e7808d026a052417b81b98b122d440d485bc82931b0c3628dbf001600d413682cd049502364cf84ab01ca26742e080010206266436e89a3092a12ec20e804b00ce099413483ed011a1b0c43488b30cd217cc0a48101064e10bc2ba86fd0e4d0526072899f02761e14519820706fe16c46c580c906be33746a3888e820712540868149079e12ec20e804b07da040a0a4c4a5098232fc40e804b10522dac12a408d934600943ad836d027625ec6c580c902022b0c04640b7816e025424c8dd0828f212c1e44025933e06e44c8862707120c5447b834512c20d3449881490282009406986df132e114436e83ed13462d043c787c7133a20945538999094a051c24a899b09d22d1a0a3c4ab133e06e44c88627071205240a38025084e0fac22c85bf05650c56026812b071206e44c880250956267c464849507621b7c07e80fb019a032418a85bf03da1dea1d8c6dd0b610e260dc89910a2e14741d841b9809a034c4c681b9069a148449880010426185c1c4896116821efc3e387c5114e209451583e90dba1b7c4d18141132e0f540988ac91aba177c4cc86370ca21b3c26f857504710fa65a087c514561d5c30b82130b821e3c57a84030bbd0e2636f84c7132d06e61ff80250dbe0fa44cb88f7133e03f407d8d4d019a24c436e85b101920c541c4858b19ba31741b281b904ee0d0c1d340c98dba17d2012c99f004a00cc249899b0976264436e802b006223242fa85b11b1603cc07b88f7132e353449884b51a8e06ac32c800d02ce032225dc51d0975131e1a189311a9a0d1447b44bb8c4e336a249c4930962164c1d844b5851a25643b644ab9a120132249c6df132d1226584870e890f0b9c16c8a6c8903008c478439b873637ca23ac27f0f6a0a9a140c7ed04ee0a02064c55d019111b636b80b488cf10c421e86648533133c26681130531118e38e87230562348a227c1a3040d1136109825c8893198c4eb44478432357a200c5470a7a12ec2004445948e027a221cd4f0bb911061018b1e886f1c3c36780b4886b11dc350442f89be34b4272442989322c0a20ccd911395105e10b8b18870b151c1c243598b820d621d6c4a7097d0c1624983050759104627684cb11aa304403a440f8332103a206c2f70c521b1219ac335127d101e2ba888c88030bb42ef43e785721c7a1e8c02312950cb6007800710e908d6195832d046a08cc57043c989e2296a1e3cb7d0f6504b608684f10af204b21b8c9570046162c432404d80021b7c026400386e21b84001807113f104b62808b3d025a346a1d9cd4d13e50ec6000804c875f03dc0c943ad8cc21b121c5c0f101ee220a1b9c0010f7e28944538cab06e50e26248866119010dc600184fc829f19c430685ea80a300d41e540038dbe000a014c051029d000e00080290dba000a159c001006d076607880f710e905362e086db15f504de70d890481df15b42af858a812f010401f85ee80e32a3c000837101de01c409584b1075604dc014892703b2025c2b588e7004605341c4887100fe0acc17e82f1013e07840af818e8713239c0b18ced06ca0b1c13f81e1074e063c06181b9010236043d942b391ce087403f83e505460aac13b866303c20acc3d9414d8ad6239c3b3814d03da01f417e818f03260e1e0b1835b01fa00c44da438193562d020ecc02900e20eac0958354829b337467688e70ece008c0a68b9b05fa21c44d9875c81df00040ec40718002) (ReplayFast.packedGroup 6 0xa1457b81a105622ee40f0404d81d62514117850f0b820c3c714800113ca238402687571456203c57b8741075e307c2ef8b8505d20a3c05287cd0c6a112c3cb805b0e161d7c1d8c8370ca9013607589450a1e17041878e290002279447087d1171a0ebc3d187a510be21541748b8500990ebe117830f00020cbc5c681a115ee1d0415880a50ec10eb611785c1061e0004072829d163e1e3c5c4810d02121efc3e283f110be1d5c3fc8d710e82014c3a9426b802609ec011826a874b0f9c10040fb8dbe284a003c00701f50be600382f88743001c1d842f7800e0bda12dc00704b50cae00384748503001c14041cf800e073a028c00700a10bd600387ec8583001c21c42bf800e1f62132c007079508fe003843a8337001c3da4159800e0e82066c00705e9032e00387a0813f001c3bd409b800e1cb204cc007013d024615f824680f719244fb4073800e114c22f807f02be05ec3ec869d0556288413b807b013d017e4af83d1122501264b08047922601cc4ba40458afa066c2d4404389fe136a01cc0dd19f5006616084e0802315d4393400f8a92184c1ea8649074a1b4436a8488800f09941d6815911ce0044003800f003221d41a580ca803300440078007008e21ac048809b013229fc421801911ce0114024804307d635343f0850b00721142023c011000e003c048809b013229fc06688430032341c4414039883e189c251401991ce004400780070032148443a8091013602642898a7f0a3a1f84283886b094a139c06688cf00720074466401987920044003800f04ca0124473805f003208fc3f0834b10ea1b7c023405f8022003c00388e704ca0d2c43a884300be1f8404d8099012235341d7405f91ce09941a580070022003c421804500920f7c21b86df00bd093e2f2832a80c7179403140b78bca02da013c24f004d148e577802685af179416b41fb83f6009a28fca67004d10fe21f80268a372f7c013451997ee009a287c5e51c19140e2f28e0a881310240134501958a009a11dc23b004d13f652c802689d7180401344e39b2a009a26ecbd9004d13665de802689af352c01344cf9a92009a266cc29004d131e66180268977327401344b59636009a194c329004d12ae5b08026847b08f40134493954e009a237c5f7004d0fde1fb802688cb1a14013445d8d02009a22dc687004d115e30f802688ab188c01344458c4a009a21bc621004d10be30e8026884f180c013440d8bfa009a201c5fb004d0ff62ff802687f717e401343ef8bca1a321f1c5e507f90cb62f2868e826317941fd40bb8c36009a022c3ef119604c447380cd119e00e40088007001e011427385210a26141c19688850176235a023c011001e001c1f18884808b0044003800f019602642188131008e115422f88e70e7216d4022859087df04c4023845508b6239c02480430a3a107a098c04708aa116c47380cd0092010c0088007001e220c09883ef1196107c21084e70a1618b4313862111ae22f44718027021a08bc68543ef91ce026c04c8091075e04c41f1c3c91a9a22f21d2c3d509ea152423783a5097904c645b83e304c9011e02383c9117902ee072801d0261011e05d88e30866026c02480470d160f7c30188de87c70d2c47343df819a08bc6d3886110aa239c36e8d5111d50f260088007001e0eb406540bb91ce024404d809901760ebe36f8a7e8177239c02480470176237c30d85fe8177003c34888e70022001c0018db71192179405d88cb075e03941a588b6875f0eb445e83e9019902ee219862701750eb61a488e687130f0417d835286e3150c1d6434f88ae1282185c05917650a260708cee84cb004400780070195056636f88e6819b0044003800f0196230c19f88e68197000c436406d819a01b2013c003133a0d3c01340c387aa3402013ca0f004e250c00183491339009e13286dd142224240658a0511be030c1bd836d06f20a244fa8923130a255c0f7830b01f615a42ae898b06e209fc3da83c105461cb401389b102b103ee0c980fb04b509960658a050e7209921aac35504da0d4a1a1c48505ce1aaa18ac8a310b610da159c8251689032e5688a11141e0acc48486df019627d2185c02311be0c52159ca0f0696164c15941778e9e29b42238c4881fb34fc23186a281f703ec0bb80cd02be05f407e87d900622e8c1e0417782ee0a02065c6fd000626740658a0d0c922cec1098349128509b61cc835e8197000c4ce826d01950be6396839b0889032e5078de301960db44c240cb8686250c001899d0196273417c830b1996255c507834b121235344fa86e106f22842185c003133a0d3c001899d07320d0c4a180cb139a24241a98d4d0d110be6001899d07120d0c4a180cb139a079c4848d4d075d032e001899d11be0d0c1c483c906161cb41ef82f9141e189c06543df800626741c488df06860f24185872d013e057c3f68ccb12ae24244a1821304460d4c36e86df142227d437e865316750c2e04a830b03d612641e0839906a6189c6e843c980060d3c4ce43b18e5a11121d7c9f50dbe283a1c4c92306f62b44508434f8696283a1a1c003133a0d2450740cb99ba0d7c0c182c90196262a077c0ef03190cae24c80950c561b0c6d08428862b01f403f872d19da219217bc7ed050209dc0bc82a682a310840a8841c85c71bfc29f870e833f0e4c0cf42cd8e0a))) (q (q (ReplayFast.packedGroup 6 0x89420183fd0cd207d2226c9c70c2e01644f883f9021a0ff411285fa811b02ec39b8349067e0d2c00984690a2a0064251853312e6164404d808c83eb0d2449e833f12da08ac113897f061e0d2c4818691075623444d483ff00b2185c1fc81f50f9a1f44512875705120de46bd844d06f600144a8891d0f760be405082ee83eb0d2449e873712fe0cfc4b6830f0696240c00089a903ea2894144837906f6254448e830305f217f4050837f0b1907d630b80590dfa00043d288ab089a0b4c0fa801182020c9c00884de83eb081c1bf81f50bfb07bc1e045fb861e000453a87408bf31b744e445f78faa2b3a2f9c1ef092e13f22f8c62b0a391496234842f09160fdc28a8525094610945bb8d928a2b0f9c0f981e30a2917be0e1858284fb2db45ee8bce80bb1fc402e41db84fa196c15240a38146076a0dac0031341066e0cd81b4875f066c1d7431583360c520bbc19b02ed00760cd801c8bdb066c40b44878336121a231c19b08c517ae0cd8c1c8803066c20045e98336289a11ac19b046900a60cd802883cb066c0f245e78336348a176c19b05d917960cd8af283af066c0eb436783360d9a2dfc19b182516f60cd8b348b77066c6eb45b983362ffa2dac19b1a4116ce0cd8dae8b3b066c3a4459383361dca2c7c19b18fd076e0cd81da8b1b066c5e54589833631ca2c3c19b14d9155e0cd85568b0b066c627458383363222215c19b085516060cd87428ae7066c3a64571833620ea2b5c19b102115a60cd87528acf066c3b7456583361daa047c19b011d15760cd880a8ab7066c3a7455983362fa22a9c19b15c1150e0cd8a488a5738dc4fc40c989fa0324251452185fa1482003c007199601f404d452780062532292c3f709161072021c3f70085148621d87128a3b11a436245158132032c23286c2875b2a0c0f884a281fb322c07e43158c160eb211ac6ed04690a663778298829b1bb40a641998c920c520cbc199032d0d760cd835c86171844185419f8dd2067a096c6ef02590676374819c8367183c0d944178c9a105a0a7c6e5029d04662868118826b1ba409a42cd8dd20b32289c5930e7914462c9852a8a1f164c29345098b2615ca24fc593093d141e2c9858c8a0b164c2c740198b7a006227ec5bb0031131e2dc8018898716d400c44a38b7e00620f9c1f30031078e0f180188937161400c44978aba006224ac55b003107c60f880188923142400c448b8a0a0062244c5b3003111d624d801888d7125c00c4469892a006222fc5890031114e2c3801888a3124400c444b8ad2006221dc567003110e624580188833159400c41e983d200620f6c1ed00310fc62b5801887cf1cec00c43d18a2a00621dec52100310ece397801887171ce400c43878a0e00621c0c513003107be0f7801885fb1ccc00c42938a22006212dc45d15e1073618383c083770fdc1fe419b93d2066c17e8939037623fc19f829312d206ec47f82fd1272096c235846900021b7c4ea80e5002627642768d29039a20ca009c4370a16004a194c51d00310a4e4e18d4d05250bf61a4819a84b7096c0dd89e885271b7c4ea425b91fe27a436f89d50006264c12d83491271096e001899301ca27a4234878f067e25a20ddc34b0337000c4c9410391021a82038c67110a6215c4538881176d00d62078dac8033282436f8a090de227cc00c8a0700e2266c37586fd06f624841c58983070e00d40cd853b02061f0c44f8c08820727cc038899b14120d2c48380e5020500d601a8a0913e601c44cd834b120e039437586fd11220dec490830f00020e2c4c1838707e225044ee89af07820dfc04d825b014214ec0dd8b1f040608446578bcb0c862baa0ddc9f30032281c038899b0716260c04d80a106fe28241a5890711220c3c00083f112821bac4ee89af0f7e1f145198a2b05262f2a01ac3870716260c00c8a070dd6282437e89f300e222441bd89210046266c1a5890701ca0c3c1f88941063e27744d788d903760ef417a828105ee09dc0b181790c86220c151801b040600d419183b308321f1c3e28615075a1e343ab8a2b096a08246ce8be8806f0f3c25a401994120064000834b006d006637582fd070e000c4cd8303087224841f38a0900320e1c4f989070006266c181869107e225041e8833f078225c4072837f07020ca200cc387087227cc483800313360c0c490869107e2250450483d1067e03944b8838b13060f9c1e0837f171a1f34512810280270fdc263801300310bf61b6898285e30bf4178809884ab0f5426186d504a910e61bd86ea87e3000c4cd8349141103be0b180ee87cf0e1c17b82810cc219644d6438b86da1baa1c3c6eb06f22552194c30f120e38644fe832913961b7c1d9425b9242026c03e802303d6064c12d8ae907160e1a0cdc19b057e0a540af825a87bf1a441e8c0031b450f2e1078bd482330fdc08c43c988ba1902142c4570e620c1c32b845d0d79071e1c9867516ae08020dac13f0276071c57041a9824a06d40d483c083c3026c1b0411785be045a0d0c5b7086e13f2081c99b069222445a0894081d70d24001899e809b38a44a289e511c2143c0268d4d075901364a2850f0b8238a44f288e1009a2c7c1f487bf0f8a28cc3ab8a2b07060eba026c9450a1e38a44f288e101b6013411785c1061e000408d83d50206177c02b885310ba28cc42f87ad171a) (ReplayFast.packedGroup 6 0xbfe17f852683b7076c2934007800e149a135c26b0a4d0bc61788526847708ec29342f985f2149a17bc2f70a4d1026204852687130e24293407380e6149a195c32b0a4d0e6e1cd852685030a0429346ef90ee149a0d5c1ab0a4d112622485268ddb37c429340c7818e149a1f2c3e50a4d17d614685f48047008c29346eb905a149a373cba50a4d05b6146816c8db72ebc29346d9851a33a2366cccb0a4d1b2e65785268d8f223c29342bf857e149a35fcbcd0a4d1abe5b285268d3b2e6c293469b8f2a149a03ec07d0a4d09e613c852685370a6c2934295852a149a14bc2970a4d0bce179852684ff09fc29342a18542149a32dc65b0a4d1996146866480ff01fc293427b84f6149a17dc2fb0a4d02161468084850f0a3414342a98552149a153c2a70a4d020604085268cc7198c29342a5854a149a155c2ab0a4d196632c85268cc31984293465f8cbe149a10ec21d0a4d086e10d852686030c04293468f80a631e211ac37f046a026a346c491098d03ae0758a128d13284c36e837b14291a1e42e882701d22fe2342c8631b4d09de13b852685770ae415d8200889f069422742a38546149a335c7011019183e476810d123d171e15f83c0811f023c649458b8cd60fd22a8c2df1a2114563268bc6884f0fdc213447b8936131a206c469085e14520d9c60f0ce211fc242847b0af215f42c985c717da315c0d942f587360bd21ddc0b713ed0c0e0f485b1048a008c24b844b0b1621b2134c003004900666b08018835f000c4d084090606008c0d7826900a21ecc0b383bb10e201fc155803103110eee0f08d8d195d01461818b011b1a0c0c5808081004621c4028803119e601cc0c442698006268413484090e62285c3218661081a1ecc1bf8cdc835f0c0c0d742698e62285c1f383030a7615442a4892713f203bc0d7c2f705ea0eec35781ae81df008c4ed826901de21c2340c4690759103637e800313420f9c3878899114e386c38f8a010cd20fdc206443b892a10ec3d943cd83de125c0b3818f00fa0782096c017001a00541e640fd81ca15e425286e709ee04b4086888d061e00743eb839519fe20bc5288323098231842df8c4703a2206c45685d701f917262a68c9084531724114459d8a921c3a256c6e9072a16242ce8cd2860b1ba451988a7095a2b3c34d822506090856181852682930c9c0a482150aa5130e37e889f110222b438786a10e3a14ec261467f8aea14ec26340cd819a20b233ec861021519ee5b38287058a100a33cc5c107aa0f641b3466b8fea17b22d7c66b0b5d19ce2bb8d1c8cd714bc2d644bd8a7a12f2333c4bd0952194e25385e881f30aec07c46378dba285205fc0bf093d18d61bf8399025a25da317c2250bf118ae30889768c53085c2f1448389061aaa312cc470bd104260e183950211069e34889590c561af2084c109033a15f40d3441b85fa1c4a056c6a3015a1a8218dc31b083513fe2c4858c892713fc24943a18c620e82310cbb70d461a8415880ad815a16f2144c6490511141e2bb870315fa2b04055804503ad124e1fb8493036e136a1eec22f1aa228d46d341b7836e141a144cd7b0c2a215430c80b50bc608241ee86d70511149e4ad85270c421892311c4f70c5d18864ad86230c42149c19f894b049a22fc37988411a9a0c54314894e8c4318844a8462f803a34f2114c229155118663248619144a215451b8d7b0412357462482e30b7518b600e88cc8c5300044a5892b0c4604ac4ad86df002625444208953094a13b4072810d16820a743df822510522d541fe4625869224aa311c8f112b60d2c29346218dbe256a274c4a509d215e426642d78e620b5a30fc50709b5187624d85388c371f1c3e28825145635e2308c94700060cec4d0436986d22622306c36b1311180e53d8a3d13a118061f38a12890311ac00c447189fa131c2348528870711a4251421188e215aa0e6c3e70399076605581d70b5104ee47a88ed09020762015c18d0056063a055c5a90156169a051c139014604ea0fbc21101c22c7a0b4c1e102d20262073c0e707b607dc1c145ff81360f022fdc4f70a92039459d86d306662d12159c4f70a920394109864903320acc59d4215842a2f9a2fcc001169514ce2a98d5b0ac905260298148865f0c3c3a08b91065d14761bf8b8c89bf189c28e44c38aea11dc261445f81360d7a226c1df073a0f020f1c1e308be0062127c309049d08d6050823487430fe41fd42ff85fe2c0a0f9c1e303e602621cfc003132d07d66fe850903060e8208dc9f9016f00041a5833f0692240c4b6893d061e07d411780b70f7e1f14519885f0eae0cbc080810d13e2046c4e380590c221d0208dc50b1ad62f2205bc6f503ea0cfc4b68349127a0d2c48180b7138e04c46b4811b073e27c205bc34b12060d2449e833f12da1cdc5a080dd123a07d43138dcb0e120de44e4895105f202dc520437388d20d5e20e8425016e261a182c4030cd200420fac1f506ae17e20fac6f503ea25fc05d833f12da0d2449e834b12061cdc36e89fb06f20dec4a8891d0606102417c81eb00fa0c1400383c1112a0dfc29a812d031227c40698373168107d64bf80bb067e25b41a4893d0696240c39b86f50dba27ec04689c700b2185c22681f50e8217ec3d181011466137c100845f06fe0dec06585fd123907d64bf86f5011a271c05d86dd13f6)) (q (ReplayFast.packedGroup 6 0x26444988615042600dc1a841299b6a17a208ec35d0ffa185427a83d508fe105402b840b115621243e6811d0cea19b40948569177616e419841298002113c0cb8d34823b0d743fe861509ea0f5423f8415115621fc3e682130002043c68986730c8a192c1288487072a0802032c003053e0be40de86490dfa0ef40008003068a0d341a5896112620dec30a83dd017616c40f4830300fe091400480f3023a14ec3878351113222941ea8a330f5a2644197843700ca08940a981bb02510be61bc82c380060a7e1a589a2853b01140ec4291910e169a0d2c9b906c902b60d280ac837b1b7c001834b132d03d607a80ba833706f40e3819b12fa150a144c1d112fa04fa140c49508f509a601180ba84c3106405d423d83de02ee05d892683c7071c2de86aa83b7076c13086ee8383119413b823c826f1c1c46d411b83c6032a063c655085621ca05dc0c7069602ea063c003122a0cfc489811b000e249406389110dba0f74494411b8006245419f86df123a0dd4476811b1232031c4888007124a0acc003892511da0394000891300062454063891107160ca4009860f11520a7430a8b410c9208943e185190cd2130a08dc0c71a9a2442066ca2510aa28dc1918d5d109e1c3a063c3490177000c48a40b784fe0a9a046c007052101e61bc836d00e7001c486898903ce008c0278a2f00f221c403f818902ce01cc0068659065501e60b186ed031201f4040809b078d013e0118a2f16c6031a023c2130511006e16185771582179200cc4a309fa126c2944011826212aa003c69104d21b7c0088349067e001c33d869107760064023801b11da353468383151232004c48f401b8cf61a441dd800700f213dc072833f002200640238737016e02ec0668b1f0f8e209414f878d17d61efc519808d00020d2400d8379000e1a4419f801107760064023807901ca1cdc05b80bb019a2c7c3eb86dd0692013a00dc2150046113417b852706fe026c2c686cb00360882066c203041a1b2c10a809b05ee0f0205dc6910776001c03c833f002200640238d070c8602ec03c83490e6e1b74027c04f140502ee0038691077601e400886fd04262cea03cc0b70d220eec0088349067e1cdc003867b0dba243c37e854906f201e447e86270112190c32c86610e1e278444c889f02ce229c42b8281183e1b34009837f026d022610a82f70d8a1b3424c809a80f319ec36e890f06f2033410a80070d220eec2a486fd016e0cfc0088019008e000439b84f507aa02243e688ab00f2190c17b811b0d9a147405d411b842a0bdc35e8b7b0d99033633d8349173102de33d8989016e1b746ea40b793120db439b833f000e1a441dd8019011a011c1a4838d126a1b740278980811b0eac187804880330cfc36e801906f625e200cc37b0d220eec003867b0dba006427b88e9011a280c00e80ec811b19ec36e801906921cdc027401986f6243a008c0b70692377c1a48011126e0f5433d88ef01ca001c27d833f125a0c3c39b83790dfa0dec6ff821519620db448888270c8623143e482f706461b3410186cb013500461a4833f125a001c33d8691011a006424c80110dbe1b7400986230775006636f8349067e24b433d88ef0e6e001c34883bb00321b74027837906f60db448882f9118902361a4833f125a19ec00386910a2e142c1dd80198dba188a008c627069219ec477873706ae0f8c36f86dd009e0de41b68215118a1b14361839b0cb20cb2003c3df0df2023433c8215000e189c23484df0d86197c32c8019065a033404a80111291006600384690652189c0468679042a0f7c2068019070503360468679042a0f7c00384df0c4e11a436186690c861be41b983ed013900461b6837b118a17f44884007811a19e410a86f9019a0f7c33d86df0236004436e86f3009e0dec48881ef06da231400382f9079a112c23a83910cb21b12008c11b070e033404686910cf21b7c1dd80e5042a0cfc00083df1a9a084c4b38b1f062a1efc05d81c11466229c37e8305118a0e6c0f983c106fe026c100820708ea2e04008411b819a1a4433c86df0776039419f80010df20fe419a84110236353410986f312ce0c5408683fd044a0a7208dc92d09e624da046c69104d20de437c80cd07be023408d862706e60f8c36f86dd009d046e046833f019a1bdc08d8967062a02da08dc33f06f20a2c37b808d042e033418587a5144a0c3c06686df0236039419146f78df20de46ef408d86f21a4436f83bb011a070637c80cd0dba0702046c329011a1b7437b89888bfb026c2fe43838d22000c012840d07051be6348834904d10dce1ef867b06e5033633d8da50d2219ec001802506921b7448783df09621be410a836d06f62314476844d03de1b341e680070136112c03e89e104fe033237cc67b0dba36c21b9c32906e50e0e1ef8329070505361c68705029919ee348862c8cf31a4413440b78dbe02da316c34b04d1188e45d893f11de188c4a444f389e61294316431581ca1e3c02082130629199e00989fe897f03ac4a240d98952036425f4147828e32da2e3c3db0cf115fe62485e31622177c32584010b8a199a071c3db01c62c42266c57f099905d643381748a4f171c29342f585ea149a181c3030a4d06be0d7852680a3014429340ef81de149a1e6c3cd0a4d03360668526851b0a3433d4467851a119a37bc28d1b8d) (ReplayFast.packedGroup 6 0x231c033899107aa092c10f8a8111ee039427c84f313321b7437a86f11346192400282410f9900160d580e507aa13e4324861b163e082c187847d06f6003c279824d000200146bc811b104e208c410875b10021c9405182bb0985001627c885b10ae200c412888108f21d4400281c70ff21e7c11b83f50bf21c942a941ab8c92207c48088530da216da051c553040e0e54051411b87da207c22a83f50fe60ff43a2822509a1027e32682170c362c7a033caa300ce0094000898d118e1c242a486490dfa1c3c1a68899114a227c45088a311ee28cc45387c91042215c40d884d01ca13dc1b68a99008a311c5598cb1070a035c2fa85d702ee34fc0e386210e3d019e10f83250dba027c08d80670b61046e36e8cde813f1b742fa406780ce0d841b282c702361b1c040836b013e063a08dc36702360e9a033c15f02c6059c178826b10da019c03f81ab013207b423580c086eb0204155419b806e23da0c4c3930145027e0f6809e81bb03740cd417382e61422041c173010505be0b9816e8177062405d418f831e02ea0c8c191017506360c680ba83db07b405d437387e202ea1b5c44b01750d9e24b80ba83bf077c05d407d80fa02ea0c2c1850175061e0c380ba80ff01fc05d40f381e602ea07bc0f7017507ae0f580ba83cf079c05d40f181e202ea040c08101750d5e2b680ba86ab15bc05d416782ce02ea0bdc17b017505f60be80ba8303060405d415f82be02ea0aec15d017505e60bc80ba82c7058c05d40cd842603321a7c213075d041e2698106868b1b541b340478566011a051c075014507d60fa8010862f025c2c941b38dca06ca10dc6350369053618b814c83b7086c0ed433584261a1a00ec4ed0039065e3748196862b353418a43318c2a1452114c6150aa103ae372822880bb129c25e401f803e0172026c0eb00990ade27b82b6833b0e540ce40b1816212fa184c30908510cb60038a448657195c1e4430b800e361a182c3bb073d0bde059834e85eb274400389ce85df239400388e085b72434003890a85af26ec00389b6835f25dc71a894683270bbc1d887b8807f27440f783d51646095a01ec03d007e17e4460403b807600fc12c415181da2c5430140bf817e1aea044c6b10d5a0542027c5490a76155402780ba80a3064c05d402386da0de401184091311008e27b8213049a000447289bb07fe1bf42a4836d06f20dec0fc85fb038a262410a80bb0c86191c32888491156008c17b8051011201143d981af03a6269435a42c98c2a242a046c4990d9101e609580790119093e48684f7007109261bd80bb0abe083605d836d01de0bd44c440ef86f602ec1b680ef131107be70280070c2e27420f4c561017505962af80ba82c309dc0f98388829727ec4a48a03121e25e4072820d111a341458f404f83d2013a039c00706f20dec1b680bb00e6030e0958352810b03a44fc406589361a32008c0c3092a0b6c35f83690186125416d8085000e1b8429586bf042e00441bb8b1f017626944bb40118766030c24a82db0e26190c00884690d7e085c3df87c5105228ac0328ae5000e18143058947060e093c53c82d70592117a032c3b30186125416d801108d21b8400389f9010a0924206852509fa28042ba8537111a088c4bb40118186125416d86bf00220192092c61b0f8e1f144128a2b01f21782015c9f1021a25b2008c3b30186125416d81ef0e26021437086bf0862001c00c84750d7200ac1e0853702ce05840b2815908e20ea4092835300221392042c0c30766125416d800703e21a0404284e709220fe418285a50e26190c0a5818d0a6e17cc23b86b70d620fec5008c1913a10c16061849505b6019435f411b88a6293a042c3b30186125416d81f10d7e10c425184c708ea14dc032802b831e00ac04240c3800e06d41d98007018618146c3811b060e0cac36289d108a21ecc30482848237001c6c380c3128e182c30b89d1065a0c12061c30b0236030c05d432d87660cc20e6c65707920774271411b87660fc46fe40c387660c2c32b86e1000e27e40e680c3128e0cac4e884f9068e0922061c60d049a139c1d986e1000e27e40c181f3018609241a98d4d09da0e644e88a01078211a408d40c38766195c389853b04261b8400389f901d22394095833d12ee2d043df87c70f8a28cc41287571456039c19680c313a10cb610983b307fe0cd20e6c3b30616195c370800713f203a4472836b13121c4c29d81cd042607143e687a5065a04ac19e8977061e2d040bf87c90d0e274419ac3af066311a4217825a865b1b8400389f901d20734126835506ee09fa0e6c6570766060c0f987130a761b8400389f913760eac308894712ee0a14540832b039a0c3c12489d102fe0f5411a8d0309890cae18385f08617001c6c383058a421eca161c2c312f10c0e178821d05450be632487c50f8628ac44f80b50d9e167216dc007036906ae10e81aa85870b6c4a4429f928e094600384be848b026c1b141bd806e23ba07cc6d50b961302032c377017500de31686dd037a000c000806505861bf4324859d1132227c450885f114e215c40d80370b82181c3388ddd1aa2025c61d854f158e1a8c2be80f9090a16f201bc1bd00ca0b0c37e800f0c92167444c8037069606f40018991133210dc2744037869a01941618649037a1bf42ce88a50f5a003c2a480030696)))) (q (q (ReplayFast.packedGroup 6 0x160c2a98b291891095e09c81050aa61d1c14484850b5e17b2062c201018a081a125c22f0b820c3c30a821316822e243df87c510be28ac1748695016908de4a4890f11d225e418a801d046d091e4bb8315121909062a580e90c162d041f4878f0f7e1f1c3e28041146620943ab8a2b01ce0d3a11bc0131405038e27b86070b822c7c3e387c50fae20945158385188e31240718c250ab9087e50b8007142907fe1a38a888337152c06f80d90c4903fe34880070dc20bd40db819b03f614ac4fc816101fd07ee315852b163d07d62a1853281e703cc13741ed80fe21c20f4c81b06610776500800713fd07360b387b2836f25dc0038974818302644f780c0836b171c26241b18152310c02841ad91ca28044bb801d13f106ae008837300de13f41b7866480db01f4054806d00a106a611e83c0834311ac1d64111940223944e8863107f216ec1fe81110c5d06464b68185867e27e20b7c16f067e1cac4a3416f9b3224b20b6c1ed0901041e104810682d7000c05941278c2a166c50a40b3800a2682049c1eb03be0e6c04c406782be019a048c63b09b1023633183748113059c054818f01360a6c1b1406b82ce02240f581e0802b125417d833b073607cc1c485ff17e2046c235806b00290076072801c80cb12540f8806481130e6c0b380a9005d007600e8cb68107085436d82a5055609e40c28187030201f403f809907822e1c11f406f86e61c4a030c2bf013207ac1e0403386ae0204028402f83c2057c04c402d854e0a9401680828053284c30989d0804f018424780c0802f00dc50b401585360302006cc3308410026004806f06d2197a004c00d0012024c0b581e080130044014800907ee1414037865f001a1c4429c837702cd002e037865f005200241fb800d087a0cf41b4826d12ca05b436c812707320ce2004c00d08621b840148731085e0ff41fd8465002a00241a381dd03f6091c00583eb011202340d8845f01060da41544009802a00a421783fd004e098c3708007002200a42178731001a10c41fd806f0d62005c28783fd087a197c36c8711002a009c18384211b7e00bc01980090352139429b83650c1a0642037c029085e0034398808d03621c4c29a81e10c19009e0038352802b00a421783fb08ca0ff400684310e62001c3708011067a005435f87130d661ac400b850f066e0c3427281ad01320ddc0f54017883a364c2124015801a07a429a82230c190036014842f0e62005c0068009004e148c00a848d0cba158c04687130356119422c842100de0cf412383fc804f005c3708029085e1cc4048846f0ac604b432b832b011a009c0fa828d0429024600b800d005210bc26780b30029005e0148731085e02440d084cf02de005a0d0c42f03fe11bc1958563002d0246014842f07f600a4217873108ba005c246865d011a1b1410a83fd03fe021622f8368801b1b84014842f010a068404884cf001a02ce014848d085e1cc40594091885e1cc40488499091a003422e8657065607d435e82c5050e0852048c42f00221cc4003825b001a19741f081ab0d8a1aec048846f067a143c20e41a180521cc421784d7001a05be24680b38cba05bc362837704290216003887080531b8401481a1010a10c40038731002227e44a3862b060e066c0d581b1093e03a458983770166209c15587c90881066e008800713f213d41ea8125068e14aa092c65f042e190c0928b1e810b068401481ef000e0044398819b036202144fc84f51a9a0cd40da890c810b1cc40cd81b1000e02120d8c1e90e25066e32f819b01a6001c4fc852b01d2079c0f4818d02ce0da20cdc6430022001c4fc83d509ea353430d81b1121902fe0b3822280531a4417a87310336195c008843308ba02fc3028285000e26ec47289f9128e35340b0821306ba24343d287fd00522c3441381b58f9206c65a08a548053004427a83d50cae117414287310d220eac07480db067a01240e683ed176a102c23b86c105a6032c12b8195005106ae22b8b0483431a4417a419b8d220bd400389f9000e1ecc1ea80110e6219740b78b1501d2209c41187c91456066c35f821506de118436282ab0c0a080c3f7419b8e6219741bb816f86aa1c4a0b0c53b0e25046e1b2853709fa02cc3578303058102b624a824d036a18441a3871308ce05841af40a980fa063a051c57502021402033c18f052a0d8a025c27f087a1bb41af81b102dd007e324870f0b920b8c1b6860706f2170435084850b42168c025878510a636cc2ed8321003e04fa025c6070d4617040008a3310be071c6cf82eb04661ee43d78d410ae1009633888991142217c453881b0af630ec056854e800b001436f839e804306dc27040058336009400286491545001655180051262009438480e5042618544c688c701460f6c1ec8021133213b40258d7b06460db436986d70626263c2fa80b50f62214c42d8857104a22041b885e90cde350a025c4ed1a9a0394109861500021efc3e387c5105220945158371183e02d42c280a905d9008605183cf000a24c46a68991004a0acc19480e5042618540338c1f016a10dc1fb86d708460ff4191804b0041019e0028931004a084c1598d4d13220394000885300ce2172051c0051262009430a8213056635344c880e5000230c46ae84ed10a621744cc80678f920c8c36988a706520682002c025131a) (q (ReplayFast.packedGroup 6 0x5840d6802d0262144407f8b7904060aac230817301061eca016c00301661cc400686bf0cbe0bec0d3830905fe123405e800d02e600b421e8062817b1cc435f865f05f628fc0ed80830d0618fc10e8099054e08fc08f815d030e034202ec5c107aa0004304867108fe349c1e280410682191432587050d0a04d411988ab1452215418e805d025102d600181ff016500fe22281ba801b0de401f86df007e02f400680b512760322065c5a513f502f61bc80bc819300dc12940bd816a000c059803f0692252205ac6dd007d003601f800d16e5027e22d82d0807f0de47178379007d0246374858916bd00fe00689d113f2024404f8a171a9a094c1bb800d13a2032c0fe8003016607c452a800d13a2032c0fe8373000602cc1e5885d0f920bf4348824d0c620b7c107864d1682034c01f8051044a0bdc06483fc8123000c059894713f200344e880cb042e105c42e87c90121027e04f800d13a227e4065864d103e21743d682df0b82214c42f814f0d2200a442b88810ce21a9420280bc813f032c4fc864d001a274440f8947000602cc42e87c9042e02461a381fa801b0ddc006408587ee05c403ac4f70392152c06f8785103a211c09f84c51b2e0ada006c3791c5e000c059800d047a01d436e89fb0652000c05983490716021401b833f0026052c33f8236810b032c4a482df000602cc326833f058501d60068a1700ea032c348800301660bf4037846706e608f40488085013e25dc1b480cb0d220bf40378467047a0e64111826d035233340af82bd03561b6434584270b21027e1268bf2810b032c348800301660bf40d083ad0872199431e80848123032c30a82df041e23944dd8003016619343388c1f19aa214c42e885712ee217c3e487ad11020cf40758da70d4a243411684771af61a3c64384a309fa1d142458591032a159203ac0030166285c00682fd00de27e40658691128e18ac10b8a81121a14ac0fd87bf0f8e1f14519878d145637742228075140213b470c810d081e062203ac4d9012230140dd400d9c5e003202dc0870b6500361ff805b001a03e4327800d0196016c10b80010c9a13dc072809f0282090c61883c307b2045c19186d30dae02d4429885d10b6215c453875b104a220401a8beb00ea311c69f82288283016c006809f07fe03e400180b304de0a1a04fc0e509ee085c065864d064a2c7c04f87bf0f8e1f141e18a33114e1e344128a2b103600f40a040f9819604ac10b8003016619344dd88e513f214ac27b80f9028a0b7c61883db07b205ec4bb8117064635ec1b486d706260e641b080b502aa214c42b8531110230fc2f44117842e19343e387c5104a1d5c515881b188e045c10482290b0a0ae41df417b89ee30c41ed8001061e2d045c487bf0f8e1f14115822714661e344128a2b04b6070c2ac414593f213dc095852b11ca26ec06582170c9a18ac0fd87bf0f8e1f1451988a70f1a2094515881b0283311c2ee8289038e161436785b281f323944dd8217019619c412180e30c550036001805b0196003430a80b301430d246ef400d8196181c30a86050256085c1ff80030c9a26ec47289f90a5618ac0fd894701fa13dc3df87c70f8a1f0c5008a33114e1e34412884d1456206c1fb838501f205c42f083cf07b602840a081450d4e11dc2cf800c814313dc00080a102f61a5c242871d0e461c041c9839503c905ee27b8c470d4e16b433a866d03a217ba0a2c6690e3606e427541418afa13dc16a82e10d322fb40fa85e704e218e2050c2e10d3e1a642d681c308c5016e12980cb000602cc0bd83ff037a08d40d780371376239450b89f9014228040578a55094a15e406582df042e0c3c0c5814101b6051452682050e8a1fcc3af83f300b60b943aa82dc828b12942bc87a30f4a1eac414819f10aa213414c840101550506187821716822e243df87c70f8a08ac414884d0eae0b7414c40a187ee143400180b3006e079c19e897706d20c3c4fc88e51376085c0a0828f0a7628fc319814502a607a4080817f030600bc050829110a6216c5198825040e127425642918196193460a85e30d9e0f3c1ec831f083e2fb423b829106610516286814509c107a6187850d03ce032c32681530202060c01780a103d218a4429885d14661f241038b4108fa036c25641e9879e12e420f8b4108ee07a43e2428f8a1a0fdc0c6815f02ce187a0a0c3f7028108d606580030166090c13141bd8c2a06be0de894682f709340018263016505c64538a33059a028c567415b8ae617a43c9815b0ee1049624982950085032e1bb837901961b7410f40cb824a06dc0018171043e284c1b4839906c2032c0bd41259c5e04940bac30513f1049610f86dd024a0c940018171049a085c50987310012091c0f38369046a0dfc5c681af051e05d211ac3c106c2032e0af80ca824b04941bc821e824b0944315830f000605c425f829f060e184410b82d700221cc400483470dc20b6c07f89f90a5607ec27b87bf14660da40bd809b046a0c241ed812482f71cc41e0836102f6059c1858712852b059429b818c851b04fc09c8055021a04142b384ae850f0d24496417982f20d8a142c0f710e109e63248615042621f4444887f14661f240b4803d0a9a011a137c33f0c2105a651b8855088502ee18082bf05e6057c0b481ed0175098e0ff8a8b11dd096e5f58385188e) (ReplayFast.packedGroup 6 0x39400a823d064a00641c583491bbe35345a083150f7e20a436e89d3046e0ca4009853b098e101c5014019801a017c00180b3061e0c941298015047a285c00882fd06e601bc1c484490cc60dfc0448bf113120ea43828095059e0b2c1a980190142280421f84a506b1028624582808033128400c408d803a199a00ac37b000602cc006860d002a00a4042c33f051500a650b897705fa1a6c1cc826d03e60f0434e82970876106a00ac2530c1a037c00a824d064a0d4c00381270dba0c9406f8b410f7e28cc01e87c514561f1c3c6831504263534126821f137e274c11b80130a8a280c2c284ed1c3231dc2c44015800602cc01480a10c56003400180b304a6251c4728a1708920bec00882fd092a02b400a83b701360e744e8811b09e60d6c30e8a008053000c05980a1142e0044308800d00be000c0598253128e285c17d841b073614ec21d81ad04fe0f94320820304be099c1f781fb03761f1c3e289d1005230aa025c04b06be36341da83e4810717a43a2866b187e0b9c2c4405f80be05aa036cc0507f9017e006805f07a207c4046826101ea02140918e2e80bf023411e800d04c2017c1498e2f06da262404282690dbe01d202fc00d011a098411e805f0106027419f8a13042a0f041cc815908ea01b427e409d87161802041c083049a029a02fc08d1c5e0db44c480bd00bd0106338885310ae0274453888100822eda05ec00d07321a7411e82610dbe02f401981cd031902f600683990dce01d202fce2f01060db44c4808d049a003406480d301ee04ec07880bd00be21ba064c23d04c202141c08352817b020c1ee86fd061e0c7c3248691042600040f78709049a12c45a087bf0f8a1f0c51988a706321d5c515889f1892082438782310aae14bc5af871d029219a42fc822508061b7c31840a78dbe0d4a051c2e70905021613480848107020c712408d86f638ba042c0510992063403f816304c9020e0018e2f016600341bd836d04c208f44c4834904d201d40c6805102c607b203ac0f1050901ae13b851f0746033c1b1406396f2008601084da80bb00343808705042100e605a802d0dfa00e414f8933117624f447786490b3a13dc07280011132229445085fb196209d4453875b1036086410585d707b2129c2548035051217a44de866b056230fa01cc00301660d2401c405589f611fc309830f0002192437e800d0b8219c469d8025199e21f4444887f0e1e0b8c2be885f11161d6c42a85990af636cc190828c807300b437e80b513f218ac48685490dd213dc02a86490b3a226445188a7109a01144fc890d0c921674451884d156613dc2a4889f1042035c450881b10ae226451988e5137614ac1878385188e00e40e3817680ab02d4486862b13f223944dd802d0a5601741ea805480bb00b44fc8549016a243427b862b061e05fc47289bb06da1bf41bd852b0dd232c46ff86470ca2207441387c9021207ec10585cf18be056a02ac54909ee0c3c0bf86e90dfa015410585d90ba216746aa8899114a227c3e68787109222ac18d81091042029c223874503a2156c2c483a480ab13dc37485490dfa17ec0e286470b9a1f34455805507260e9202ac54909ee0c3c0bf86e90dfa0f6401f820b0bb2167444c888b0636194a01fc4f70a921bf40fc81c50f0e2124455803503a500e627b8039196237fc2ea83328073175c2e985fa805b313400180b30692000c059800d05f602d44dd88e513f218ac50b890d09ee00b400484bf00720f5430980b901ca0c3c01f853b0a7a151c02e8055131201ac101807506fa19b4031406b811a0f940354075801a043c1be864500c71f742dc405588fe1ba46298135059a34fc2cc8055027e1e2c20a405d81ca22cc45587c9145221542df8d78807f03f4072847f0c260f5427b86e9001a2c3465c881d104e208c41080551466229c08488011036212c0f1840b0d26162a01cc9d1088a000c0598009097e27e405a890d09ee18ac47289bb01ca0c3c07e8a0107ee00fc2a5808500ea05fc02e820b00720e14031866d033500e60e4882710421d6c4258039027e11cc08281d480c71ba4453867304160c3c27b854b02fe03940068c0d070a03645a2858f0daa066c223871f0eee1ec41c9827280bb152c0e480e509ee07143c388490072028c2d4403f8c5602d448689f9000602cc00484bf11ca26ec07e8a01088a017401f898880bb18ac05a890d13f223944dd80fd14020fdc382838d09b900fe00682fb017a097c01f402d93f202d448684f7142e18ac47289bb0006003401684bf0ce2018c23f80b90682191407280830b721f741be838d00b9020e338847f0682191432583d50c0e170427b86e9098a32e440e882700aa217c45381090af619cc2c34063942e00b425f8671001a000c05980b5121a18ac4fc88e513760bec031854b01be072430384f7061e038c0bf820b0191018e338890d09ee003450b862b11ca26ec072830f01c6080c10c820b011a018c04189888193152c0648c0d098a311c2c785c710d2217c3ad87d510fa0372064c6070b82207441388231042217c3ad881b109615ec12b40638ce2181c2e086e90e0a04d403188ab115e151c3cb880f068902f6046808387ca28fc035c06b0f65018e33886070b821ba43828135115622bc5148797101e06d2016c00d000602cc05a890d0c220bec32f86bf0e62))) (q (q (ReplayFast.packedGroup 6 0x1efc3e387c514661e3451581710b1a312420781e4801f243400180b3067a003400780e90022152c2588005005a084c47289bb142e000c059897704822d0400487bf0f8e1f14509819f0eb220944268a2b103618540738c49056a005438185810eca006404381bf033a01da00cc7030c2a00442f3848717a6072c35487150b5500560028a17002212c4016800f137603a44bb8b410f7e1f1c4128003016609040048a130c2a152c3e28a2b056a084c62488e5003227440768a0107ee24340a8884d033e229c00a858500b600446288bd303962e842d54015802214b4010400f921a000c0598a55121a12c400180b303ce00340008011000a00b41098a17061e003c50982150d7e00243988a3f0b82182c11783c10c660dfc0a18b8d0f9a1f4442a8757101e307c2ef87411ae20f640528192801f0034187890d0962000c05981e700220014016821311ca26ec30a8019002a14ec00d89891966003c51288551682036c23e8400801f22ac00782cc803709a40798084802b00442588005005a26ec472800d003218541878213142e000c0598015015e280400d8a2510aa11f45a080db170a12e46ae85df0c961b3c2e282ed0e8e1d142bb87750fb61df41be82cd02ae22cc08a85f68037274448681e7001a2184455810b0232003c166898904d203cc4388085017601fc51f865b016d0066008835d0cfa047200ac30f02fe00442588005005a1854000821311ca26ec0018015145221540e2849d0afe2e141ec80190e06017200cc00500060044006831f0f2e171417687470aee1f6c3ba837d059a055c458884d03b10056187817f002212c4002802d0c2a000447289bb00061f343d2884911560d3c283800f18c616a4055805d032e0c7c0eb400f93a2243400885750af2280430180a0800b000c00886fd0a92006400a80050002084c00784f7056603946a681f90bf6071416b82ef003a191c3e688ab007e2b042bb857100360cfc0db401b8b1208ac100400f8032005410980070022152437e801b05b60b24007864906a223f42ce8169079e226444f887f10ae354421b84e9120a142c28d83f70cd210d420e401b806e00560b58015121a00640088029064a0acc5098023003500a600c824d00e6006400a890d00220acc50940238032182c0f786050d22005448684b1002214ac011401d80221bf43288c1680371a440088015121a13dc47289bb0032152437e84b1000600041b682130a56353461881f90bf607144e883d907b6173432387870f4a22ac01f803500362b04651855d0af230942178022802b006400180151341006625880390021005609580110a921bf4384800313762394109800106f601e45098e2705f218541a88199067a16740b483d907b621344bb889f163e21fc455885701b612e410485070105004602f801113f2193c008805f13f2000c0598015069224f200ac05f002227e4182800700f61bf400a8903001a000400180b3071626a446882130c2a0db44c4837b00620cfc0c8853b061e0f7405383510e1e05a406a80e1079e227c3e6882b0f4a21fc42b82090bba10b43a286d50ff200644e380a309fd0066000838b07fe0ca425a83f313e200ac056802909a9005602f8011002700dc4fc4011802200dc0094011801a004c0008003016607c400c833d12ee00541098011003a285c37e804f00920f9c04e83511c4e18541ee80a707aa05a406989d10f9a1e940428a8306d60d9c244832f0f66089413f826b01760ee41b1815f0302027c0604049801a000c059801303e20064008801d142e0054126833d009201cc5094049803200340098003016607c4008801d142e013c37e8015042600043248615014e0d440b480d307aa22ac04289d106ce2a0c13580bb07820dfc04d8b5f005315d40b6401d85fa0dcc0378089089100461bd8015001a004c00180b300320cf44bb80e916821f145158213049a285c0088689024e092c624801d087609fc025401d800602cc17e80110f8a28ac3df8a33001a084c126833d12ee07c420d86430892178c104852d00ca044454181a1098e14dc0f040198026000c0598a551312379c0068003016618344c48015049a004c0f8801105fa0dcc03784490cb6019450084a5029a006454181a1098e14dc229818d031e0afc04c80f30542360c1e040198c620e841fc806c802b02d4009c05f000602cc0068015003202541c5833f069200a4018853b003a084c009804911e60394053401380be000c00c809501660e2c0068015067e0d2401480310a760074003801305de0b6c058804d0119004e187821300021bf43248351014e0f7438783d907b60f5407280db097212dc44c88fd116a222c009843705da1334482401d801a001c37e892d04a2234c47788bb01ca0074387893f113e208442b8255126e004c2e08503004900c611e8067076a026c03e80a9036201441ad80310545019e11e8067035102b61cd802e814f1bf4324870f114a227c3e4885708da0c8a033c067057d02861fb84da812b0064384805f0dc50216028818d00fe058c0b3826b10e100a64c4836d0033000c059801504a60064042800d000602cc0728001047a26ec3158a17005209341098d4d00220bf4037898902de049c3218449062202841918a010f7e1f1c3e284a509da20a44128a2b031604dc41e8c1f020d006612980030166) (ReplayFast.packedGroup 6 0x4400e866d1892374c42b859702050076005800f0012004400a836d0d2200042a6853f0dfa0c941d585730fbe007400f8b5f15820e5c04581c300420cfc4e840218426004430c88fa803f00442a6853f0aba1fd4005800f0012084c2bc83f5067e004447289d1157e09f200ec9890732003400080110dfa0c9409583ab0dbe09242898493140201ac2bc8e1b15820e5c0ca8060802b003c006800b0426002400b80110a9a14fc37e832507560bbc386836d13120e6400e85c30bba214c42e88a70eb61eb400a82f500b2097412c82af044a0ce40808283027a070c0474015800200546e986690dbe00341cc869d1426092425d832d0f6601d40098032803b0bbc10980010ae615ac2ae87810fea007411c88b311561f2442a82090bba10b45d5401d802215e42be85970b3200541fa82f500b2104c40287c90eb635ec64c40178a76003c001800d0c2a05d436f8a13002e10240914017800618540ba81ef001a284c124832d0f66073c0408cf2802b000c0ba80110aea15e402181dc801f002c30880110dbe00e2005c009001638bc004800b16160034004800b001e00041d58015002e094425f812304d201d400e81df03d6004c04c809b065a09dc0b38362803b0854042801b0cb209fc153807d0302091200bc5c10c0e005c01e8cd9012d005e33886070c92170400886fd0006003402a80250e1e007c43e888910fe217c453875b10aa369c2a78c3b1b660c9c2ca8599064204e200ac009001a002c007801504a212fc14f8123042a102411d8075002e006e042803302ca1eca00ac0090016003c36f89470246003417d80110d22144c11d8075012600240068011010a0f0400a821b1401005647280110a7605942da849313a1003e004800b0dbe003a009c1df03d60afc04d809904ee05e4153400f80120934061400b80060044468896d13f605d401c86e90dfa19241098615061e09e418f8343001614fc2a6800f008e07dc5a08d7b0f9a1e9445580830b1a12b4113812f0e81003e00887bf0f8a229c51585b3189215c2005c6fd061e0c7c30a82130c921ba4053870f02d20354070889f0f9a1e9442b858d095a08240a44009802a0cf400c80090026002c0048013006e003c010801b068e251a00dc00d03ce03d40198037049a0f741068a1306da059410a89890f660cb413f826b054a1bac03f82208027000c4b689fb000600440ba83dd007100260048013067a002a009c0030026240a004c00900331b8438480030195005e0ef81eb0132026c0e0400984c60024472803711690026006800300420c3c00786fd042600441b68989001200540f380190036185c2738017006e03d40778a010066018c29d8165025a10241358a131c4e144c05d80a706a203341e083d70f9a0dfc06240158006005200dc00d06da262400181e70032006c0ba803701ea03bc509803302ca007200dc1e70dfa084c00680110c2a192423f801b002e00dc07a80ef006614ec0b2835102d2226c3d983d3115615dc2be863318a100660f380030022004c01b80f513a2049450040098006003c008802106da2624265800909ce13bc00a800d0022079c00b8019006e03d41ab816513a21ecc204826b04fe144c05d81a50782054c034809a804325dc01b88f28013003c006836d1312002416d8017003200dc1ab81651426007620487b28013004418785790dfa000430a80090c920c7c23f889b199e14fc2a6866d0ae2006c04885870b1222cc45881130faa20c450c401b8c2a0044173834300ae22243d68a4c8033003400b80370419005e001834b13f1002630a830f00061bf4324831f00120056481800b8dbe2432004c009006e2742004c6fd001a0c3c00083ab0006004453e803713f20834066853b109222ac14e40058f36159402982e70241000e0028009000e18dc00180b300120cfc005400f802e243a005c00900161b7400884f709620014016861518620f6c1ec83c31a9a03941098001000623a44bc89d31a0e0c54187817b1682280c16c82e70029002e00486dd0012001401b890e8013003c00580df002207242a584f7025626ec0028a17096200b400180b3028e006450980090b821b9430582131a9a30c40e283d910c21e1c424824f17d60adc2a085a9034617ac33b831680330044007800b017227442588005005a072406f854b028e280427b812b11ca26ec10981c510c21e1c424824f056e16a4080857503661402005c011001e13dc095800d0962000c0598005142e26ec0168019042614ac6a689d10036262418883230f8e1f144128a2b003a0e146238a130d7e002c51f8c1f0c66031a00ec00f002212c4002802d001a000c059801909ee04ac29582131a9a274400d898906220c8c3e3878d17d600043df88a7187a209430a8c31003a0f64259853b0a7a37ec0ef81eb01320ab409b8582803b00442588005005a185400c800f09ee04ac00180b3001a0004109852b1a9a30c40e289d107b21e1c4558beb003626241888c3d071e0c8c3e387c5104a28ac6238c490b05006e34d826904460e6405f816302be00bc34e8871057e01f40f580270f650066007812b0962000c0598005142e004401680191426091c0044019802212c4002802d0c2a003c4bb86e909ee04ac47289bb0006084c2958d4d048e341c187817b18622d044e88a0105b20b9c1ec83db002b)) (q (ReplayFast.packedGroup 3 0x1b9437e800311a205d43248d5106da01c2002c00f0002182c37286fd00160c941d580050c9235441b68040800b002c1b680068003002c00b8015001e004437e800b064a00241d5800104260db400386490c2a0664053870f02d2213406a80e1113e1e9443f88ab10ae00ec5db82090cea1d1454a800504b204cc02240079312003400980fb000e09241964013801a0e6434e86df0026284c00d821500ea09ec1b1817d054d005600580110012005c00a84fb09e21b7c008800d13a209242498a00802f000c0c24015802e00442a6800f0012084c00a801d116622ac3e487ad0076011a00ec0150c92003c1098001002e) (ReplayFast.packedGroup 1 0x3000a00044fc837b0c9d0016717837b000305ac00089bb00061b7c4d440018032000c0008e2f13f5000600583250756003c00080050c16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294978 : (runProg 6 (evenMask 217) (s2294978,get4 s2294978 0) p2294978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h30 h50 h60 h63 h64 h92 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4144 u60 60),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1819,(R Z2645 u123 123)⟩,⟨⟨Z293,Z3828,Z293,Z293⟩,Z1060,Z2029,Z2833⟩,⟨⟨Z493,Z3950,Z493,Z493⟩,Z1222,Z2252,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z687,Z4057,Z687,Z687⟩,(R u63 Z1557 63),(R u63 Z2401 63),Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z914 u90 90) u114 114),Z1867,Z2681⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,Z1121,Z2060,(R Z2880 u64 64)⟩,⟨⟨Z535,Z3973,Z535,Z535⟩,(R u30 (R u26 Z1305 26) 30),Z2268,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u7 Z722 7),(R Z4076 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1585,Z2446,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z956,Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z386,Z3905,Z386,Z386⟩,(R u71 Z1163 71),(R Z2141 u58 58),Z2909⟩,⟨⟨(R u92 Z575 92),Z3992,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 Z1428 92),Z2333,Z3317⟩,⟨⟨Z764,Z4100,Z764,Z764⟩,(R Z1656 u94 94),(R u57 (R u50 Z2490 50) 57),Z3564⟩⟩,⟨⟨⟨Z180,Z3786,Z180,Z180⟩,(R u92 Z1001 92),(R u101 Z1940 101),Z2795⟩,⟨⟨(R u26 Z454 26),Z3931,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1198,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z629,Z4035,Z629,Z629⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2365,Z3353⟩,⟨⟨Z788,Z4122,Z788,Z788⟩,Z1751,(R (R u50 Z2566 50) u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z868 50),(R Z4150 u60 60),(R u50 Z868 50),(R u50 Z868 50)⟩,Z1837,(R u50 Z2650 50)⟩,⟨⟨(R u7 Z305 7),Z3832,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),Z2034,(R Z2853 u127 127)⟩,⟨⟨Z499,Z3955,Z499,Z499⟩,Z1227,Z2256,Z3158⟩,⟨⟨(R Z699 u94 94),(R Z4062 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u63 Z1562 63),Z2415,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R u37 Z1875 37),Z2691⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1127 u94 94),(R u57 Z2074 57),(R Z2884 u64 64)⟩,⟨⟨Z545,Z3978,Z545,Z545⟩,(R Z1362 u28 28),Z2273,Z3301⟩,⟨⟨(R u71 Z736 71),Z4085,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1605 u127 127),(R Z2458 u64 64),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u37 Z1910 37),(R u50 Z2764 50)⟩,⟨⟨Z410,Z3910,Z410,Z410⟩,(R u71 Z1171 71),(R Z2165 u105 105),(R u57 Z2920 57)⟩,⟨⟨(R u92 Z586 92),Z3997,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 Z1438 92),Z2341,Z3322⟩,⟨⟨Z771,Z4106,Z771,Z771⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨Z185,Z3792,Z185,Z185⟩,(R u92 Z1013 92),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨(R u26 Z459 26),Z3935,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1202,Z2224,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z637,Z4039,Z637,Z637⟩,(R u30 (R u26 Z1505 26) 30),Z2370,Z3382⟩,⟨⟨Z797,(R Z4126 u60 60),Z797,Z797⟩,(R Z1762 u114 114),Z2613,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z878 26),Z4160,(R u26 Z878 26),(R u26 Z878 26)⟩,Z1842,Z2657⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1099,Z2051,Z2859⟩,⟨⟨Z509,Z3960,Z509,Z509⟩,(R u57 (R u26 Z1242 26) 57),Z2260,(R u122 Z3201 122)⟩,⟨⟨(R Z703 u94 94),Z4067,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u63 Z1569 63),(R Z2434 u127 127),Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R u101 Z1891 101),(R Z2699 u114 114)⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1137 7),Z2117,Z2888⟩,⟨⟨Z553,Z3984,Z553,Z553⟩,(R Z1366 u28 28),Z2299,Z3305⟩,⟨⟨(R u71 Z745 71),Z4090,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1620 30),Z2465,Z3521⟩⟩,⟨⟨⟨Z157,Z3764,Z157,Z157⟩,Z976,(R u101 Z1932 101),(R u50 Z2770 50)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3921,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1177,Z2194,(R u57 Z2924 57)⟩,⟨⟨(R u92 Z592 92),Z4008,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u92 (R Z1442 u90 90) 92),Z2345,Z3327⟩,⟨⟨Z776,(R Z4111 u60 60),Z776,Z776⟩,Z1723,(R u50 Z2551 50),Z3577⟩⟩,⟨⟨⟨Z190,Z3811,Z190,Z190⟩,Z1030,(R u101 (R u71 Z1997 71) 101),(R u63 Z2811 63)⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,Z1209,Z2230,(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨(R Z651 u69 69),Z4043,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 (R u26 Z1512 26) 30),Z2376,Z3388⟩,⟨⟨Z803,Z4132,Z803,Z803⟩,Z1787,Z2619,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 (R u26 Z884 26) 50),Z1851,Z2666⟩,⟨⟨(R u71 Z327 71),Z3873,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1109,Z2056,Z2866⟩,⟨⟨Z523,Z3968,Z523,Z523⟩,(R u57 Z1250 57),Z2264,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z713 7),Z4071,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1580,Z2439,Z3469⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,Z943,(R u101 Z1898 101),Z2722⟩,⟨⟨(R u71 Z367 71),Z3898,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),Z2132,Z2901⟩,⟨⟨(R Z569 u28 28),Z3988,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3309⟩,⟨⟨(R u71 Z751 71),Z4096,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u92 Z1639 92),Z2484,Z3546⟩⟩,⟨⟨⟨Z161,Z3780,Z161,Z161⟩,(R Z994 u28 28),(R u101 Z1936 101),Z2783⟩,⟨⟨Z447,Z3925,Z447,Z447⟩,Z1189,Z2214,(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),Z4013,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1473,Z2353,Z3337⟩,⟨⟨Z780,Z4116,Z780,Z780⟩,(R u50 Z1729 50),(R u50 Z2560 50),Z3599⟩⟩,⟨⟨⟨Z284,Z3823,Z284,Z284⟩,Z1053,Z2022,Z2819⟩,⟨⟨(R Z487 u90 90),Z3946,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1217,Z2238,(R u92 Z3097 92)⟩,⟨⟨Z680,Z4048,Z680,Z680⟩,(R u30 (R u26 Z1518 26) 30),(R u63 Z2388 63),Z3410⟩,⟨⟨(R u1 Z814 1),(R Z4137 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1813,(R (R Z2641 u113 113) u123 123),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z4145,Z864,Z864⟩,Z1822,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z295 u69 69),Z3829,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1064,Z2030,Z2836⟩,⟨⟨Z494,Z3951,Z494,Z494⟩,Z1223,Z2253,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z691,Z4058,Z691,Z691⟩,Z1558,Z2404,Z3430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z916 u90 90) u114 114),Z1868,Z2682⟩,⟨⟨(R u7 Z339 7),Z3878,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u94 94),Z2061,(R Z2881 u64 64)⟩,⟨⟨Z538,Z3975,Z538,Z538⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2269,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4077,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1590,Z2450,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u37 Z1906 37),Z2753⟩,⟨⟨Z387,Z3906,Z387,Z387⟩,(R u71 Z1165 71),(R Z2142 u58 58),Z2910⟩,⟨⟨(R u92 Z578 92),Z3994,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 Z1429 92),Z2335,Z3318⟩,⟨⟨Z765,Z4103,Z765,Z765⟩,(R u37 (R u1 Z1666 1) 37),(R u57 (R u50 Z2493 50) 57),Z3566⟩⟩,⟨⟨⟨Z181,Z3787,Z181,Z181⟩,(R u92 Z1004 92),Z1957,Z2799⟩,⟨⟨Z455,Z3932,Z455,Z455⟩,Z1199,(R Z2221 u123 123),(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨Z631,Z4036,Z631,Z631⟩,(R (R Z1497 u94 94) u125 125),Z2366,Z3359⟩,⟨⟨Z794,Z4123,Z794,Z794⟩,Z1753,(R (R u50 Z2567 50) u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 (R u26 Z873 26) 50),Z4151,(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,Z1839,(R u50 Z2651 50)⟩,⟨⟨(R u7 Z311 7),Z3833,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1075 u69 69),Z2048,(R Z2856 u127 127)⟩,⟨⟨Z500,Z3956,Z500,Z500⟩,Z1228,Z2257,(R u30 Z3167 30)⟩,⟨⟨Z700,Z4063,Z700,Z700⟩,(R u63 Z1563 63),Z2421,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,(R u37 (R Z1888 u5 5) 37),Z2692⟩,⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1128 u94 94),(R u57 Z2076 57),(R Z2885 u64 64)⟩,⟨⟨Z546,Z3980,Z546,Z546⟩,(R Z1363 u28 28),Z2275,Z3302⟩,⟨⟨(R u71 Z739 71),Z4086,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1606,(R Z2459 u64 64),Z3514⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,Z969,(R u37 Z1911 37),(R u50 Z2765 50)⟩,⟨⟨(R u65 Z415 65),Z3916,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),Z2170,(R u57 Z2921 57)⟩,⟨⟨(R u92 Z588 92),Z4000,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1439 92),Z2342,Z3323⟩,⟨⟨Z773,Z4107,Z773,Z773⟩,(R u101 (R u65 Z1692 65) 101),(R u50 Z2544 50),Z3572⟩⟩,⟨⟨⟨Z186,Z3801,Z186,Z186⟩,(R u92 Z1014 92),(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨(R u26 Z460 26),Z3936,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1203,Z2225,(R u57 Z3013 57)⟩,⟨⟨Z641,Z4040,Z641,Z641⟩,(R u30 (R u26 Z1506 26) 30),Z2371,Z3384⟩,⟨⟨Z798,(R Z4127 u60 60),Z798,Z798⟩,(R Z1763 u114 114),Z2615,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z4162 u60 60),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,Z1843,(R u50 Z2659 50)⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,Z2053,Z2862⟩,⟨⟨Z512,Z3963,Z512,Z512⟩,(R u57 (R u26 Z1244 26) 57),Z2261,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R Z704 u94 94),Z4068,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u63 Z1571 63),Z2435,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R u101 Z1892 101),Z2700⟩,⟨⟨(R u71 Z364 71),Z3886,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),Z2122,Z2889⟩,⟨⟨Z561,Z3985,Z561,Z561⟩,(R u92 Z1372 92),(R u101 Z2304 101),Z3306⟩,⟨⟨(R u71 Z746 71),Z4093,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1631 u28 28) u64 64),Z2475,Z3524⟩⟩,⟨⟨⟨Z158,Z3775,Z158,Z158⟩,Z989,(R u101 Z1933 101),(R u50 Z2771 50)⟩,⟨⟨Z440,Z3922,Z440,Z440⟩,Z1182,Z2195,(R u57 Z2925 57)⟩,⟨⟨Z594,Z4009,Z594,Z594⟩,(R u92 (R Z1444 u90 90) 92),Z2346,Z3328⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,(R u50 Z1724 50),(R u50 Z2553 50),Z3578⟩⟩,⟨⟨⟨Z192,Z3816,Z192,Z192⟩,(R Z1044 u5 5),(R u101 (R u71 Z1999 71) 101),Z2813⟩,⟨⟨Z477,Z3943,Z477,Z477⟩,Z1210,Z2232,(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨Z652,Z4045,Z652,Z652⟩,(R u30 (R u26 Z1513 26) 30),Z2377,Z3390⟩,⟨⟨Z804,Z4133,Z804,Z804⟩,Z1788,Z2620,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3703,Z35,Z35⟩,Z891,Z1852,Z2678⟩,⟨⟨(R u71 Z328 71),Z3874,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1112,Z2057,Z2869⟩,⟨⟨Z526,Z3970,Z526,Z526⟩,(R u57 Z1251 57),Z2265,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z714 7),Z4072,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1581,Z2440,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3743,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,(R u101 Z1899 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z3899,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),Z2135,Z2906⟩,⟨⟨(R Z570 u28 28),Z3989,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1425 92),Z2329,Z3310⟩,⟨⟨Z758,(R Z4097 u60 60),Z758,Z758⟩,Z1642,Z2485,Z3550⟩⟩,⟨⟨⟨Z163,Z3782,Z163,Z163⟩,(R Z995 u28 28),(R u101 Z1937 101),Z2788⟩,⟨⟨(R u26 Z450 26),Z3926,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1191,(R (R Z2217 u105 105) u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z623 u5 5),(R Z4014 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1487,Z2358,Z3339⟩,⟨⟨Z782,Z4117,Z782,Z782⟩,(R u50 Z1732 50),(R (R u50 Z2562 50) u58 58),Z3601⟩⟩,⟨⟨⟨Z285,Z3825,Z285,Z285⟩,Z1054,Z2025,(R u63 Z2821 63)⟩,⟨⟨(R Z489 u90 90),Z3947,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1219,Z2241,(R u92 Z3098 92)⟩,⟨⟨Z682,Z4050,Z682,Z682⟩,(R u30 (R u26 Z1519 26) 30),Z2389,Z3412⟩,⟨⟨(R u65 Z840 65),Z4138,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1814,(R (R Z2642 u113 113) u123 123),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z865,Z4148,Z865,Z865⟩,Z1825,Z2647⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1067,Z2031,Z2839⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,Z1224,Z2254,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z693,Z4060,Z693,Z693⟩,Z1559,Z2409,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,Z1869,Z2683⟩,⟨⟨(R u7 Z340 7),Z3879,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u94 94),(R u57 Z2067 57),Z2882⟩,⟨⟨Z540,Z3976,Z540,Z540⟩,Z1341,Z2270,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4080,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1591,Z2453,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R u37 Z1907 37),(R u50 Z2754 50)⟩,⟨⟨(R u1 Z389 1),Z3908,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),(R Z2143 u58 58),Z2911⟩,⟨⟨(R u92 Z580 92),Z3995,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u92 Z1430 92),Z2336,Z3319⟩,⟨⟨Z768,Z4104,Z768,Z768⟩,(R u37 (R u1 Z1672 1) 37),(R u57 (R u50 Z2497 50) 57),Z3568⟩⟩,⟨⟨⟨Z182,Z3789,Z182,Z182⟩,(R u92 Z1010 92),Z1958,(R Z2802 u114 114)⟩,⟨⟨(R u26 Z456 26),(R Z3933 u60 60),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1200,(R (R Z2222 u105 105) u123 123),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z632,Z4037,Z632,Z632⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2368,Z3372⟩,⟨⟨Z795,Z4124,Z795,Z795⟩,(R Z1759 u114 114),Z2594,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z875 26),Z4158,(R u26 Z875 26),(R u26 Z875 26)⟩,Z1840,Z2653⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,Z2049,(R Z2857 u127 127)⟩,⟨⟨Z503,(R Z3957 u60 60),Z503,Z503⟩,Z1233,Z2258,(R u30 Z3178 30)⟩,⟨⟨(R Z701 u94 94),Z4065,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u63 Z1566 63),(R Z2432 u127 127),Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u101 Z1889 101),Z2693⟩,⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,(R u57 Z2080 57),Z2886⟩,⟨⟨Z547,Z3982,Z547,Z547⟩,(R Z1364 u28 28),Z2276,Z3303⟩,⟨⟨(R u71 Z740 71),Z4088,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1608 30),(R Z2460 u64 64),Z3515⟩⟩,⟨⟨⟨Z155,Z3762,Z155,Z155⟩,Z970,(R u37 Z1912 37),(R u50 Z2766 50)⟩,⟨⟨(R u65 Z418 65),Z3918,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1174 71),Z2191,(R u57 Z2922 57)⟩,⟨⟨(R u92 Z589 92),Z4002,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u92 Z1440 92),Z2343,Z3324⟩,⟨⟨Z774,Z4109,Z774,Z774⟩,(R u101 (R u65 Z1698 65) 101),(R u50 Z2547 50),Z3574⟩⟩,⟨⟨⟨Z187,Z3805,Z187,Z187⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R u63 Z2808 63)⟩,⟨⟨Z462,Z3939,Z462,Z462⟩,Z1205,Z2227,(R u57 Z3014 57)⟩,⟨⟨Z644,Z4041,Z644,Z644⟩,(R u30 (R u26 Z1507 26) 30),Z2373,Z3385⟩,⟨⟨Z799,Z4128,Z799,Z799⟩,Z1765,Z2616,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z880 50),Z4163,(R u50 Z880 50),(R u50 Z880 50)⟩,Z1844,(R u50 Z2660 50)⟩,⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,Z2054,Z2863⟩,⟨⟨Z515,Z3965,Z515,Z515⟩,(R u57 (R u26 Z1245 26) 57),Z2262,(R u63 Z3225 63)⟩,⟨⟨Z705,Z4069,Z705,Z705⟩,(R u63 Z1572 63),Z2436,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,(R u101 Z1895 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z365 71),Z3895,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),Z2124,Z2891⟩,⟨⟨Z564,Z3986,Z564,Z564⟩,(R u92 Z1373 92),(R u101 Z2311 101),Z3307⟩,⟨⟨(R u71 Z748 71),Z4094,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u92 Z1637 92),Z2482,Z3531⟩⟩,⟨⟨⟨Z159,Z3776,Z159,Z159⟩,(R Z991 u28 28),(R u101 Z1934 101),Z2777⟩,⟨⟨(R u26 Z443 26),Z3923,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1186,Z2196,(R u57 Z2926 57)⟩,⟨⟨Z599,Z4010,Z599,Z599⟩,(R u92 (R Z1446 u90 90) 92),Z2348,Z3333⟩,⟨⟨Z778,Z4114,Z778,Z778⟩,(R u50 Z1726 50),(R u50 Z2554 50),Z3579⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3818,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R u63 Z2815 63)⟩,⟨⟨Z479,Z3944,Z479,Z479⟩,Z1212,Z2234,(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨Z674,Z4046,Z674,Z674⟩,(R u30 Z1516 30),Z2382,Z3401⟩,⟨⟨Z805,Z4135,Z805,Z805⟩,Z1791,Z2626,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z1865,Z2679⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1115,Z2058,Z2875⟩,⟨⟨Z529,Z3971,Z529,Z529⟩,(R u57 Z1254 57),Z2266,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u7 Z716 7),Z4074,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1582,Z2442,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z369 71),Z3900,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1158 71),(R Z2138 u58 58),Z2907⟩,⟨⟨(R Z571 u28 28),Z3990,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1426 92),Z2330,(R Z3311 u127 127)⟩,⟨⟨Z759,(R Z4098 u60 60),Z759,Z759⟩,(R u92 Z1649 92),Z2486,Z3551⟩⟩,⟨⟨⟨Z164,Z3783,Z164,Z164⟩,(R Z996 u28 28),(R u101 Z1938 101),Z2793⟩,⟨⟨(R u26 Z452 26),Z3929,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1194,(R Z2218 u105 105),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z626,Z4015,Z626,Z626⟩,(R (R Z1494 u89 89) u94 94),Z2359,Z3351⟩,⟨⟨Z785,Z4118,Z785,Z785⟩,Z1734,(R (R u50 Z2563 50) u58 58),Z3604⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,Z1056,Z2026,(R u63 Z2824 63)⟩,⟨⟨(R Z490 u90 90),Z3948,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1220,Z2250,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z683,Z4053,Z683,Z683⟩,(R u30 Z1524 30),(R u63 Z2392 63),Z3424⟩,⟨⟨(R u65 Z843 65),Z4140,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1817,(R Z2643 u113 113),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z866 26),Z4149,(R u26 Z866 26),(R u26 Z866 26)⟩,Z1831,(R u50 Z2648 50)⟩,⟨⟨(R u7 Z304 7),Z3831,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1070 u69 69),Z2033,Z2845⟩,⟨⟨Z497,Z3953,Z497,Z497⟩,Z1226,Z2255,(R u57 Z3123 57)⟩,⟨⟨Z696,Z4061,Z696,Z696⟩,(R u63 Z1560 63),Z2412,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,Z1870,Z2690⟩,⟨⟨(R u7 Z341 7),Z3880,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1126 u94 94),(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨Z541,(R Z3977 u60 60),Z541,Z541⟩,Z1358,Z2272,(R u63 Z3237 63)⟩,⟨⟨Z728,Z4082,Z728,Z728⟩,(R Z1604 u127 127),(R Z2456 u64 64),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,(R u37 Z1908 37),(R u50 Z2758 50)⟩,⟨⟨(R u1 Z398 1),Z3909,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1169 71),(R u122 Z2159 122),(R u57 Z2919 57)⟩,⟨⟨(R u92 Z584 92),(R Z3996 u60 60),(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1437 92),Z2340,Z3321⟩,⟨⟨Z769,Z4105,Z769,Z769⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3569⟩⟩,⟨⟨⟨Z183,Z3791,Z183,Z183⟩,(R u92 Z1011 92),(R u37 (R u7 Z1962 7) 37),(R Z2804 u114 114)⟩,⟨⟨Z458,(R Z3934 u60 60),Z458,Z458⟩,Z1201,Z2223,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z635,Z4038,Z635,Z635⟩,(R u30 (R u26 Z1501 26) 30),Z2369,Z3380⟩,⟨⟨Z796,Z4125,Z796,Z796⟩,(R Z1761 u114 114),Z2606,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z877 50),(R Z4159 u60 60),(R u50 Z877 50),(R u50 Z877 50)⟩,Z1841,Z2654⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3841,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1091 30),Z2050,(R Z2858 u127 127)⟩,⟨⟨Z505,Z3958,Z505,Z505⟩,(R u57 (R u26 Z1239 26) 57),Z2259,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z702 u94 94),Z4066,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u63 Z1568 63),(R Z2433 u127 127),Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R u101 Z1890 101),(R Z2695 u114 114)⟩,⟨⟨(R u71 Z361 71),Z3884,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1135 7),Z2086,Z2887⟩,⟨⟨Z548,Z3983,Z548,Z548⟩,(R Z1365 u28 28),(R u37 Z2278 37),Z3304⟩,⟨⟨(R u71 Z742 71),Z4089,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1609 30),(R Z2461 u64 64),Z3519⟩⟩,⟨⟨⟨Z156,Z3763,Z156,Z156⟩,Z973,(R u37 Z1913 37),Z2767⟩,⟨⟨(R u65 Z424 65),Z3919,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),Z2193,(R u57 Z2923 57)⟩,⟨⟨(R u92 Z591 92),Z4005,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 (R Z1441 u90 90) 92),Z2344,Z3325⟩,⟨⟨Z775,Z4110,Z775,Z775⟩,Z1712,(R u50 Z2548 50),Z3575⟩⟩,⟨⟨⟨Z188,Z3808,Z188,Z188⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2810⟩,⟨⟨Z467,Z3940,Z467,Z467⟩,Z1206,Z2228,(R u57 Z3015 57)⟩,⟨⟨(R Z647 u69 69),Z4042,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 (R u26 Z1511 26) 30),Z2375,Z3386⟩,⟨⟨Z800,Z4129,Z800,Z800⟩,Z1773,Z2618,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z4165 u60 60),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,Z1849,(R u50 Z2663 50)⟩,⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1106,Z2055,Z2865⟩,⟨⟨Z519,Z3967,Z519,Z519⟩,(R u57 Z1248 57),Z2263,(R u63 Z3226 63)⟩,⟨⟨(R u7 Z710 7),Z4070,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1574,Z2437,Z3467⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,Z940,(R u101 Z1896 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z366 71),Z3896,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),Z2126,Z2897⟩,⟨⟨(R Z567 u28 28),Z3987,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1375 92),(R u101 Z2317 101),Z3308⟩,⟨⟨(R u71 Z749 71),Z4095,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u92 Z1638 92),Z2483,Z3545⟩⟩,⟨⟨⟨Z160,Z3778,Z160,Z160⟩,(R Z992 u28 28),(R u101 Z1935 101),Z2781⟩,⟨⟨Z444,Z3924,Z444,Z444⟩,Z1187,Z2201,(R u57 Z2927 57)⟩,⟨⟨Z615,Z4012,Z615,Z615⟩,Z1447,Z2351,Z3335⟩,⟨⟨Z779,Z4115,Z779,Z779⟩,(R u50 Z1728 50),(R u50 Z2557 50),Z3591⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3820,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1051,Z2011,(R u63 Z2817 63)⟩,⟨⟨Z484,Z3945,Z484,Z484⟩,Z1215,Z2236,(R u92 Z3096 92)⟩,⟨⟨Z679,(R Z4047 u60 60),Z679,Z679⟩,(R u30 (R u26 Z1517 26) 30),(R u63 Z2385 63),Z3408⟩,⟨⟨Z811,Z4136,Z811,Z811⟩,Z1799,Z2639,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z912 u90 90) u114 114),Z1866,Z2680⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3876,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1118,Z2059,Z2878⟩,⟨⟨Z532,Z3972,Z532,Z532⟩,(R u30 (R u26 Z1293 26) 30),Z2267,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4075,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1584,Z2444,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z3901,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),(R Z2140 u58 58),Z2908⟩,⟨⟨(R Z572 u28 28),Z3991,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1427 92),Z2332,(R Z3315 u127 127)⟩,⟨⟨Z762,Z4099,Z762,Z762⟩,(R u92 Z1651 92),Z2487,Z3563⟩⟩,⟨⟨⟨Z178,Z3784,Z178,Z178⟩,(R u92 Z998 92),(R u101 Z1939 101),Z2794⟩,⟨⟨Z453,Z3930,Z453,Z453⟩,Z1195,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z628,Z4034,Z628,Z628⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2362,Z3352⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1749,(R (R u50 Z2565 50) u58 58),Z3610⟩⟩,⟨⟨⟨Z290,Z3827,Z290,Z290⟩,Z1058,Z2028,Z2829⟩,⟨⟨(R Z492 u90 90),Z3949,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1221,Z2251,(R u57 Z3111 57)⟩,⟨⟨Z685,Z4056,Z685,Z685⟩,Z1553,(R u63 Z2394 63),Z3425⟩,⟨⟨(R u65 Z849 65),Z4143,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1818,(R (R Z2644 u113 113) u123 123),Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294978 ok2294978)
