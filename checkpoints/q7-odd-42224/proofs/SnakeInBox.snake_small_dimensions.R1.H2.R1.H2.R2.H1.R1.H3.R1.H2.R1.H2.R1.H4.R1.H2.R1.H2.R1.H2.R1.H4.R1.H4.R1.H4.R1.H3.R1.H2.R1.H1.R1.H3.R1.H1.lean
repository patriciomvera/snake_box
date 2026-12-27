import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2287717 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3293443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 12885549120) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866527) (lf 106389051217826615441096736)) (node (node (lf 647199) (lf 3342667) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 15435874404) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502125705) (lf 16175145161)) (node (node (lf 30238650343447) (lf 12080021511) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 132505178546321) (lf 111225344864161882050265136)) (node (node (lf 85837127663781805736280076) (lf 139648446742556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504349) (lf 14564270233) (lf 1139548160517701820))) (node (node (node (lf 11074084997) (lf 3424537) (lf 11074084997) (lf 11074084997)) (node (lf 55528357404707) (lf 819267) (lf 55528357404707) (lf 55528357404707)) (lf 106115691421873) (lf 8302034753247350751392)) (node (node (lf 3288604689) (lf 3490145) (lf 3288604689) (lf 3288604689)) (lf 6936768500368374268044) (lf 1695949) (lf 62129722712165)) (node (node (lf 7896026205551489900678) (lf 14362402902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 99517749035156) (lf 14832836757) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939724) (lf 139649520484396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 16846151899) (lf 1153061709118423230))) (node (node (node (lf 1368199) (lf 3391789) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 126457259802696) (lf 15503515811) (lf 15503515811)) (lf 1630403) (lf 1612349146718330918)) (node (node (lf 10134659219) (lf 3375473) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 14832771277) (lf 132507057627309)) (node (node (lf 119307280507017) (lf 100065759117336) (lf 119307280507017) (lf 119307280507017)) (lf 104465887019174) (lf 119311441649815) (lf 827445)) (node (node (lf 14966579351) (lf 139650057355316) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 16980386013) (lf 70926621089889))) (node (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 127555161342116) (lf 16913129596) (lf 127555161342116) (lf 127555161342116)) (lf 127008023060679) (lf 66528037642343)) (node (node (lf 10537312403) (lf 3391869) (lf 10537312403) (lf 10537312403)) (lf 106114751783085) (lf 1958095) (lf 140203907735787)) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (lf 1414164371881811994) (lf 66526963769369) (lf 16846250171)) (node (node (lf 123705863954589) (lf 12482797626) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 123710025195735) (lf 141304224751841)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 12885721152) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751483038) (lf 123710025212121)) (node (node (lf 1302673) (lf 3359063) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 17046683748) (lf 1417261) (lf 1417261)) (lf 119310502109321) (lf 7449960491)) (node (node (lf 84022336846697872777953286) (lf 12482723847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 8855378520966094717072) (lf 132507192107241)) (node (node (lf 103914654638235) (lf 105564659515436) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860061) (lf 136904298930329) (lf 1720445434923434046))) (node (node (node (lf 13221601413) (lf 3195163) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 16107724912) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728433) (lf 9445746396616225063072)) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (lf 8707709974640019669132) (lf 1794255) (lf 68727060930661)) (node (node (lf 31337759301641) (lf 15436144742) (lf 31337759301641) (lf 31337759301641)) (lf 34638441930791) (lf 118761350267028) (lf 2056419)) (node (node (lf 2214846491) (lf 12080144436) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 1810525) (lf 70927023841393))) (node (node (node (lf 40133852209157) (lf 3408183) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875298467) (lf 139651399532616) (lf 127005875298467) (lf 127005875298467)) (lf 55530505183301) (lf 131407277777063)) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 13758931085) (lf 1135037413930401964)) (node (node (lf 972861642219094152) (lf 13087473688) (lf 972861642219094152) (lf 972861642219094152)) (lf 855784546461073558) (lf 972895731106496662) (lf 140754200363224)) (node (node (lf 18144022470681) (lf 109963377180726) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808194401632412) (lf 16980353229) (lf 116061638510497148659695712))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 42334217805837) (lf 42334217805837)) (node (lf 127555161325704) (lf 14362116182) (lf 127555161325704) (lf 127555161325704)) (lf 1646665) (lf 62129454227529)) (node (node (lf 10537345173) (lf 3506557) (lf 10537345173) (lf 10537345173)) (lf 132504104607919) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 120409073868947) (lf 105563585773596) (lf 120409073868947) (lf 120409073868947)) (lf 138001528627387) (lf 16711885015) (lf 14020102025498287898684)) (node (node (lf 88521223381137) (lf 13893058618) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405487) (lf 140202833862815) (lf 141304224555201)))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 138551351017536) (lf 12013838499) (lf 12013838499)) (lf 35738356260913) (lf 123710025179297)) (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 139653412798566) (lf 97318390292645) (lf 97318390292645)) (lf 8560226109437932765320) (lf 16846266603)) (node (node (lf 100615985504407) (lf 1597447) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 1728659) (lf 132507192074417)) (node (node (lf 121508719730843) (lf 13892943916) (lf 121508719730843) (lf 121508719730843)) (lf 35738221912093) (lf 6376104027) (lf 141304358985951))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 16913031292) (lf 99517413499013) (lf 99517413499013)) (lf 1153027620231151792) (lf 1053968771877191842)) (node (node (lf 11879587985) (lf 3457383) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 1925339) (lf 68726792429613)) (node (node (lf 84628054252200188107210772) (lf 16644104312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501730326) (lf 52232775720983) (lf 1859763)) (node (node (lf 10805829787) (lf 13893009460) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 53332555702301) (lf 70927023808577))) (node (node (node (lf 9731907717) (lf 3522871) (lf 9731907717) (lf 9731907717)) (node (lf 11208532105) (lf 819279) (lf 11208532105) (lf 11208532105)) (lf 112713432342661) (lf 1071984270166999206)) (node (node (lf 15944596496403) (lf 3375481) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 8707854109071898083468) (lf 69826572574827)) (node (node (lf 32437673631771) (lf 117657945423896) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 53332287348809) (lf 140754200363224)) (node (node (lf 53328528777241) (lf 123157516910646) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956091) (lf 9298167940976811278492) (lf 141304359002305))) (node (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 138552827412566) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527523827993837576) (lf 136905372803303)) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 62128917192721) (lf 9372026984762365821102)) (node (node (lf 981886983818403986) (lf 13892812828) (lf 981886983818403986) (lf 981886983818403986)) (lf 9224227824150619963546) (lf 123709622509721) (lf 139105067180221)) (node (node (lf 123705863938193) (lf 126456320278586) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372703) (lf 8265145767599913156766) (lf 141303419248833)))) (node (node (node (node (lf 1409359877) (lf 3326223) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 1597519) (lf 15235113123) (lf 15235113123)) (lf 96718788228421268288241696) (lf 141302345441489)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 130304812916909) (lf 138555109113976) (lf 130304812916909) (lf 130304812916909)) (lf 745549) (lf 16040943787)) (node (node (lf 118209782145171) (lf 13422878792) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995733) (lf 14564352197) (lf 141303419347121)) (node (node (lf 121508719730829) (lf 126455380754476) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810909) (lf 14967087323) (lf 141304358756543))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 13893173320) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 61029942616103)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 5167947789) (lf 132507057873069)) (node (node (lf 84122774184073) (lf 17046757502) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841239) (lf 12617996333166656798742) (lf 991333)) (node (node (lf 10671579287) (lf 126455917625396) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 16980353243) (lf 70926889590849))) (node (node (node (lf 110511187435657) (lf 3522875) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879620745) (lf 16107823216) (lf 11879620745) (lf 11879620745)) (lf 1630279) (lf 1908841)) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 909391) (lf 69826438324327)) (node (node (lf 87421711769747) (lf 131951596797976) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119897) (lf 48934106505241) (lf 16980598971)) (node (node (lf 53328528744465) (lf 136351656640566) (lf 53328528744465) (lf 53328528744465)) (lf 69823350956079) (lf 69825498701911) (lf 141304358904033))) (node (node (node (lf 918820095555379332) (lf 3490121) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129204227498147) (lf 131956428636256) (lf 129204227498147) (lf 129204227498147)) (lf 119310502125765) (lf 16712016103)) (node (node (lf 6641530511650192507012) (lf 10200743943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686353) (lf 123709085556881) (lf 70926084202545)) (node (node (lf 15944730714125) (lf 126454307012636) (lf 15944730714125) (lf 15944730714125)) (lf 35738222026805) (lf 15101272265) (lf 139104127525053)) (node (node (lf 123708011454609) (lf 139650460008506) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309487) (lf 1843297) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 13893107776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833775) (lf 106390194929471084095537184)) (node (node (lf 647215) (lf 3457357) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 16107044964) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013061) (lf 16712016073)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 12148170915) (lf 132506252353681) (lf 111225898279995991998988336)) (node (node (lf 85837127663781805736230924) (lf 98967589650476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 16711884953) (lf 1153060608667254972))) (node (node (node (lf 13221568645) (lf 3473689) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 1597540) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744829) (lf 9445746397716005191840)) (node (node (lf 5436088337) (lf 3514795) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488486564) (lf 1679555) (lf 62129722712109)) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846776247694688404) (lf 14564237461) (lf 9445818464107209818288)) (node (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472891) (lf 14967070875) (lf 1153061708313116862))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 131954818023496) (lf 12282355879) (lf 12282355879)) (lf 1728707) (lf 1612345848116068390)) (node (node (lf 10403094675) (lf 3408241) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 15906513101) (lf 139104127393965)) (node (node (lf 88520954912905) (lf 102264782405656) (lf 88520954912905) (lf 88520954912905)) (lf 104465887019158) (lf 122609976631495) (lf 2039929)) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (lf 139100905906333) (lf 15101304989) (lf 70926621089857))) (node (node (node (lf 24740152582149) (lf 3473729) (lf 24740152582149) (lf 24740152582149)) (node (lf 1044931881714614408) (lf 17046683727) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 7896134315035445444742) (lf 62129454243913)) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (lf 132503030849709) (lf 1712209) (lf 140203907735783)) (node (node (lf 102815008776339) (lf 98966515908636) (lf 102815008776339) (lf 102815008776339)) (lf 1414164371814563866) (lf 66526426767385) (lf 16846119099)) (node (node (lf 106113677910169) (lf 13087752250) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705583) (lf 140202833862875) (lf 141304224751809)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1306066984232058915) (lf 126456722931776) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9371810785588483047582) (lf 141302345490653)) (node (node (lf 1433745) (lf 3408215) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 131956831289446) (lf 26941055131661) (lf 26941055131661)) (lf 128106595131529) (lf 1630363545496281130)) (node (node (lf 87421443301523) (lf 12483354682) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 8855446076609906966672) (lf 141303419363565)) (node (node (lf 103914386186389) (lf 13087637548) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977645) (lf 136903761928345) (lf 1720445434923302974))) (node (node (node (lf 11074183301) (lf 3244315) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 16643981379) (lf 12148121765) (lf 12148121765)) (lf 141300197728417) (lf 15772475619)) (node (node (lf 10805715081) (lf 3359079) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488437388) (lf 1925327) (lf 62129722662989)) (node (node (lf 31338296188937) (lf 16107044871) (lf 31338296188937) (lf 31338296188937)) (lf 34638307581975) (lf 120960373522580) (lf 2056403)) (node (node (lf 2080595991) (lf 13087703092) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 68725987057755) (lf 70927023841377))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 14362001487) (lf 127005875364007) (lf 127005875364007)) (lf 55530236715013) (lf 128108608413863)) (node (node (lf 14161207443) (lf 3506545) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 972865490711134344) (lf 109961363914776) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953558581) (lf 999917878962077846) (lf 17181909224)) (node (node (lf 53328528793629) (lf 12214460470) (lf 53328528793629) (lf 53328528793629)) (lf 1564735) (lf 14832738461) (lf 141304359002361))) (node (node (node (lf 86321394720901) (lf 3227973) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (lf 57729796874311) (lf 66527500738633)) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (lf 12953460909) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 13087506460) (lf 837756402579759250) (lf 837756402579759250)) (lf 7010609527555859234970) (lf 14564384921) (lf 141304224768237)) (node (node (lf 106113677893785) (lf 117660227125306) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 140202699612375) (lf 141303956250849)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 139650862661696) (lf 15235063971) (lf 15235063971)) (lf 35738356260897) (lf 123709890961617)) (node (node (lf 1695903) (lf 3539287) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 136355548954736) (lf 97318390292621) (lf 97318390292621)) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 118208171548823) (lf 1105987) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 14698602707) (lf 141303419363505)) (node (node (lf 103914654638229) (lf 117659287601196) (lf 103914654638229) (lf 103914654638229)) (lf 68723839311917) (lf 6241869851) (lf 141304358985919))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 17046683715) (lf 810742502000967812) (lf 810742502000967812)) (lf 1153027620231151776) (lf 59930162274341)) (node (node (lf 14027071633) (lf 3506535) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 1053962173398220994) (lf 59930162339885)) (node (node (lf 84628054252200188107210760) (lf 16912449543) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11437260579666835849238) (lf 1540282755513507910) (lf 1728691)) (node (node (lf 10805829783) (lf 117659824472116) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 68725987057693) (lf 70927023743073))) (node (node (node (lf 10268778629) (lf 3359035) (lf 10268778629) (lf 10268778629)) (node (lf 15637733541) (lf 1695844) (lf 15637733541) (lf 15637733541)) (lf 13490495621) (lf 1044962122311188646)) (node (node (lf 15944596496389) (lf 3424633) (lf 15944596496389) (lf 15944596496389)) (lf 62125695688749) (lf 663631) (lf 69826572574823)) (node (node (lf 32437539397651) (lf 123155503644696) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023607) (lf 66526963769431) (lf 17114833147)) (node (node (lf 35736342732817) (lf 12214632502) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211759) (lf 1826911) (lf 141304358969585))) (node (node (node (lf 95118293049477) (lf 3375433) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783114616866) (lf 139652339056726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527527676485877768) (lf 132506789404873)) (node (node (lf 10537312389) (lf 3506559) (lf 10537312389) (lf 10537312389)) (lf 132503030833297) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 981886983952621714) (lf 117658213859356) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224218816401005428890) (lf 136903762043081) (lf 139105067049149)) (node (node (lf 123708011454621) (lf 131953878499386) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 9371954918371161129118) (lf 9482770506747171700960)))) (node (node (node (node (lf 2483101701) (lf 3522835) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 14362001475) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 96718788228421268288176160) (lf 141302345441441)) (node (node (lf 2214731785) (lf 3375457) (lf 2214731785) (lf 2214731785)) (node (lf 103915460010125) (lf 139654620758136) (lf 103915460010125) (lf 103915460010125)) (lf 745551) (lf 15772442795)) (node (node (lf 118209782210711) (lf 1105999) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 14564352149) (lf 132507057660081)) (node (node (lf 6936696433977169445004) (lf 131952938975276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 16846135515) (lf 140204578824383))) (node (node (node (lf 581639) (lf 3260711) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 117661166649416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 565315) (lf 57731273252903)) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 7315628109) (lf 139104127639725)) (node (node (lf 119307280507029) (lf 85772107743256) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 119311441748119) (lf 991285)) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 14832853149) (lf 70926889525345))) (node (node (node (lf 13490069641) (lf 3350935) (lf 13490069641) (lf 13490069641)) (node (lf 15637815461) (lf 16643981391) (lf 15637815461) (lf 15637815461)) (lf 56630687899719) (lf 62129454243941)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672337) (lf 1712335) (lf 69826438291503)) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 66526426882073) (lf 17114816747)) (node (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 53332690001951) (lf 141304358904001))) (node (node (node (lf 918828891648401540) (lf 3539273) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167038635) (lf 136354475212896) (lf 129205167038635) (lf 129205167038635)) (lf 128106595147973) (lf 15638257865)) (node (node (lf 1237015) (lf 10201653272) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 132505178579089) (lf 62129722695761)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026797) (lf 16711950553) (lf 1153060609606910172)) (node (node (lf 7084274890716363292816) (lf 12885450816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309471) (lf 53332690051161) (lf 3195139))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 117660629778496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833759) (lf 106390194929471083827036192)) (node (node (lf 9961593105864873607174) (lf 3211601) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 16643981412) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 1117024664621465800)) (node (node (lf 47832447000599) (lf 12214255623) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 8855446076609906966728) (lf 111225898279995991730552880)) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (lf 33539064438813) (lf 136904298930377) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3490073) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 15436636262) (lf 11611185315) (lf 11611185315)) (lf 141300197744817) (lf 9445746397716005126304)) (node (node (lf 9731940489) (lf 3539297) (lf 9731940489) (lf 9731940489)) (lf 8707655931444491223180) (lf 1794253) (lf 59930565189677)) (node (node (lf 1253401) (lf 819207) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 120960776290500) (lf 9445818464106941382832)) (node (node (lf 8117414157133615890572) (lf 102266661453876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665325) (lf 16846119067) (lf 1148555359906676926))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 136352864600136) (lf 15503581351) (lf 15503581351)) (lf 1859779) (lf 131407277777123)) (node (node (lf 14161191059) (lf 3441009) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 14832738501) (lf 1135039063399415980)) (node (node (lf 720660063086346376) (lf 105563317338136) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617260679318) (lf 999917878962176198) (lf 13872528070709319761976)) (node (node (lf 8191210140627843104918) (lf 105565330604086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 139103322218701) (lf 70926620958785))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 24740957921293) (lf 24740957921293)) (node (lf 127554490237064) (lf 17047347326) (lf 127554490237064) (lf 127554490237064)) (lf 8486430125394151096454) (lf 66527500755017)) (node (node (lf 86321931657349) (lf 3441021) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 120407194820755) (lf 100066027552796) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 15101272279) (lf 9372081034554964132026)) (node (node (lf 123705863954585) (lf 109963645616186) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 123710025195679) (lf 141304224686305)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 131954281152576) (lf 11208532131) (lf 11208532131)) (lf 9371806279240076607646) (lf 123710025212065)) (node (node (lf 1302663) (lf 3424599) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 136354877866086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560262142083443769540) (lf 16040960235)) (node (node (lf 100615582834835) (lf 12885426183) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 1761491) (lf 132507192107217)) (node (node (lf 121506572230805) (lf 109962706092076) (lf 121506572230805) (lf 121506572230805)) (lf 35738221977629) (lf 9150593986187843141784) (lf 14093889002892771967038))) (node (node (node (lf 13221666949) (lf 3277083) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 16644595832) (lf 11611185285) (lf 11611185285)) (lf 141300197630113) (lf 15504007331)) (node (node (lf 11879456905) (lf 3408231) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 1794243) (lf 62129722662957)) (node (node (lf 84626873552489231146975240) (lf 16107233392) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1396149973103861798) (lf 120960776175764) (lf 2056371)) (node (node (lf 6375596059) (lf 109963242962996) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 53332555816989) (lf 70927023841345))) (node (node (node (lf 9740205138888510980100) (lf 3473719) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 14362992726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11953940561512599404548) (lf 131407143526599)) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715651750) (lf 14832738445) (lf 1957999)) (node (node (lf 972865490711117960) (lf 10201194520) (lf 972865490711117960) (lf 972865490711117960)) (lf 31339772813337) (lf 999917328870719638) (lf 17181909208)) (node (node (lf 35736342749209) (lf 13893025846) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 16980353181) (lf 141304359002353))) (node (node (node (lf 95117487743109) (lf 3162439) (lf 95117487743109) (lf 95117487743109)) (node (lf 32438747504683) (lf 131955757547606) (lf 32438747504683) (lf 32438747504683)) (lf 57729796874249) (lf 66528037642313)) (node (node (lf 10268876933) (lf 3383707) (lf 10268876933) (lf 10268876933)) (lf 11879686289) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 981871590655615122) (lf 109961632350236) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150620029098) (lf 123709622509769) (lf 141304224768221)) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 140202699612319) (lf 141303956250817)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 13422362691) (lf 11476983971) (lf 11476983971)) (lf 96716463925156082222497824) (lf 123709890961569)) (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 138554572243056) (lf 130304007577765) (lf 130304007577765)) (lf 8560262142083443769480) (lf 16040943843)) (node (node (lf 118209782161559) (lf 1597575) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608667668) (lf 14430134419) (lf 141303419347177)) (node (node (lf 121508719763613) (lf 123156845821996) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311901) (lf 6376087579) (lf 141304358887647))) (node (node (node (lf 73735) (lf 3359011) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 17047249022) (lf 1368103) (lf 1368103)) (lf 1153027620231053472) (lf 13134568226422339960868)) (node (node (lf 14027202705) (lf 3539303) (lf 14027202705) (lf 14027202705)) (lf 7449468971) (lf 1679437) (lf 68726792233005)) (node (node (lf 84628054252200188107194376) (lf 16912539772) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1396149973036613654) (lf 1540282755513507862) (lf 137454121795762)) (node (node (lf 12819112095) (lf 123157382692916) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 15101305051) (lf 70927023743041))) (node (node (node (lf 110511187370117) (lf 3391803) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637129) (lf 15436734566) (lf 11879637129) (lf 11879637129)) (lf 13758931077) (lf 1071984270166769830)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 647239) (lf 62129856897071)) (node (node (lf 50031738724379) (lf 10201366552) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 53332287348761) (lf 16980599019)) (node (node (lf 53328528777233) (lf 126456051843126) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211743) (lf 53332690034775) (lf 141304358969569))) (node (node (node (lf 112711552966797) (lf 3424585) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 15033204832) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527527676485861384) (lf 16175145191)) (node (node (lf 12147990677) (lf 3539327) (lf 12147990677) (lf 12147990677)) (lf 12953460881) (lf 123709085556937) (lf 1974385)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (lf 9224227823600260169882) (lf 119311441666201) (lf 141304224653533)) (node (node (lf 106113677861009) (lf 136351925076026) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 9371954918370892693662) (lf 9482770506746634698944)))) (node (node (node (node (lf 9463472261) (lf 3211543) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 14362894422) (lf 1351717) (lf 1351717)) (lf 96718788228421268019740704) (lf 141302345375905)) (node (node (lf 3288473609) (lf 3408225) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 139654889193596) (lf 130303739076749) (lf 130303739076749)) (lf 876623) (lf 9224444023324234498218)) (node (node (lf 6715326495144419672198) (lf 1695879) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241173668) (lf 14832787605) (lf 9445818464107210014928)) (node (node (lf 8117288054694580748428) (lf 136350985551916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 14832853147) (lf 1153061709118554334))) (node (node (node (lf 1122439) (lf 3326247) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 123158724870216) (lf 11745419427) (lf 11745419427)) (lf 581699) (lf 61029808136231)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 100344827939109294114897932) (lf 139104396091597)) (node (node (lf 88520954929289) (lf 94568200896536) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 122610110881991) (lf 1024101)) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (lf 103915996946589) (lf 139103053766813) (lf 70926889525313))) (node (node (node (lf 13490135177) (lf 3375425) (lf 13490135177) (lf 13490135177)) (node (lf 15637717129) (lf 16644694136) (lf 15637717129) (lf 15637717129)) (lf 98531217785703672605851654) (lf 66527500755045)) (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (lf 62126769446929) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455803985946) (lf 66526963769417) (lf 17114816731)) (node (node (lf 88521357631641) (lf 139650191573046) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148527) (lf 69825498701855) (lf 141304358772929))) (node (node (node (lf 918828892453707908) (lf 3195211) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816082649251) (lf 138553498501216) (lf 102816082649251) (lf 102816082649251)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 30238247673875) (lf 10470088732) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497320592) (lf 132506252353737) (lf 111225898279995991999184976)) (node (node (lf 85835946946058649289785356) (lf 136349911810076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026781) (lf 15101272217) (lf 1153060609606910140)) (node (node (lf 8264866511433774596240) (lf 13087801408) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866551) (lf 53332555800657) (lf 3227907))))) (node (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (lf 7084410014100092207262) (lf 106390194929469984315408416)) (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (node (lf 1053944579064422562) (lf 16912449636) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906181) (lf 1925227)) (node (node (lf 47832447049751) (lf 12214919222) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 8265082710607389065360) (lf 111225898279994892218925104)) (node (node (lf 88521223397517) (lf 102266124582956) (lf 88521223397517) (lf 88521223397517)) (lf 68723570860077) (lf 123709622395033) (lf 1720445434923434078))) (node (node (node (lf 11074117765) (lf 3522841) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 16107044931) (lf 12148056227) (lf 12148056227)) (lf 141300197744801) (lf 9445746397715736690848)) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486540) (lf 1925325) (lf 68726792478765)) (node (node (lf 48929945346069) (lf 1106020) (lf 48929945346069) (lf 48929945346069)) (lf 1499191) (lf 120960776290452) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 9224371956933029675162) (lf 2105473))) (node (node (node (lf 13745036271621) (lf 3359031) (lf 13745036271621) (lf 13745036271621)) (node (lf 15503646887) (lf 138551887888456) (lf 15503646887) (lf 15503646887)) (lf 1613893) (lf 128108608643271)) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 15906480325) (lf 1080994218401956012)) (node (node (lf 972865490711134356) (lf 10201096216) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465886920854) (lf 999917878962176150) (lf 141303956185305)) (node (node (lf 1318945) (lf 13087719478) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 139103322218653) (lf 70926084087873))) (node (node (node (lf 24740957888517) (lf 3522881) (lf 24740957888517) (lf 24740957888517)) (node (lf 127555161342088) (lf 123159664394326) (lf 127555161342088) (lf 127555161342088)) (lf 8486466157489704943750) (lf 66528037642341)) (node (node (lf 99516339658901) (lf 3473789) (lf 99516339658901) (lf 99516339658901)) (lf 16174686383) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 120409073901723) (lf 102265050841116) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 14564384969) (lf 2072701)) (node (node (lf 123708011454623) (lf 12482895930) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405495) (lf 140202833862871) (lf 141304224686273)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 123710025179345)) (node (node (lf 1433735) (lf 3473751) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307602444) (lf 138553901154406) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7969930299079227113608) (lf 15906726115)) (node (node (lf 118207768879251) (lf 12886007872) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 1794259) (lf 141303419363561)) (node (node (lf 103914386186381) (lf 11543371820) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311925) (lf 1794139) (lf 1720444884026638398))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 16912449603) (lf 12148056197) (lf 12148056197)) (lf 869299194305052832) (lf 15772442787)) (node (node (lf 14026940553) (lf 3424615) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 1925315) (lf 68727060930605)) (node (node (lf 84628054144109948558278664) (lf 16643981319) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396149973103861782) (lf 1761367) (lf 1859795)) (node (node (lf 86441664369572614550798358) (lf 12080242740) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 68725987057741) (lf 70927023808609))) (node (node (node (lf 84122371432581) (lf 3506487) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879637157) (lf 15034081376) (lf 11879637157) (lf 11879637157)) (lf 13758963909) (lf 1071984270166999238)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 15906480269) (lf 62129856929895)) (node (node (lf 1269787) (lf 13892780056) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 1777753) (lf 16712007896)) (node (node (lf 35736342732825) (lf 117659958689846) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244511) (lf 139103053652125) (lf 141304359002337))) (node (node (node (lf 112709673787525) (lf 3211591) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438613270563) (lf 136353804124246) (lf 32438613270563) (lf 32438613270563)) (lf 99135754527527676485877828) (lf 13282160193960349040712)) (node (node (lf 12147957909) (lf 3441023) (lf 12147957909) (lf 12147957909)) (lf 16174686381) (lf 62127843385361) (lf 8855513644349823500462)) (node (node (lf 981886983952629915) (lf 10469629980) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 136904298930391) (lf 141304224768189)) (node (node (lf 106113677893777) (lf 12483067962) (lf 106113677893777) (lf 106113677893777)) (lf 106115691372719) (lf 140202699579551) (lf 141303956119745)))) (node (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 13423370312) (lf 15235080355) (lf 15235080355)) (lf 96718788228421268288241712) (lf 141302345474209)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 103915728511117) (lf 139654083887216) (lf 103915728511117) (lf 103915728511117)) (lf 647245) (lf 16846282987)) (node (node (lf 100615985488019) (lf 13422362631) (lf 100615985488019) (lf 100615985488019)) (lf 103915996995749) (lf 14832836819) (lf 132507057856721)) (node (node (lf 121508719730837) (lf 11543543852) (lf 121508719730837) (lf 121508719730837)) (lf 68723570810925) (lf 1558297154291458074) (lf 141304358887615))) (node (node (node (lf 188423) (lf 3391779) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 13422420040) (lf 56628540137507) (lf 56628540137507)) (lf 1153027620096835744) (lf 1892455)) (node (node (lf 7674638256168252833928) (lf 3178857) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 6241787981) (lf 139104396091627)) (node (node (lf 88520954929301) (lf 17046683655) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 1540279456911376406) (lf 1024121)) (node (node (lf 14966595743) (lf 12080414772) (lf 14966595743) (lf 14966595743)) (lf 106115557073053) (lf 139103322218715) (lf 70927023611969))) (node (node (node (lf 10268844169) (lf 3440955) (lf 10268844169) (lf 10268844169)) (node (lf 15637815463) (lf 16107044943) (lf 15637815463) (lf 15637815463)) (lf 918844288368394372) (lf 1071983720075411622)) (node (node (lf 29138736029701) (lf 3506553) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605713) (lf 778319) (lf 69826572574767)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 66526426882121) (lf 16980599003)) (node (node (lf 53330676293661) (lf 131953610063926) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 69825498701915) (lf 141304358969537))) (node (node (node (lf 774704907479523460) (lf 3457353) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614661) (lf 136904835915977)) (node (node (lf 12147925125) (lf 3244417) (lf 12147925125) (lf 12147925125)) (lf 16174817457) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 51129505521691) (lf 10469802012) (lf 51129505521691) (lf 51129505521691)) (lf 1548349) (lf 136903762043033) (lf 141304224522429)) (node (node (lf 123705863905425) (lf 138550948364346) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117023) (lf 9371950412022486253726) (lf 9482770504547611443392)))) (node (node (node (node (lf 10000343173) (lf 3375385) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338083) (lf 15033983072) (lf 29140078338083) (lf 29140078338083)) (lf 96718788228420168508112928) (lf 9445746397716005191888)) (node (node (lf 5435957257) (lf 3440993) (lf 5435957257) (lf 5435957257)) (lf 130304812884109) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 14362001415) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241173652) (lf 14832836805) (lf 9445818464107210014896)) (node (node (lf 8117414157133615939732) (lf 138550008840236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187757) (lf 14967070931) (lf 1153061709118554302))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 13422592072) (lf 12282290339) (lf 12282290339)) (lf 1614019) (lf 1612349146718330950)) (node (node (lf 1234000593027235859) (lf 3342703) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16040468655) (lf 14027432133) (lf 139104396091565)) (node (node (lf 119307817394327) (lf 98966247473176) (lf 119307817394327) (lf 119307817394327)) (lf 855784546461073558) (lf 122610110881943) (lf 1024053)) (node (node (lf 12819095703) (lf 138550545711156) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 15101305037) (lf 70926889394241))) (node (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 16912449615) (lf 96768164659336) (lf 96768164659336)) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 99516339626131) (lf 3375485) (lf 99516339626131) (lf 99516339626131)) (lf 11879702701) (lf 1827023) (lf 132507192090855)) (node (node (lf 102814874558611) (lf 139648178307096) (lf 102814874558611) (lf 102814874558611)) (lf 1414164371881812010) (lf 53332287234073) (lf 17114816699)) (node (node (lf 106113677910173) (lf 105565599039546) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148511) (lf 105785658223678075989245982) (lf 141304224751857))) (node (node (node (lf 647185) (lf 3244363) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 139653010145376) (lf 129205167055019) (lf 129205167055019)) (lf 128107668906183) (lf 16712081641)) (node (node (lf 47830433718291) (lf 11543830572) (lf 47830433718291) (lf 47830433718291)) (lf 12282405043) (lf 123709085524113) (lf 111225898279995991999184944)) (node (node (lf 85837127663781805736280084) (lf 138548935098396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 16711885001) (lf 1153060609606779068)) (node (node (lf 8265006124671624773784) (lf 109964048269376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866543) (lf 106390194929471084095537232) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2287717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269c4df87e3137920ee45e883a95fb2bf420b4b3f91d6106a59acb2d11352ba63178734957306f40b643198ad21d320bcc31902f2246450b8ab901ee00541818b2a95730c640bc8919142e2ae4192485190a214d44068892901723b44604319942e05e448c880b01ee005407a896d01de252c18c80cf0c8e1d342a7857b0ad2146c51e8a3b03a22cd452383b5075227fc4f28ae914921d4c39a8217158627241e6810506a22c961978131108f211c476881e95d3191c3a6854f0e9619641e887b70bb22c9456e8a42922f1b543678815810a127c40a88dd10f9202e48b81791232285c40589c905fe2d12561c341068a06fc08f480b8c8e202c1a88aeb1295202e1bb8647168e1cb43998ae90e961d3457586590a9e15ec2b4894b147a28ec59f8105065e211c427880f101621744608891083214d43df87b70ba6291c5618a48968f05e448c8a17168b2ae41904b4395a6107a5a0c41915c60cba59fc1cf03b625b451e857b167b170c2934b3b8af62ce256bc5cd0efd20163a9877c82f32c4c402898d02f2245e4ff83b5166d20161df8b3682f32cd45238b3d0b8228f45898773142e28e456885a901c614441e0896d16760ea44f28305064208741bb8647146e285448b8735147e1a5456e8a430f8e0b64356817907960f443cf8a4882f3106c42e885f101e2014429882f10820d841af828f04de09b40bc806515ad2cf60718511166a291c58983a913ca0c140028647142e14ac293854f0af6160c2b48a3d129628ec22b84c70ef61d4c3a58add1492196452183d10f6e17645924b3b839e075c4a58a3d0b062ce62e085268c8f191c59bca47166b1cf451f4b338c062cc643288a191462282470c5830e9d227647088e311392cbe286854896532cb44604b13860a038c18f4b0d8da6106c57ec78911d72bf447548678bb2219c589878a915f23544574ae985fe0c0457489c8914f203442846478f4e28fc3a08739135a29143ef87cb0fc21f8c5218a49147a27fc323872b0e6614342888b0d14761764594894b0b0603bc18f83210eee0efc1d4821d0a5a26344f284470d5a0f4431a878b114e2cb647688ea965328ec2ec8919024a155458589c9164a0f2c1e8834313ca047c1d481b906dd2c9658589c90f1623bc403888d0a6a03ec59483448c8f28fc39c8a450e8226b450b8b250c8e252a582cb050f112c962c180ef0a4e14a43bb85c908ae290601783248c8f28fc39c8a450fc627fc3f08a3d0f9629243ef8a430e8226b43d38919142e076c32389c907ae0d44520880f10ba106420e837705b22cac4c68305060608ac00a8b2181ee0c92520c35107ae211c590832f0ad2041451d4647947e1ce452287e313fe1f8451e81db0f9629243ef8a430e8226b43d38919142e0bfc5928b2b06ee0efc4c682d90836217442f880f100a23ac45487890f161b4c2ec8a41147615a43234b2b863a0c7c0718ab8965308d41238a410da619043c48b27915e23544774b2585fe285c1e583d106822794123823f0eb20ea41b687350d3618c2591c2ff06851db63ac87348c8f1d044d682ff0e7229143a78b0d0fc228f43e58a490fbe290c3f18a39142e174c2ec8a3b0a8e151408d864b0c8e0d0439a876f0eaa1d5c3ac876b0eda0c7425984090a4a087426482bd0586111c15386350d5a2632590c8eb108e0f5c197878b01f604142e9854714752b6e20f8adb0e892c7e46a88d2963b144439a4b1b86ee106431cc85d10c2203c403884711d6234c19687890c721d1258cc1b9018e047258bc80f111214d258ac5d90c052c4e40688f4962314342a34b0f8b9a1e02586c7a70cb2246451c8a170e7a1d0452389ad0fbe1f2c3f087e31486292451e89ff0cb629043a785830ad2252c51d84630bb22c1c4e48b0b86a20f5c082878b065e2c26477884b91aa212a583c2ff048e0d0432986550c560b2c3784b058a6a2c0e4778b0191aa223257fc50f0e692b0e3ce87a105960f2c561874b0d9a290c5808aff0f8e28f42e0857b0ef6187c34f84e30e012c065218a3905b226341df86790efa1aec3774aff882e1bfc1bb869f0ef92bf6476885c95f7156c51d4845901a211257cc50d0a89204e06e85110a4d20461e6832e809b0214026881311b62042572c0f50645206611a864090070214401881895872b945238add15852bde2d9860295eb079c0fc809695e70be402b826695e3238c42f4aef90be2bb647188e095d7160c3a64ae9879a2792572c79d15ca1dec3848ac10e962912573c8ed11552b9650b8a390dc22b42571c85d15c323b44234adf842618c256ec67f0e952b6e4698ad991aa218256bc18302fe019c0a981510ff7000404287fb11ba20523ffc0010ffb1ffc3fe4ad58e8228fa569c80d10cd2b462dc85c909652b3e07d832e959b0fcc1fe83c49597022404584069593000424f87fd119e21fa563c5c10ef52b161da877c95871cdc5224ac18e7228fa55fc847065d210e4718842957b08ac18e4abb83e2078404b4ab9844e08bc00a4ab78cea091c13344af895e005255ac1050aaa14da559c5bd0b9e12ca558c2390daa1902557c1070bb614d2556c4e90b62181a555c5ad0baa180a554caa90aa6157451d4aa994ce155c51e4aa7954e2a043308a82954f199c32e8a8a954b27d44ce8a9306f60f34551c2d9082d2a861a5835313792a7e1a58351127d) (q (ReplayFast.packedGroup 6 0x33262e98546998f1a641414cc5844a09dc1504cc384ee086a660c2f9197f016c1334cbd8baa14ca65dc7ab0f1521ae467886a997301741334cb78dc6193a65ac62d0e692236331845b08de14cc6188872900f201c4464cb38a92152c28985f299630bac21841438156007c0a1805e995f207c444c8ed111214da5a9c67f16a52206440849e995b1cdc54d4cab8d062fea654c73d1511329e6418ca595c61062651c301074a0c8a650c13315b2107a64fc5cd0a4d327628685670a4d326e2dc85a6993313b42394b87868a0d0c1638b86992f1cdc54e4c95867e09441904c938e660c8a5b9c2ff0641234e19087330a511f063e084eb0e8a2dcc4694c9187660c92245c0230916017a647c3a70639124e2c5868300ba124a646c351079a10545718c829917040407e87fa991315bc3a64c878ae62f22642c7ed15b9320e082832e98ff116c3214c7d847e2b0a63dc2f105c2025a635c55f18b52cae2bd87ef0e991dbe3968939146a2024635876f1655208646a882098d71d4c634cc79151120263a9880915112ace33c874890131d4c4048a7f101e209e39c8a9a901b203441348ab85b20d6c634480f8af61d32404cab30ea61d644fc8939146a1cb463d8a9b18fe31f434186790cfe29245448a91152e13ac64189c106322cac5398377076a0efc22d8a1313421f1c35682d90e0e2304463880f101222ac4318643083608d46354c838ea632063a08a8898ff196463ec75318f61d2c54d4c7b8ea631ca63cc741138131de22d863e98eb0ed4637c0ef063d2ace3a98ab312be2bac5b8cc7315352ace3a9872d16e2284c0e78981156627045ebc3c115a303d418f4ab38ea628d45328bd70eaa2b440e387570eb22acc53f8c6f0af61cec54d4b718ea61d543ab8759146a29945eb8ad1156629fc0e38c6f0af62a6c63a8b71076a31c263ac753146a29945eb875515a2071c63785650eae1dc426184330c4a070c2fb4ab3838e299451a81d103b626045098ab3077610cc26781a103760694061817298e71ce45444c718e762702637c72b0c5212fc2924c6d837a05ca55fc80f020a2afa635c72d07960f341a089dc98d31f0c56d4c6785720a12632c2470681318e3f1874a98c3030418f4c5f8fbe2b7262ec7e114fd316e275860698b304641a24c5786fa315a43fc87f093d315e0e7841898ab04542a44c538d0631462c5874e9883031c6204c4f8d062922559cab307761e0a626c5770e99312e1dc87e30f05312608a8342988f04f412f4c45847e0d02621c2c1042a0a1a620c1b902e530fe3a2813111ae2096451882495b32b644104c3d875a09ec1544c3b822a0d1261cc03700720cc261bcae3082d30d61eb87b5082d30962dc8c2498671b4c2ec87050a662304618c8ed111130be061859d02d930b60fa82f508692d661ce8b58985706dc614c0b1012d309e39c8976984b143c2954c23876a1dfa610c6e10d6e1c722f0c5e10a26151260fc111012d307634b873498370b9c04b4c1981da14a260bc05508a6124a5d0c75317413056340872685f7113c29242e985f60ba404b4c1381620afc04b4c1185ba303e2788706981b119c33d8462840b06ec0b541ff83fe02241024c0b837a168c2f94c0988e2027c237461d83661872603c3e1065d2ffe5ff809707f7056c1fd836e97ff09d45ff4c058da61bf2601c7d11009300643e849e97ff0fe41b64bfd8f961dfa5fdc57f0e9d2fe61bd89f687ff0ffc200809697ef1f3c2f387a097eb0f845094bf3844a086a5f8c22504bd2fbe39b89be97db09dc1b94beb87960f5c5f2836e97d303a45f3c5cd0a1a149a5f2c7590ebe2a725f1c30707f60d0a5c7c3e9171d2f862ec878a977306c41b78373036a2ee25efc2df012d2f761fe834297b7090c1fc833e96af1a0c5ab467d8cfa1d225ecc3cb08352f5e3aa875709652f562e683bb0efd2f4e1c58379130d2f461fa83f7012d2f3e133820d04d12f3638386431017202c4554bcb87ce0d0a5e4c6830e9d2f1e1218096977f160c5df4bc58f961d225e1ca8517831d044de4bbf81d205225dec27705452eee1c5838f133d2ee61618096976f0efc5dac22906452ece1148ba4905f238c4174bb1877e2ebe35f8782975b187c31481b703f52eae20283429753131c262877a974f091c1324ba5877e0c72421c843083d2d3e2c48b4e97471d4c3bd4ba18dc61e7a1bac75f06e92e7e23085488c3b18741004b9d8e7225525cdc23f06120d125ccc3f30f3d2e5e00a843f0882124a5cac2a10546133c03c4b938e7226da5c8c74115092e3e1f58096971b090c1f7834697171cec5074b89857a2e1e0da8096970b1d045044b838e722dfa5c0c2e50486099a5bfc73b136d2d362c58b4c96fb1d044cb4b7b85ca025a454c8e311512de6135837296ef089c18e4b758d7e1df25b9c607100f201c44f4b718efa1e0c3aa8ad096df179c2a34b6d8e822552414c5810295207640e88dd10512dae42f884191c621025b4c0e316912d9e39c89bc96cb0ed418f4b63860a036c18f4b618e8224fa578caf111512d7e175822b04bd210e18a884310bd2d762c080dd029117962f285a696b72bc44174b5986020c725abc58b0ea12d562bf868316a71f7c3a84b518b0a2d3e3f08750969b1f8c3a84b4b89fa18a25a4c5110199278e4f1890b00292d1e17b8266968b03bc2c08148917b) (ReplayFast.packedGroup 6 0x25fc11882291aa1354e0158d5181be236a630c2ff06820d14561842318c1353e369878687cb0f943c54d4d94ba1e0c3bf86b70d7a1d5c5144d4b8da634846a4cb290dfd351e1e88c569a8b1b343cf4d4387821dfa686ca031a1928d60048a349a6734cc2a44d4184e2205269fc3d117c1344e4d88d129a7b1a343774d3b86820d140df8d398182047a69bc1db039e25d269ac9cd0026002400888c89a67046c2f985449a6322844654d2f81961cd2696c2ff063934ae5f089ce9a530eec0d24d278f0e2c0e58185329a4b0f4420b88eb1a41348e27684e51a3519de33b874e9a431b4c3c44d1f810a21c422e421384261cd257dc00915f534760dd81c30b4d2ebe1dc8bae945300245144bb994ba30345dc4d1b8bae177440a420b84de082a5ffc00917fd346600888949a2f1f8c3e58a129a2b26c43c1877f0d6e1af43ab8d138026004400488b89a1b004c0088009118d33de07880df119d15ce2b98748998f0c0c114831c9047206c4114c9b91ba20fe18280df063d09ce27488148003000441f8272981b1dfc3c187550eae1b0c0044c018ce21d2a5ffc0110026220a5dcc77f0f061d543ab86c314512bee009801113c528d60098011112d28c61e585d30f4128b60ed8c8c9453004c00888ce944b1f8c3f08a069447213c41b8536943f0b643834a1d943a25841bd8966943b0df41c8898694332b6409a464f8dd2193a50bc1b9018e048a4fec3ab00e20a824e3c72b0a4d22664018898887310e442d87fa93570bac217498b84ee21f4009496b861e33dc00849498ec6169a490c92115f6252a490c5570ac625421bac30707fa0dd248dc30f061a12b22f2c4cb098e14aa2dac051016d059e287876302ce16d42f242e1873e0b84178891a82c70c3c288810b02c6033248dcb8f012e056c1b549118b3a1d8c4888919861a0dca48ac14d028a15ac09149138e6614aa488c763095a05a4187837282d305a425648ff887e14aa47ec3ab17fd1f062ae87c091db02345dc4015925a005246ec92311b9236e49a88da91ab23ec46a48cf9262233a464c9071191231e48788c69173240c45c48b1924222c2451c9291145225e47e8896912b249c44a489192722242441c8ff110521e648c887891c71d5c64d487789ba3032259c91d0965216e48d8876806700cc42d44418086110221cc91308711c2e165870a88cf1374233446389ba118a232c4dd08c9117e26a845e88bb135422e445f887a117a22ec43d08b912ce48a84b28027004c2594009801212ca008c01109650056514801491bb287c00a48db9462005246ac9490029233e51680149193271c00a48c793fa005245cc9ab002922c650e80149147289400a489792d6005244aca230029224651a80149107262c00a4879942e005243bca190029216e4888014895b12b400a44418882005221cc4390029110e22180148947128c00a443f887e0052222c445002920f642d883c8003225c0004839919e20e2438c8cf10e121b646e8c0090d3236c43640bf90d202fa43ac8d510e9165e4718596902f238c40b485591c62152400c8a3100120de4518890906b228c43c468b91921a2a25ec8c9097920ce46488c690632324458481b919221da105c8ed04151a2e45c868a8b2f22542cb44bd910612f2105c8350415205e41b820a835f20c40d74801906606ba05fc81b017d021640b808480032004000470b8f2e1a3438586f098671ecc6194c8b806e322a5ffc30717fd127e26c849e8f8319b43e04bb981262ee2026c035009930463e38c1099831a046604c9b8a1e326a60bc581182d30f635d8c3c98431f346104c0d888230325edc30717b51876059861c976f0c0c5db4109806e042211dc039047513ce26984f28dbb136436e45df89ae177a226c43b0899117e01d845e88bb00ec22e4c2f87fa3432245c03d0915304e2708c129857137c6154bb386062eca02fc03d00bd142626d85088a0f136c283450b89b6142a282c4db0a09047e01f811e824700fc091411d807e0472090c03f02411bbe27086ee849b010412645f389be17ca22bc43f08ad1bc627086f095bf111456f4631888a18c22fbc4df0bed17c626f85f08beb137c2fa44678882119a231c44108c51bce27086f288cb110423242c5858a331a3b7c7530edd050e01e8142831b06346174c0b89be302a58cc03f1631344636986409a1f0fcc3ee84349a1b1d7c3d242cd848a0b32685c05104bd2166434885890a723b44294b8981622e225efc2ed17bd342608c8342917709dc1b6487d8ec20db213cc279043520ae17680968ffb055c00087fd1055127e24f86dd10fa237445d4d0780a6052a266c05719aa0534266802500f934163c38d038ba61512680c11b068533fe39687a08b37166c2cc87a099fb132c26682a6867f00fc020833e99f70c1c1d58cf699f30c1c67bc76104f60db267ac057028933ce175843699e308d413343718d9a1c121b5c3710e5a0daa677c59b0b3a0dba676c9ed13f217644f54ceb8d821c8a674c05b016d339e37086b90e453396087854699c7138426e8654978f0d0c1a08111178d3386121834099bf0fc41f7809699bb0104021865499b70bd45bd4cd98f461e84270872d0d2e0d0412386ee99af100c2028096838b03ec0e24cd580ae02da669c2f5012d334635886af1505333e011825e999b13ac3834ccb81f6))) (q (q (ReplayFast.packedGroup 6 0x15546ba8b1710b933b63468cec8e0b202c3824de58f3a1e7c2e983cb0c0a2cc420e4de38ba61e726f0c6ad0dfd377e3ab85b90efd202e405863e9bbb0fd43774ddb8c7e37564598c05906e14ca5bdc7b318090f766e083dd19be077c5bd84309b8307bc6bec2f5086d34163aa877c99db0b2c3774b0b836e17da4f8ca1d1af9005e00b8dd513e9279e5588c8a9217143439a451b860631f200bc0171216146c32c86790cfe1a0c4f889ef13e62794232873d0e8227dc4d280f501de038c07b89671286279c4f1830317660c744c38377076a1ab44ef81cf05b22c2c2a785690af627ac4f6845b0f8e13ac38388c1119a23146188ad310ea14dc20f812908e52c2e3a687a70f961f844fc89ed0da6157c27586fd1b8223044f58b2d0a1a341228dc74f13de1d044d2801701de03dc07189e713c6376c39e89f706060c741da89df1286242c2b4851b0af627ac6ec89ed13f233b43db8b0b18fa270a6edc2170e9e0984132857f015a017a657ccaf026137663a987349baf07440984da98796226c698cb2d17c130ce41b88b298131f2c3cf4b658b821f843bf4afb8d1a1df200bc9ef0e82269400b87330a220c844f3c22f044e278a00bc9ef0e82269439e89f713d2242c00b8c250a56172457d89e713be2d941da830506060c9459dc22f095d279e4f78741134a37544fa873d13ee2cec4f680170a5617344b385290b06250c0e889e9184a172457d857f13ca16a42a7890b13ce0c1418184af045e0c941df8777130e1d2c56e865913e613ac3e386ad05b2181c5a1cd310e0d279e4f389c31baa27d400b85290b06250c1a889ef0e82269439e89f713d2309429585c915f61d5459d89ed0b9a259c0e8856913d615fc4f2873506420c7c315822b06ee1ddc4f8898715ba116c4f98ab50f8e0b645a1889293cf27bc3a089a51baa27d439e89f713d2005c612852b0b922bec3aa85290ad227ac2bf89e50b9a160c2a78b3b13da242c17f8b7316ca1cd418f822f0456277c0ff862b0eee01f44c389f10e962b7432f845b04a6097412d89f30a0a0d0405b84eb05b2335c61989f8802f37544fa8cab002d24263e5874c802f37544fa89ef0e7a27dc3a089a5002e242429384c508ae00bc55989e18eee0c92484cdd513ea005c4f7873d13ee2cec485856908c624246ea89f50ad227ac2c1894313de1d044d2873d13ee27a43d387e30f961d1c3ef89df13f233b45858b071385242600b8dd513ea223633c874a802f27946ea89f513de1cf44fb8b3b13da1d044d2890b13e2119400b890913d6154422d888d0e5a1d4c5b289f919da277c3db8d270da6317c4f94909967615a42a28549038217cc3e58318911b27944f7844713da1cf44fb8dd513ea27a42978551111a27cc3ef8ba915f61adc3bd851f16a5005e4f289ef0cbe111c6ea89f50e7a27dc59d89ed0e82269448489e113ce12942dc875708ae149c00b802f0a9e160c2b48b73128627ac44689c308b627cc0828ab50fbe224c447877f18462034453881b10620f044ef8c090c8618fc4b381db06a20adc11b8131190603443fdc3d50ff522364f5845b13da13ac331888d08de174c67688730f962b9c6d4879c9bab1ce44f74dd38e66149a6e8c5670a51373e2c085289b9b0e3c1bf89a49adb0dfc6b64dcb85b21abc6e4c41b1b8f1c1c6e2c83310c535466a88379137d28662b48af885830b1c164879e8037035c421841f0036286210ac2c1042922ee18688ba9b870c3c0af836e842b08541414c1b85f2306a6bac7b71ae9370622d85d90c7e181445088b29b7f01243fd4dbd84560c041d2831c97970c1c5e54dbb836604726dcc831109936de2928db58a4e36ce0168456983f16fc27b862881930324091424b99be0d041a1824b183d36c617f83449b5f04545974dad86120c2c21f4dab820603fc3fd4d6f820a156c428833299d720dc29a42f385e613ec67547878f0e2ca659486fc9adb0ddc1c78393072a26944c389671ada08c411489e31ade0c1418f4da98d9a18fa6d3c5d90f0d0bc61d882f09b4b288c1984da392c220fc4414da192ca03c44644d9f823214545cf4d9d860a0c0c46741c982a207240bf49178e0e1bfc27884e9122d366e1f08be11b332c2464143df8fae1d2a1eeccdf08650f3e1ef83dd01090bc6219843705e22f420d4c3cf083206a41b04d7b820235ea6cbc6e10eb61e726cac235068136062f38d809b2701cc0d24d918c5a09243284d6d863a0c9418283031ad9363e18288d49b1b0dfc1c189a69b1724ac51388149b132a0c53a87d91511361e36887889b0b0fcc1a14c39860a2322482cc391209360e5288a21124a20526c0c56d0c4535fe28987349afb073c45541cd839a10626bdc3df065d35e617f83f3068135de53080130012004446d4d7583b610626b9c6bf0d8635c652c80130012004400a4d199506294c35e8013001234626b7c0df1adb03c44f14d6b86fa35a60eb84189acf037c07888d49acb00dc01a81329ac70ed41e089689ac30bfc18f4d5f89a613643824d5d877e0f044b04d5b8886111439a45dd89a6135c30243e58bba0f926acc8f1106218fa41dc231064920b61e6841910ba2b844298b2d180e0cb41af83611aaa1e2c3c480fd02020adc104859502ae08ec41d882c9aaf0f443c54d5587a2348233bc5850ced354617f837706f60df4696831f133e) (ReplayFast.packedGroup 6 0x28143f68a6c9d973a444ed4ec98e7e3b1e39e89b69d8b16a47214ec38a4e1494071843e9d831cf453a4e8b86a23a2a75fca1306a2277275ec30507360c7c06f89689d7726d41a689d09d7300f402082669d6f1f2c3a54eb5979e0932759ca9f12813ac6506835713753abe3eb87ed152d3ab650387ed14f13aae1ab8a109d5328141ab89b2961304141f08e9716122f82753c9cf069a26ca749c305118d3a367468e9313893a361ab8e8c9d4b22e41ab88c69d471a0c3a54ea189c2137c3ce4e9f812e2f4421a81b70f413a764eb834d13753a6e39e8a089d3307f421a4ceb8bb21b4c3208ceb11653a5e1f083349d2b1cf453846418cb61902749c9a7069a2512748c73d13a53a3e39e89549d1b2a7c4d14e8b930a0b644eb4cdd9b7a005a628c683174f01741344b3980b609a24fac7b717c11c4e1d483b513ea0f4450741b98372047a06bc0d7009204d233bc56516711936184844089031efc3e38a94871f09840568264825f091c33c8b05025e0e3c1a083470e6200fc3298cab08c50e3e33c874f071e223412382cb0a82194c02184630902162c132826715861c4c6284541911a091c33c864d174e19dc3898266871f091c33c8e1d0ca2337423187310b162b0a097cb050a8219e43a7824719c60014005800f06160d141a081bf025e3874240826504ce08cc15e882a825f091c185834107960d1408681bf01f6002c58285410cf21d3c2a7888d0f4e338c3cb8c1d0fd61fb43ef8c1b156e01141c7812f14fa1cfc4da412f825e3a264db873d137d04be0978c6192aa1cf44ae412f9d12074406a812f104221846304e8987320e345084c6183a23184743ca091d031cf45084c6186ae10621c7c973127625d44b18969130225fc2ec8357071e379a60ec30b06820b2c3cb834501962e9c60e86f098b30c2c62c4c5186120c1c21284411c3608b404482fc974f1cc431583410f2e1bc2582c6791ca119de01e82470cf2338c70e86530e521cc431683450682356c0df82cb00a2025a2a0c6790e9e22341238ce305fe0d141a0803f037e19dc51a85411c3a194c3cb82cb0e5218b458380971ab6306c0288ab6946b091c17f8345007e19e43a78ac318a205042318ba70ca608bc11387291ab519de12382ff06820d140df803f0cf21d3c4468ce3018204640868b73063e31841158a350cee099c2408e1d160a386a240c48108c52c1633c824705fe0d1401f8ce3111a043408c8c61068203045b9822b063e28d433b8267037e1d3c2a787a707f20ea404b805b08c6387458386cd0fd63a045828e8595123a0e39e8a9c960b0bfc1a083cb1d0629f453885d916093a0e3c488f311421cf44aa8a7514d207442ec8af69d0325dc73fc73d12fd28d63e583fd079119de17f824706820d140df8c1b057a030418f8119111a19e4583840908c60ea433b87f492e325c451a4ddb88b615442ec8dda9b6f14342b285c11b6d34963da8d24986b0d4461a4c29836230a273eca5d0d7a1adc5144e7b8eb21d8c6bb4e7993f20e244c04e7785860b1c10d4d7f8eba35fa73ac38506c139ce25980110026110c22088b10bce15342a28571023939c60098011001212cc1888d5a969715e45a54e6f877a2b92736c5ad0bae180a735c2f505ca337c04b8e6982220d1a733c1150ad62cba732c1110295398e0a681b3029120e641c808497431f345d04e618b9e1af43c04e5f85560a8435c82869cbb07bc0ef80969cb71adc3be4e5987e610cc2188cff182537762cc859b1bba1e7204fc5e70fb21e7204dc09f0136181272bc15d0b4d395602d849085e30f7c34187d7111a0bac178822b07620c7419284310606050c1fa824d04bd394e190801f00bd39462b4874e99e314342b48526866333c41984e4f8faa1d22726c2f505ca0bdc3eb8bd1086630ac3d087a30eb622343774e4b8ad20c64655874f0fae19e42328e409c9323ac6ba4e47908e320a6d2c1050ab2116c6d24db99b72190a4f1c303060a278a722c1db17c204cc40688f49c871e2c59a86029c8314342b48a19165e38240e085270b3217ca59ec0f5167935266a487889c7f03443ff4c9381ea324c59e4e3d81d214b271dc7d315b938e633f87ed0ea138de0f580e9028d38d63eb8aea9c6707040914e318fae1d322eac5db0baa2052717c45b0a6d372e3dd8d6d03b6372a33ec57f0cf91926396875b0eba0d042f887a30c9219fc3774cff836606dc67f4e2d8a7e0d0a715c67f0ea10f6e1ed88149c5330c429946d78dae1b4440a4cbb965a32ea713c01f00560992712c023005e09925bdc4eb0cc62dea711c22d00e60aac1508693050d38860e88af69c3f2bc420d4e1d8cf2195270dc7970596102270cc66308b611ca2a5c11518aa152c39987990685385e40385329c2b196c369863e9a23196c6884c778da631da709c5d315f1234e07788d299ff33fc1a14e118726105a707c77f0e2a1e02706cc330a71382e27586049c1315242a281c101820472703cb310c0938162a5854919661ccc0e18d009c0708ac5d24b0586820d141e580fb1609380620e8dc50e0537fe3698da69bfb0f5c1964dfb88de18fc57388729bf314342924df781ce0c7a6facb350c092c0e22d8b029be719e43a74df18c561cd26f7c0ed0a52008c0a44ded8b72149a60cc453183109ce27882729bd72b9c31f4de98e4e1c7415f86f29bcf)) (q (ReplayFast.packedGroup 6 0x2bfa5f2c2f5086e2ddc58980ab049a236c117825e97b30ecc6e04a9f8e9a223437a87531d422f6430a877f0efa00f4020890709960d344818b5f0d8e12c4346879d0c122a7a5ecc74d07720ed42bd8593069a26b41a68ebb13721d4c3a586590dea0c64753845b15f622cc31f86cd0f3a17c425284b10b721b1c3bd4afb88b620dc55a480b8c7e14e43668de28b271d044d14329979a1bd42f4874d053232ac19482e5086210d42c9875307761e843088bd88b272f3417284310e9a0a644ed834d137e0ecc2bd8bd886531bd4446874d0a9e1d2c32c8785101620245f2875b0eba24cc52f8a2f148e2a3c4ed80170dde35dc3d184b50ba60c64538845b020a2d8429c86cf0daa224c4478c3110b2206c418889b0c860ca45958a7d0be213ac0d381b708e610cc025812b06ee2054300859306c1202e37a888d15f61d342a7874b0cb21e843cf85d30d9a1bbc258868d1016291c54789db16c233b62b48a7096c3116c0828e0d0c7d202e750874b0cb222343a686150ef60ee41da86091d760c642f88ea701123a7c1678b61069a27244ea880b13092d864d689b91306202e275845b0d5a202c3804afb811e241c49a834d0ea6240c3cf83b515f61bba2f4c3f30bd2192601f8041068d17a61f9874d19da336426f874b0bd2192472e8b61086933b61f98091171a3c7c396830b0f4214fc08f45e98e9a32242f48091171a3c7c669c30b023d17a61f98cd909be18442f48cd31a1d19261f98bd919b2137c3244bd9811602441728e988c930fcc3a58cd90c922d8617a8257012e07041a3464987e633643a6874b086a33fc5b0872d1c5a19225b0c3f3086a33fc66c888d0e9a2e6437784b1153f15a42f846f78abe0a7e27587bb1e490a665e6894f11f62b744ac829906ee203c4a9829f0f8e1eec4a2861512b90a7e5e68cab12962b744ac888d12ae0a64407895306ee1d2c32c8e8f12ba1d4c3bf877d0d3e0a7a14ccbcd111a255c3a68add12b21d2c32c8cab12963a3c4ae87531e5e2d8414c877f0efa1a7c14f89530c121e84676879c853f1d4c2fc84eb063216e44a8845b18061b347964299928a1d4c4aa874d0a9e25643a586591296203c4a984eb05321a7c356877b127a16a41e1893b03ae181c44d88a515ce2b4c18c895108b618fc36686f717b21e7a14cc94b12b2254c27589450ea61d342a7874b0cb2253c47d831912a2116c60186cd0f3e1e740e185d30be2129425885b90a0a1dec36383bf07860a6414f8a9f127607fc4a081d719ae382c05b8f1d113d300e40586fc96c325544a788fb16c218563a9888d0e9a2b747268c030efe10dc21884cb0c2a3772797c753111a1d3456e895912aa253c47d857b12a61f1c4a28b611c9a300c3bf84370862132c6eec1b507da0fcc7978ddd0d8e0bc47384f2f89621a343ce83190be12d861da8b609e5b1e7c3ce81c30be12f363e58bcd18c13cae2888f290e660c82794c227045e110a44ec5b303ae22725e6c7d70f962f3477bcec91d553bc62948527098a115a755ceab137d2f365e68cab1dee0bfc7788f23807e01041a24ef19dc23bc45b986790e8e1f2c2328f2301c603dc79488da9e4711945b9873d01c603dc79488949de30bfc33c87d50fae1f2c3c28253044e08bc115834506820f2c1fe8ef101820c7c1bb8f229e53311428d879915f13bde3eb87cb1d212f363eb87cb19563bdc7708bcd1d233a447904f27871225a2792c1d10b662276303889d0ed13a467488e9a9d7b0ddc75e4e9186a23a42790c9db06a2284278cc9ff06a227225e6c74f0faa1f5c3e5878505fe3c84113822f04562f341a28341007e0f2c1fe8ef101c6046418f846306ee3c64791cf2302f21cf45048a75132e2a0427586631b953c8e3d38edd1422291c53e8a8f150e3b6c0ed841b09d6198c3568dc6979b1e9c3e587d70faa08ac12382350f0a15a47918edd148e29f45478a871db629c4275845b0cc61ab45e64f23848e08d411587d50fae1e9c0bc873d14ea29a44cb8a811dae13ac357845b0cc62f32790c2ff0e9e1f2c19080e30ad203dc790823f1de33bc446d4f21958600f413242fd84c20e3c17e4f1f8486100c1a04ee18fa62a0c3c28ee09e1f27fc1ab89ac9def1f5c3c28f0f134e1cfc77b4c33986614da78ec875008a386278dc2610042099a78cc7d31e2f091c32a8653183a1bb42a04f158d2a1cd263ec30918f93c4e17680511e2308b41344f0f86ae1f2c7444c4586123112786c511018214aa785c6a9136d3c264da8357140d393e2c28e4e9e0f091c1a241b9818e06e2782c9b906ae282a781c2470ca23c061a08345037e386a77fc9b706ae282277ec3d90db61e2277dc11717553be607188d49b1f0c9418f8227045e363a77bca131d6e284277acb131de7089c11788909de31cf444a4b7786062dda777c0f11dd52cfe1bb83a9002e34fc1e88b3e9ddb1d6418083a906dd3ba64b283c1107e3ba418188c91b423bae11783249dd3259441f831d063e089c6d04ee78e7a2a0a772c51b11b5354e17f83cb07a20d0400b823f074e34b46a9831e9dc729f43ef8a789dc31cf476f87df1c762a7276fca950f962a5a76ecedb05b2345c5084edb933e1f2c4d04ed98766358276bca0905b2265a76aced50fda1f8c54a4ed5941a1f7c5084ed39d5e284c3e98a0c9da31fac3f78a0c9d9f2a2c3f68a0a9d9b) (ReplayFast.packedGroup 6 0xb4e2f4860f05a608bc3d3836918fa04a475f8cab1e32289400b88fb0cf21d3c2a7873d1e421f8409584eb15ea074472880f717b20c942ec83bf0c0a385c7458afa95eb3ba41a88b3f1ac63bba512c22f06020c741d48af491f72a7c47d8cab08ca3c641b48c7d0cd21e9c0948ebf1a3627146aa88f110621cf463b89db144a2f6268dc1291d7e2a7c1b48c7d11f632ac2328f190cd21e9c1a883e11a4223c44188c7717b21cf45088a258fc23902169ce91195604a41b4860f1aa61e9c63e8ebf1e3228946f189891a720b4c16d8df5118e2ddc1d48d63002e17a44e283e103a2157c500890d13f61ab470b8aad1c16346c36882710f121a2c4784e1791362cb470b4df599563c641b48c7d144a13ac2af81291d7e27143d3860f16261ddc1d48d63002e07441f080e319e22f642ec8df517c1378e5d98e931c0534e66558f1906d231f4094860f1aa628942758ebf138a1e9c6f188c70bd219a4356870711822cb469c8e17938a0f846908be1153e2c145ec4de38f4e2ddc1d4801707c217a433486ad1a96352454f86cd0cf218b412086509aa731f475f8f1906a2378c3fa812b1dd217a43348e171d1626143568391066a354c1e888c9002e38b61d48b769c2f2ecc61c8e029bc71f847484d5398fa3afc2fc83350fea0f4469cc01707522c4a63ec9d706a228321b4cc8515ba1f7c69c83691d2130161808016967f25941a88968946b197c3214721801e31f21b4c3691a72321456e87df1ded0da66f18d3915ba321433f812919562cfc6a282ff1e46118c33f874f0a9e1fac3ef87a70dea28d454e8ee314e2291c50888db0bb2038c5898b7304560da41d38d530e422f845818a8e95ff116c6024a3585fe3c8c231867f0e9e153c3f587df0f4e28d45b9831f04560da41d3872115fe129428785bb163b115c2954aff802e153c17f8aff0b523b0474d81db19520f4439e8e430bb229a257fcaff1c2e1d9458e8d5a9c2f129c25784570a2214aa57fc72f0c6214ac25384568e43091c780865486d33c8c33f812f0792385c2888aff0e4214ac22b84a7098e12fc1b447218e42174257fc4b10ec62b7c57f4721894e1794260836995be1cd41b483410486093c37987209c2f10fc25184ad088617442954a358f4e038c07a8891146a22c446e8879112e228c2ec8e2108b6385a6f1c67f1ca137760dd8408967f0bfc113823f071e2cfa6e5c515023215326e4c4ed0c09370601789129b73201c29c4c7f8cbe31fa6a2c22f01ee2dca69ccadd0fbe3182676c44908962b2247dc90f120e0d4447d4bcd8bb214ca59fce5304c92bee1a881db0f6e274c59f8af58e7a3c8230ac345037e0d02307ce8d1d6625122f4ca0906a2274a14cc95d069a276a094ce3b15ea04a414c8bcd125a296454a860f0c2a17a41da8e9c8c1f2f340948af5152a1d3414c8a0d1d620d4430789d695eb04a414fc73d1c762a0a094c299179a32ac3a5874d02520a7c57a8eff14120d444e9857b05fe28fc32c8a7509d615a457d8b7304a608ac1a0899707960ff46e54afb924e038c07b851b11292bd639e8128953f282c1a889d4853f04a45e686f5053232ac2f4829e915b27241a689ac902f26e41a689d4853f1d3439e829e865308dc13782210c86205c456429f8a9e28fc4938a5313a60d344db82f1132e1abc1948e4d086e10c41fa83ed15ea397400b8a7512ee0e1c14f43298a9e0ddc1d98977053e15ec53a41298dea0a645e68129124e294c54383290bd218544e983b5069a26da194cbcd02522a1c3a686f505323bfc50483510c1e274a094cbcd0e9a1d2c32c888d053232ac1948a9f02523a3478c831917b233b44e28afb0af6281a57dca0b08b61d4c2a786f50bf234e46a2879d0d9a18fc4598afb141535162e985f116c2070c6a24ced911a0c645ec87530e9619643a686f506a2275422d857b025613ac3e38ced0d9a1e7c3ce81c30be234e625284b10b721dfc3bd83bf0d8d33b637a8c030e0a1a7c74583bf0ef92f665028351139d04ae4e88351140d04a65e6874d0dea0a64094812b0c1f15a4307412b8e9a15a47544129979a1d342a7888d0dea0a64655852f0c1e3c3c782845b0252174c2bd85331e1213ac2e9888f1862206c44d8e190256382c3e38741134d04a66558299179a1bd4297860f1e1e2234782845b0ea61d342a7874b0cb21e74366863f116620d441b85370a9e04a470c84eb0af63c22307c7531d4222343a6874b05fe380c5ec831f06420f04129825b044e08bc12e8341068a101401f811f19ae032c39a8631094e12c434a807d0f3a183c2f84bd985fe1d4c5ec84051a720d14020823f0c23038c07b8d5a8c1f184430780b697b30bfc78f8b2319b2070469c4a9f86522f343a5874d0dea0a646558a471d56284479082ff1e3e2a7c591834119b2094c29f8bd916e52a7e1e583fd002e354454f8cec9a1f0b645f2c6ad06692a7e17f865917ca0c841158a9f133d2f962978bd9926a038c07b8ee4953f0b6435683350af629f219ac7c703b613ac6e44329979a1d342a7874b0cb2223437a8299195617a419483cb07ea0fdc1f68a9f126a29845238a8f13b62f441a682f5137e2f6418c857b14e229f422d810517ca37040228335024208d4687825e866b36e419a4dc189d6116c70c887318622ad2687c227045e0c6c18b88db169205bc258875d0c62)))) (q (q (q (ReplayFast.packedGroup 6 0x3df63f0874c949b28645264cc5820a2222532cf4f14c229943a98cc49e870c0c7a144ab89521bd425584a11b7a1b1a7b4c3c11ed13dee1a983cd082d3de60ed88aa9eef116c74e4f7586aa320a7b9c02f08ad26ae0f589aa9ee308bc52c4f6f88b614ca671c2470cf2338a7b6c0f100e6068a6d7cdaf06dd3dae0f5842e9ed3039c6b04f678a22110a7b2c30115a12966075832494a70f046fb44a994ba296433f8a5314ba12a452c84db09c21c743ef873d14c13d8e08683449ec308ac6514f5f84560a8a7aec3cd1ad535a61c68d689eb70c0404a809309560db41b78283031a083c1914f5987520c7a7a9c52b0a4e00bc24384569db308ac19246c981ea3b6235cc5c10c3d12a652c84a90d922ffc7a786b894bb297439c8a529bfb0d2c6fe46c99ea612ac25086c89ea7296425484ab1ea634627abc521063d3d560e78c8c9ea71ce462f8a5c9ea31e142054f4f8e7a294a7a6c8fb195628e27a5c7e10b8e1dfa73bc741136939363a08e531369340e5408e4d14e9331627084df14ca1f2c3ce4cc38e822a1a61fc741137d2fee7288bfb08c516162c2856f08c52fb63fa888c97bf03ec61f47a98f7a1ea450949fd95ce2cb470a8d4f08b2340a4c5cccb0f150afe15f86f091fb0904661429d84ee00340038bed07560a744c5836b00ea056c0068bdf198920ae3ac8ad6853b003414e89fd17120af447e81bb105524667608a7c91fb09dc006800717da0eac0d089190b96004a14ec277001a001c5f683ab061a01d40388013171e0ffc31789190ec206ec47e840b1cee0b2c14e869c93fb09dc006800717da0eac1868225198a27f403a80130c5e246473b81bb012d3d2647d8a8e9e8f281c50689ff142623ec5054f458d861aec0094f43845239ba695cd2b13a1210e06a81cf10853d062bb858b08c53cfe3e587531e7b1df4265877e9e77284c3ea8a069e732a6c53d87d915253cde54487d315053cd61f0832c9e670c0418f4d358b72172469a4bed875605843b1891b17d90fa61f4836a9e631c94261871e9e5f19d43794f2d85961c8a61cc303187109fe1f4827f06d924663b089189e4b09d4150487d8d2621f278ec1ef00d6069278cc77d1cc216f435b8d3499cb14546724f0f95120f5c4e94cbb9aea32ec42e4f058c2a0d0410d82c308111d966ad84af095a1d92780c83f16ee3bbc46d4ebd845208c446d4de787960f343d0875f002d330e186862d044a330a6d5c133108e0cca08ec50d15f238240e08ef1000a047235cc6c10d7235da4a4c161129135be4048d5f8b721dea416c351105927c614489f083b3012c0ec489d86aa35ba365c7bf1139146e006851a8cef143433b46c58d8a129c36549179abe245a416c7b51059348e2ec8de693e305d44f841d98abe0762676c43b19d92d862ac8b608daf135c69144d389b21b5a139c4d304e52c961a68b248bab135c2ea4439806e36aa00dc357003500ce019843898fb1cbc63e4ead87263af244ec3951139388e0038e228a37003c28d4d8b94ae362a4c5c30d13152e1e7918b868e4300343904c778cb631da67fc40519fd2fbe1768bee825704940954d3f8f6e34fa6aac7b51aa935461bf8d5091db02244764d739da23ab26b3c0e71acd2ffe35d8d72975f1f9c5d7464f8c56193a4c8c99117fd28a652e8a2882c703740b14e7b8ec239ea4f1c30113c521de021887688cf010c23344658086119277fc3ab034a067c039815f11213a2e53280091d15391e723813096eb1f7c5ba4ef7846a28d2772c2690576093275dc0eb1d6708bc19044ed952e3b4c71541d989da07642398823904604ca758cdef1d57398c0914ea984f60dca30ec05d029a125430e81489d4f1aec3be4ea18f761da274fc1050aaa375a74ec4eb0cc611ba74cc4eb08dd3296652832c9d272b640984e918cfe1fac3a84e8d8112015c091814a995f116c2ac8cae9d17299400980111121394e4d688fb1365393651f8e1791f629a26f1c50d14dd36be1f48373041e0a0a48ec54f0abe15444ad8daf14dd0d6622d888885330a6448e83591721346e39f8a989a170c2c4674bef845a342a23fc54d08fe151a211c4230ef52bd65f789bc925303cc07088b8923b0a64456cb9313790a664948d1b15ea11a414c85f90f0a385c2b488ad007e2474021808d19652c163578a8692532c146f18af508d20a642fc8785125222b2582cb051bc72bd423482990dea049472684631bc5393668d8af51c2e392e3a08a809c2f23ec6fac74114d1378e33c8247111a194c32a8731183a2b0e7918ac288c7010c2314d5399be340404b4d39871e017c1324d1b824a0a6457a8d1b120611a42fc878511590fe6183824307f20d0268dc90308d21bd44d9846311f626e433c8247111a19543298c1d0e622b0a658c8a11c1531f62928527005a03042224bd98bb2382a40ccae710320d0259fc3bb0b9e1e0a57dc7330a892bd66558ad513590f763f183bb07b92a7e1dc8cb0944b014413448ad9ca214342b4867908ca183e50c8d3305a712942cc8cf11b66149214cc2d319560a6445642d385a60d341ac89d885a726f41aa89a28533049430782d318c63b2414c42d385a60d3440bc74113a50b4e33c881711f63a9c092860f0bf2240c7254299853226fa095c369025232ac78c8ebf18fa0b4c4468a9f101e04ac47d831917b123ee33186d31bb5) (ReplayFast.packedGroup 6 0x1b6c44d88ef1cda372435c83db0f1502f62ec854f064e04940ba8bdb002e0f4469f837911ea23cc42c883706c214e465e80bd0356055c40e810897c71cdc39d89be97b703a40f48bda91ff110c47f4bdb8b9a2f6c3ac83af15ae2f8c3c087f7012e1c6438a8eb883d3015c0f481449fdf05147d8c1dd1f61302e1858c0a949f1924527834698df0ddc6374fed89ca17fa7d6c7591f593ace2c1897c87f70ebc1fd4bcd8b0629ba21ec43d179a286a6d8c38113492cee1c689608a83150417f8f23048e36c41a08615022a043409d81411f523acc32882cb0de23fb41138b3a9fdb091c6d8813b16e53ace3168eb308893fae69f89ee9fd31cdc39c8a8697271cec4d345418a822e4c39d85409fcf0f0c7354dc983aa372268fc4d51a3d3f9659689f514353f8e2dc85c90a2e3f4c39a84b30012004c00884449fbf3f7c3bf4fe194e234fc4fb4fdf8f02373635f87f697a717cc2a64bbb977626fc1c9898292cf2f4c4d2837b130525266e68967137d15064a482ff048e15046d8810d02763f767ed83209e83036c07588ce9b971d643be49498a822f0a15fc6530caa18ac15f4541848e3d0433c854091d7036407288b0905735ac2fac8eb1a7d0fee2e6830710561d643fb83fb0f0217d473e850f1291302e28a8119019a302c6e54fdb844e08bc4674fd9864208bc7784fd78e9e1d3433887f49fab091c17f862d044e3c127e4cb77063e3f2418e4fd38eaa37c25f3c0f517cd37be08a856b1cce37bc2204fd18eb61d740094bf389662fca7e7c4e308dd3f360888baa9f97091c6bb4fc98056233a7e3c2471aee099a7e2c05302993f0e68588cf04920d027e0c247068d3efe02b814a9f7b07d40f180969f7702a40ce4fb98eba17ac3ce4fb7816a141a7c9cf9312f93ed61e584189f6729543c04fb183d2025a7d7c0090022004c44a4fad875a1df26a9c0091aa530263a98c089f5707a40a280e501b2233a7d4cc1b156d1bb6376865097e32fbc1768bf1119d3e9e22985289c7b173471e4ae995d228a27d2c0b50e3d3e8e04b8cd71a013e867918cd7178d013e027814c80b301640f4814c9f3f17c43d24f9d80a6341c0a48b890056097a7cdc6790d0611922a0c6530caa1cc41a28341021a0b2c2a04d099a16342446746578ea61f3c3ce46518cae21dc3284f998cea1b8c32a4f978dd218ac32b4ccb8d7628a24b3c31319950e061c0838d06f2259a7cac7d10ea639621c0c9df070225a27c9c5bd0b9e28a27c8c731048e194c78d864c88f3149c23c852a9f0b17247c24f8f8cce2a0c3358a428ccf19b43338a3e89c3137c2704f8d8eb61b843d24a4f8486025a327c5451c12193c2f58a4f0a4d3e2e1d7836e9f1317242dc8e8a8c9b0c2c326456d8ada189a7c3c0090022004c4584f858022002400988dc9f0712cc7adc011002610fa7a7c7d117a93d362e485b90dc228a27a5c77f1e7a16e4514409f8dc6027a5eec30717b903e63e787530bce14342b285c10cee151c52e877f0c4603040c980f89e8b17142db8a289e77114c2964e7b8ebe0c1c39a4d0b8612342a739c03f00861522738ccd70f421e7c2f786e7012d396672c8b989cd7202456b4c5b8f8e316a715ce2b1e75397654487d514e938ae3f787d714fd31767158c5d153938ae3e587d514f9381e0dc836e9c0b1ef453c4dfd85b236ce0ed87c7083d36b62e08a4c99b7076c7038418823b143408e85488127024c66d4d8d81263d1214ec093053930a60498c289aef024c73543dd81260f726a9c0931ce534ce0498e7099fb024c6a942f181260bc267cc0931c09338e0498e5c8497024c1254c1b8126306a004c093001100460498010981b024c606496b812625aa63dc09318f50b8604982e08027024c0094cdf8126337a5c4c0931711335e0498cd687ff024c1ff4bd181262f425e3c093178d2e1e0498b869967024c65942e981260ba25c7c093171d2c1e0498b06812f024c04b4abb81262aea665c01706f23634508439793420e5c54e4c8980ea0a8467e802b034925c63bf8f3d0efa3d2c2db89710d7625825f9c09319f225ac0048d5a97532fbc5f988ce88a3091c33d856d1b3e11842f086530c5618b45148451119d29961d7882a94c304c46658e0a94bb1494016852694ab16e4527c5c9145129362928527175236ca51cc0af016a099a501c5a10e6913d63aa8757145112365dc85c50b6e28a43aa8ea688a3114427a848c93d32a6453e856f14e127363d387b51c562a52255ca8d14de27646f18a45173e1184255803f15f234cc2d085990e6a1494293802d1b5926c66788a68929f25f42e68a988d73180c25b860489c325fc2e585bb1aed137e2e685b90b9225c226eccf114e1136e1838344895718b439784610ace2e7c57c8d33007e166463e44a9951a19fc545409394ba3d3c53084db09be024c52787e10af61ae2049c4a914aa024c04a894e812712a452a8ce3139a12ac2aa81050125025633c88e08127025453284a914aa338c4e684dd09c2387411a84ab10a2024c74b89e890a3176442844a9895629947a684a88957137426f8a4c89431f84644409589ba137c5268f4f14c21f8c4468a5514ca12a404a8683147223ec5958a4e812b3d3c6318a60812727347a784a11cf629943c28a61012a024c501840b1bfa26c46de83a909563d6c3c04f818fc60e8c3be4f7f8b12)) (q (ReplayFast.packedGroup 6 0x4f6077850d17d214a429385b9044a0a9c672866b06062bec2a38e73087e04f41178c192086097c232864b04d119ae7b39012854f06dc2f9422581de05340a3803d00a63d9c087902c82c70ddc0b180ef064a0c7c11587330602327c50e416386ee240c33589631b620e443ac89831b9a16e42e48d130d7609ec7d687f705de0a9c1518225045a12bc03c8163205225aa335cc9f0b9a19ac395850f0fee1e047308dc2847b04243db80bd0a9e15ac2c081dd07ae08f42ec89f503ae31bc550886706a6296c515892f148a40f41df83a9133a005c69f8e4311ea23cc2d885ad15a62164450841b1cea0d7c6e482d102a23502433c1d710cd2a86550886698df27d43db81090ad6160405e854f03ba0f5c11e837706fa35a40778c6f064a08bc4f14d6983ae05d42ec83d70f6e36c43ac8ec51b9927d64fa8c271d6527d6084858113d609f62e680e9078219ac192831f04fa1fda4f5c1091159219e1eb87b710ce1062335c5cd01d22b5c3c1872d0e561d5c3aa85e51bee344a13ec22f0e5a244c7308456847b153c5e689b314760d4c81d897303ae08f420c8861163e1d143358a68847b25cc637837d060227aa0eec9d903371ce44e941098f6e02f418990470b0602545a98eb5209228e482583d70696066c08481dd1ad2217459689f50f6e0f5c1a58d6910ba2cb45a98a6b1a4229b20eec58316a602544bc8e4c8213160c0748c9f1c7a17340848511142e048c04481dd1cc6067c0ce8053206104262c180e9193e17345df81470e5e1ccc288803d00a6071c08488e111fe106411e825d04362174135827d10a63fc61af80169c9b160c5a980951c9a29aa0cdc58306260e341c58379200a005c0cd89791fe1412e4ea89d7139e23ec4e44a398b0601743418493092a113c51c50499d6a14346438a19165e07042f984a50b7236d66da8df8a08f1cec5c850458cfe1fd2821c14d1cc602c41004eb59f361d3a51cc50b011602d475a8a389a971ab46a54a1f8cd21ab42758a1ea0832ddc5b18f71118d40fe6ce8320a07b2ddc7a08325063e0c147ed4b3185b2316c598841aa0770f04073883f2073150419250379fb60c9281ac1d707221062819c73f1421294e64f873314a540c61e184c900f5407e0778f589ff30db480f8372833738f43ac83af0b9a1e042638c9f0a1e066c35d84b28337327c7fc829d0336143c22186c30d760022817c85d165a34aa816c303087d20ae3db882aa04f0f0464f85cd0e56143c8138d42a0572b3c5cf4fb79f6e1c7a4c3c99f06fe261a814c08b08152f8e189873f17c62a62428c851065d407e0dd816c9193083c464483b81d620ea6e1c6b71a25066e3ac83af01b20c3c0af8dc306e609ec13a901f0336067c03a85bd00213aa6187815f1d52004278cc7df1e321dfa5dec2291779409e3c08e7d0fed3e162dc8f84a04b00dc01c8332a04700a422b4f5986023d62810c7b70f5e283a80fc1b508151db6180876ca03b1aec008800910f1270e1eb83d1138502f602a80bd202a31a280dcef1005e14a280cc22d1121405e3d3874c80ab02f402a901585fe3d9c5b390129ecf0174029803d01de0c841138f671de1404e077814906423aec01f82271e5210fc29450118402052a5b3c0db021a052202ac0bd16ce37cc02a900f936a37be3a08a7480ab2d9c05e8def11c232ac02a867f200d37be5b380bd11c232ac02a8deea01b3a545344def8cfe1d047ee4055822a01542868b9b01ba37ba68dcd1b1379327e0748c9e9fff1a047ff500b81da233a5b3d0090e822d9a324c05d022a2e6c08a850d16ba37ba26dc03f00820234047864909b61022804cb7f1509401e7f989b8a00b3ff44cc500385fe2c8c1a080fb046a3832800c3a5046208a477885110ec9383663f855108b638327fcc0e91ff125e64bc897b11f625b27ffc50109293ff64c9898d11f6266a67cc6cd0f1926964d28d3f13652e1e1d2899e8d731ae4555881480ab045467c8b87029201542324db186fa36c27fdc3a90639015602a864c970f04540a4814701562e1a7fcc5cd0786271c3c04dcd86ee0e443bf87811b9a260a271c4e30c0d3fde399864d18a902f62c180bd16e13fd6112825f05be0bb404b40bd8b0602f27f9ce5313753fc64d9838d12e53fbe47d80149fbb340c5414e4d94d239345364eb98486097a05ec0bd1d713da6113822f11b93ae653d81e98e7229d2084c1e9021102f605e8da787b6283a605c227045e231a1edc739141102f605e82ff07b6043409d8fdd05fe1ce41908bdb844e08bc44a4541844e08bc45843db817a15041ed8581151a1edc17f854f08ca29145ed897d03ae302c53785d908b603bc299831f18622c0444d88ef15ee27d4693c7131531302e17f8b9b1e82302c7ee4bdb950a3da440ec73d15310f6e2c0856b0a820fec1ed85d90e7229a21fdc73915010f6e05e856b05fe03bc18f854f0e723fa451f8a6907522c0c69f8016835708d463f40bd817a2e2c4d3415780a603947f7410983ba025a05ec5410a9e2e0c4de8a5b145624bc54685810ad629145e6845b0bb202f407d8539160223bc69f8017021225f41fd8d1a8213116c2ec8539160223bc618889b0f6e075c7368dc90d72369c3c58efd0db20f6a05ecd1b0ad62f342ec8541151a1604522845b125e28ac52d87b70a9e02f475981d70a66349c6188b010db2) (ReplayFast.packedGroup 6 0x3d1a598c7c71661359e1848f0498033c8c6b3456f980215ba672c3a919c926461d789909553129c5544ff58ad241227cec0031f39210e1c688429dff0a7477f4d058fca3412486c3af12193a4e6008e9290570f4441541578006055a7aac00d1fe9347e1be8f54939b1eb44e641598616056251cc3ad147100ee01d8d1e9833160460c4fff80b63ffa6d8c1751b612ef61d28bbc9d530eac7544f8b8eb23e2a7b6c3bd1ed924762ae891ca03f1eac5f04cf583ea33d263ec03f18f9252620789489f0b17047c2501d876a2dda76cc3b11db13e063ac8f80a02f13248114c3985fe30e2809c03f0236025a6cccd991a413fee347863096a31a0c5a8456f8ade2232269c4d302020cba63bcee715292c9e6908b2718ed2fce4c68d8d203925c61bc8bf30fc20ddc1c6838b12e127a63a185f913d23a427f6c231194536ae4bf80df1b553d9e1af823b841208ea754cea90ec200427a3c243049e1c9439386b70de52c363da83d106fa2c3278cc01f04bd3c063408c1b1672090c1304159822e05640664b398d02306c59c80969a1331146844e278f5a1ed454a4d399c4e34e2772c5c50ef534166a685c50b6e28a473e8d0489df0da44ac44e79a9221744318853165a20cc73a878b0e0e05540d684ef09ce134a712cee51c493b761de80369d8b015c0a64de185b23782758c2ff1d613ace1188229119d3ac66f68f049d2f089c46d41d38722074c16b841a8b0b0efc5d98f41063d15be12386791be615bc2c28e1d057e30747c88ac29d2719e46f98585160d03163b68ded1eb20314015844298031fac6004e61845e225a5c3c3a9170d39361158227045e220a14cc93f05320d6c4de47fd81fa1ff26fbcb351c1536ae6d5897e9bdb0c047fd4299853224fa6e1c99d1b8625f26eec3d713b511061d38f0080730ddc1c98395088200e46b6429985320da44dd4dcd8a2a04642a34dc3853a33da6d5c0f111b5138e2718722841f005c17f875907523bb4107836c99372ddc7778c9a9b473a4c20e4d69845e089c00a4d678c2a306c12f4d4185fe0c8411782271fb6342408c851518b203341638ddc99f70f4400b420f9ac2030c69684db0056083c6ad436384d60d8a01ccb771b7a0c740158da2806f2ddc192831f045e08ac1828882806b00dc01a80391b55339617f8f5901863f225adc391083e2d6c0bf4c9f933a325e17f8e0298df3f6c1914bf38eb2005a5f4c227045e235257dc3c11b1e0f045bb8d6695431b4443f4a5990ba21845708821065a04d411a804504c5294e082885094731aec13d82a293231d644c88f1913ad26463ac8307121a3e2c4cd81610fbe398472d8990921b1d64486829d060e33ec7c5816117e5248e33c824704c124362e7813d8d861e02084c5d70f1502f608480bd027a2a8454d413d8212325c05ec0bd021227745098a7f0ece04f44e0890d0b062384077901f15d6294c80b865913f21f7c4c083cd06fa2a5c54481d712460efc3bb89a11dba14b429386ad0836111c399885f064222a44fdc21d0c69248e0778b63064a0c7c399830320363064448490d82122dc2112cb7716c63bcc52c889082ef036c0758890827b3204084c0bd0212248c51c8a7d121a26d407782251e561cdc53d8583012a04f44fd852708ce05da51cc109017a24344da8afb14f6160c04a8b531d6a412451c89fb03b92bee08481e895eb03ec5a049fb924603bc7958305060623740298eb0921b04246f7461d860a036c190413d96ee3dc45b188dc8213042409e8a110e6e2a8450741778c3a3f6209ecaf5021241041bb80ef121e3cac05e89c51ac63d641df89df13120f840bb813d1716149c50285a90b923434343890d012a2d4c75a861d1e8d24362ec890d13f628048108a0f17c2154c47a88f31c86216445081c70396075473a835f0bfe05340aa826d00ba205427289fe82ef24344fd8a010a9e160c2b58581204228144ff85d917c223d44798859114239d41af8dc902a2055413682710d7220540bb8fec95eb04244d39033021202f457d8a0515ea160c04a8b531d6a28e47a34b8b8a1e37b257dc56b20922bd60848b8a95531aec1d6827b187a0a8c1768078821304244f58aa195d64114470461d96ae0174341861d032a05324facf2b0a4d27ae33589e18e6e25ae39e8a848cd73fa454c464b86ee11041928b1316ee08bc46d444186ee3ccc6b6422581de15ac28685290a4e0894262896b032a17442cc8ce50cd60c041818afb0a8e0f242208113183208042328bef0c963c4a4b5c50d0a520c945898b77045e39cc21f48678aa23dba13ec73f198508f672890450631058e5f18af4821302f408481630b0602545a98eb5209228e480380ef03ba1ccc5758527203627820eec0ef1ece404c2888fd882c704243db80bd047a058c4f580ef03ba0f5c09e8f5904fa0d4c52d8a2b125e409c537897d207a005c2ec81d7077e34fc4ce88f511e62b4c45388591142106c1af8361059e0b5c16c82d104e2054454986b90aa2291402e8b450d0203ec13382351d2d09f64f580ef047a02f4084816303ba0f5c3db827d00ba2d140a680fb038e2d0213ec9eb01de3d6411e813d017a04240b181dd07ae09f4153886714de20ac00b48678f6e0f5c0eb841910c22c7c42e8b2d15c2118c554874510ce196451d8789065a199436682350caa29aa153cc2712f9))) (q (q (ReplayFast.packedGroup 6 0x143461e8ff4843f164c4e9421585b2088c42140c381860f5c1e58b8715aa2fb410a87a70f6a29946a4846c842b030c3ac83d7079604945c3821f06ee1044209890d071a25c424583d90b9a08544c8878113a6273c4e884eb0d3e19a42ec8b430c090f664b08b750871087e1e583d701862e1c092821f042a205a10fc3cb07ae030c5c38bed07b232ec6a4821f08db2b741eb89d714da11b453c421f9a6e122c3ac81250dea10e410f8c8f102d32ee1e583d701862e1c5f683d90ece1f843ef8cbb14da3b8c4eb846d860e04bc2368a8a99771f843ef84391a6e122c092821f102e1f7c3f08759191f0c1c097834303720dbc1d68979a00a265210fc2d9083e006c4308821043d10e64b9896512ea04bc4bc421f81aa210c09a81310446087c0258a2114a210e45344b8793460c1c62f8c65200e2e1a061c767041e030a61ec7e11b5924361c583911346258c10ac90d060e1d642e683af1f161e041b681b910fa08541a44bed824a0d5c1b4820f05322e1e6a489b493d3153458c85a6939b01546ba841914f6073c4be85651679262e07a8e6f077a364c6ce48818602323a35ac0f701c6233a353c6b50d4e220201cc039115f25ac54c4819860e40a23d6c05506ae34244de822f01ee0c823c6cb131f91183e07b80e30e42233a1c7cf07048e19d408c90131fb60e3a305d0170a5511b622d85d90abe1edc0ed83cb06820d0c11a80fb0a72224c4478c31101a20c444d81330c0a11b432145e987ae294a245d00b147a402c2aa8a3a86d3103c09540398072330c39f803980aa049401c89bf06d215a4245856f823a37cc23244ef965a2b844c58c06891715a44e6850d0a5e2a1c3c2840f05fe183c3a7831913d22cf432c8a9512fe073c2458fd91be63e6c07b80e3151e286446d86d30ba6182c5bb8227188a08fc6fc83cb202e115c3c684c711ea23c4569883308363784167899f170e359c152448b86ee0e446968b131d7a267a1b4c039148e2a1c4df8055081e29c41b489db1e42030c082848b14fa348c1bb864b047b2ddc11e448b8af63a446f98e27152a2c9c5474369807226fc5388a47150e0154092840f0a36122c53e84ef06d215bc4bf8dab0882005c7f083d111ea2b4c3258d748adf0154092840f09de0da42ec87b70ab205d4415812f002e2a3c6de845b2006267c71483cb10ba40d2277c785152a2fb47a4448b807226fc5388a47150e01540928785081e15ec74890270ade389c3348a8f08b61b4c70a8ae7115e23044778de11aaa33744cf423d962603dc46d403980aa04943c2840f0e7a26dc49380390ad2143411e8e51063237cc61e86591f362a045418b2f1432047408d860b05fe37e48198819188a08fc7aa8dbd0812022c245403989de00e46b644ef94d201542778a750bb21e1420787ad1e1e17a465d47ad94d201542778a750bb228fc0928785081e0bfc3d6897715a20e9c00b83d119760da45f68fdc8f5b17642ac87ad02ea3884097889b150236666188f6e89df29a43d681250f0a103c2bd8e911be62a0c54084ef13a63c3c2f48d9889df15ec6f98a81147e3a445418663124e1e1417f851b103236f427780f701c61d9240cc40f132e3b5c40c4039860200e2819ca5d1d8540c61eb81051a4540b61809029874e2b426b3c2191acd409e8138c3d1375409e2bd82ff09b630f43908fd71e563f627ebc0f701c60052307c5690c1e3f5c232411d8ad20472307c5690a1a183a805c55f0ab2299a7a3c22b077a3a5e07a83249bef037480549f58d02306c5e7405593ea2a1402a8bc09bbb17043f28a4d158e2fa62878e7c96a700bc21f4af18e7e2a524fac40f0f0a27d405e8b5315e23dfc5434af180aa27d43a08af096a701544fa873f15e12d4680b819c95f703b400a404f81da013a578c40f0f0a26dc05e873d1efe26fa4fac05516da24fa4a1cb8b0b821f9473e89c7158d185e578863480ab1e1420780550c2e24c407780bd0afa250c54c85c113e9250e4b5861780aa1e1420780bd0b0603bc5758cab03ba1ccc29389410c2e05324a0c05d00a63bc2061c0c31bb913be18f8f470641015602a878512b625041eb84ef1be6255c747895d16a625643da894312a63fd44a88cab1d2d250e3f08b51063225544a58b2712a113be2a7857b0ad215fc4a9895112961edc2ec8e8f12ba2bec49d81d717d2250c4158d3f1bee13ba5f4cded1eb2038c5f4502381ea17341e085271efb1ccc18f40558f0a103c7be90150afa01527bec78512b632ac4a58e8f12ba317c57d8d4912b204bc4a98ff512ae23ec4a84d4b8f6a352a77cc0f71df13a5e47d894a9a9315ec7be4c3d8fd6203a40cc6d30f5a1abc37f8d4911820f2c40c48bf8cca197451f483d845e3a5a36ecae110a62cb479a835f0f120adc3448c3d0dba20f445f4d5d848e0d22551c37715463572810c69b043218c26e1c99d1b863d8267bcb77107e33dc81b4ce59a422a32464c3cb07a2005c6728eec841f1e1420783cb07a2083a061c3cb07ae270c77683010eb20ea46f68f5906da00ac06188c89d2700240098d5a97db3a4c5f64f679c9a0c9261ecf671e692aa661e802515513c164ad903d137939163db8e44994b094c782434b86963292581c5571605210e1ab88429b63103c6d84f4f8ea63d3a800c4c109861e0a35cc5dd0d713d1e18b90009c8b15547224f05848e) (ReplayFast.packedGroup 6 0x32ac00040299a0a2a4a000c0c31786030c54280c3062a0de44ec83d9028629ec01c8a4514b624bc515876700aa1e1420782bf002e00a44ce822b000225f44a78ae50e5a3f7a000c3d70abe1edc0ed837d1a8e2174430886515c2214c59688751142301c79a835f0f161e2473680fd04120acc344838d19da1b5c0008aad0cd2134c023847480530afc00b80c3062a0de44ec83d7005214341ec814314f61edc5228a5b125e28ac02a837b139a21744308863165a21d4419878b143e175c1c643d98696015218ac0c300720f044be83bf133a0ea400b871306ee0154522814314f6157c3db81db0052296c4978a2b0f0a103c5428315206a2174430886310ca208443a8833114239b450f83d9071a27621eccd41019e03dc0718131119e03ec5cd438d965a1edc3c4878b15c2157c36e8f35180e197c77e863d0db208dc07e8540862b00e41d48029018601540928785081e0d444ec82ff0f5a350407b80e30636233c5cd823f1faa046c69c84090d0a022c02f8c008287030c014852f0072050c6828a931bc6159459e897d0b8214946db84c70f021d6400b83d10f6a01541a58c5710ba0de41c6414381860c543da8a930f4e015401c83c1005204943c2840f0b8214342b286771b6e149460f831b094e13dc2638143175a022c17c82691e5e1c8a18ac0c300720f044be83a9002e1c4c014893100aa0494207831518ae217459685c10a1a15946db90330a4a12fc26383d915261f9460f8bad0c3e02c42e98cf90e450f660618039078225f41d480170e26015462b885d165a00a43c2840f1a422a347ea838d89de276218ac039075200a429780c3126201540928785081e0d444ec8de31a8217042b2831b206608fc7ea8eb11a721ca46ee868483a70f4421c40bb87520de2014c0c3150a2f040618a85148a0154537855908c61e144978a2b00721d9c092840f005229ec2c681db0f6e176405d83771a4e0ea41df83c1002e26744be8d3f062a20ac72188f511e62a4c1a885a915a620dc45089d903a6106c17f82d1071a2a3433a8f07048e3f5463e8652871b17642ac865f08b6376c29c86d902061ae205dc05506960de42f489d8805300e40618a4500aa29bc2ac8a5b125e28ac0928785081e0afc00b83d10b8200a43f28d0517620ddc1e0899d12fa073c1c689d906a204146468c8305a20b5c425884f10ae20941af8361026604c41378151017636fa1c6c7e50b8224c417f860f1e560c84295822f08ae1af427b8ca50682185460d8f2d081100a601c85c1057e005c1e880c314de015454987b5062a0d2c1bc89d919062b8442e8c57154a25f4115848d01ea324c572861b1b3a244c01481a486f30bfc3c6434b86a21e3417f89d8862b030c1e88a45150a19a43da8039125e28ac02a8377077e0f044ce897d05b21ab40e784e708350afe01c80c306020ea43c6429981ea22040cf815f1fb5030e01c8785018612847fa40d789d6336a061c315018600e402a890d0e16005c15f838d01ae1edc80740d78dea0a64245897107b20de436881751bde076c6ba885d10c22b844298b2d1fca208448283611a560f943c580d70b2a0d2c36e8c07046e1ff21ecc9b3136a366c4d1438d8532122c1ec846d071a0de436881751bde076c6ba882d205d0afe14c8463024a1c8462f83d908da0e341bc82bf1aea21745968d551a7e1e2453586cd048e387215fc4630f0a28f45338a75164e29dc33c888d048e387415f8f1b183a23721c6c48b135a26d40ed89a5166a0e32385cc5f0e151b4614c821f0b26041452986d112e91c2e14c848b08c6247c385897112f229b453c8a5313ad25c64b889c892f31c2c1ec82990b26403c0ed85d91c16226c5968abf1a551c2e3ac8307048e04bc4468df318ca3f8c70e83af0e161e024b8c48b1476294c51e491f9fba39dc3a0900685330494207835705323c22486cd490071211654188438e8226ea2c9ca690e8226ca18ac0390f0a35247fa803918be0c522a0c6d719da11ba22fc3a91eb2104e290877e862b015401c8d490916049418a8a4314da29e42ec845f002e104c69f836911e6146c41b8fd71ac20f040978f6f1515117e7168fd71eb10c5601c8d4907b2030c02a840f062a005c22f8a3b147a34fc0ed88f515a6150464b898d06f60b6420d45418256366c4e4445f9a920f64245840f108604ac2a08637108a164c415845f14d1164e0ed840f02563ba44168d9b06ee0dec4b980f5006d117e27581db10560df462b8a4b1436247c4e78cdb10ba21942c985d7165a228422f8789155a21c45504845881e04ac53389d1157e217462b89751546326a2a0c3d91a0615041df822b17662c4c19280f711622c9c451484388c61e1464b85410cf22c1a2a0cd0312f219a41bd86ad05b2352c19a8a76862b352424581250f0a103c3ac83a9060236f47168f651bda0c54589822f02563da42a08e61110621e42ec84eb0722336a368c1cf01aa2c922c9c66909d6157c62b837d10ba218466d8ae110a62cb443a85d71e6a301c1af878908de03f410486d119d9136e349837288db26ec5368a7906f210e2209c3d914da29e44158d9b12f6104c4eb44399c9234fa209c2ff17ad10462dc8d1287b31edc3da8a78871b26cc5ec89b4862b34b46b084db1a76083430840c3807201541e880c3002d088e422831481871d643c280c30ad2)) (q (ReplayFast.packedGroup 6 0x2a0a411c1b5080d1f662e980d78f8e035a2b6c7d909fa179c2b647fd948e287c543441590ba10523dbc7bf1c0911c641184708f6b0ff41a047ad85fe2af23c6c2ff1e450cce15983328ee70f0417f8d6101be3bcc18e47198b8a1b0c5d147138f9e17c22efce0b0096177a2b9c6830ae51c2e2e98b168dbb27b41e689d0805300a453d46d78cb6245a2efc8990bbd1b4631887348b9f1af42e78ba2813b027402646b98f3e1dfc2cd86a59e7a1df4346867789660044749406f85fe0d0c08c806e8ce3022c78f8cd3149d183e3418e4e8bf72b744dd44fb8ce232da037cd0114522a4c6848fdb183613ec0378051064202dc07881fe8beb38ec4eb433f96460bfc6328c45067e032c08b87350c6212c434a8f9e89b71a54318433f82ea0bfc19f8c451ab6136c2f4c22f16e5150617f89311a123e8c1178a2489eb306c67444e78b462ae226dc0f11b420cfc6ad44d384560c8a228c2c50f3d102e1ad835106d227621ecc26f06bd074e113832283031d8426d4143930e0e4c5fc40bb8e72000201ccfe9000300e40008a8480ab00e405d89d907ae01541a88474800300e427387670f0a103c1ec81430b9229542e0894f09ea00044ce86bb0efa1fdc3a089bd03020df400b827b05de3d7a0c0c03900aa02ec4ec83d709ce050c2e08a7b0e8226f41a88785081e0f642e484f514aa00044ce86bb0efa1fdc6ba885d10a61aec177822b054628e41358ff08003000401c8055017627641a883d709ce050c2e08a7b0f6e11d453785671bc6173469b8767129e16a41ec8391206a217442f8ae1105e074c0c18181019e053c2948453081603544de440b9b3a0c8c7ed8acf0199074e01c80010176276402a835107ae139c2e08a7b0f6e11d453785670ece253c81a885d15c211445468a5b145601940b3c067065a0cbc11c82371915050e01c8bc109ce0f6401c800100aa02ec4ec835107ae050c53d87b708ea29bc2b38df9089e13d43c0877f0f0a103c3fb87191c1e39f40e9899d1bc6149c06781db17ce038c4be8391206a3f6c42f882f10ba2cb43c58a590ba617ec471814f02fd050e01c8bc109ce0f6400080390bd21e042bc80bb0f0a103c0a1854112fa0e441be899d002e1aec36183011452134c0b38007045209dc45d840b01160b7c5ca454199262cf42888fda8287139c1ec8001007217a43bf87a71a0a2a4c3c08579017627641eb805506a2050c4ce86bb0d8628a42878b3d12fa073c20c885d15c22cb455f845119c9050e27383d9000200e42f4877f0f4e34145498579017627641eb805506a20b6461a885d10c62b844198143151a2afc228ca6f1bc640aa0a1c65b02850f6601c8bc106ee00e405d89d907ae01541a884e700020ea400b83d90b8211421ecc0390176276427383a9002e0ddc1eb805506a200041ec845194f61edc8188d7514de378c42e856709dd0f6602a803909ce0f044988001024a103c2bc83d90f4e1ed4549894309fa2d2c07180f70c3e2eb40db80ab13ea233a1ecc0010af200e405d89d909ce0ea400b83c112fa0f5c02a83511a8e21745708b2d180e320c3c580fb14de378c66440bb80722a1405d8bc08697053c2e988e2817700e427380bb12fa0bee1e08378817700e45428451178200e427380bb193d074e17d8fde81770f6401c8a7b00aa073c0ba839101760d2c0e983788957155458a41d385fe00e453d87b709ce24c400080550e260ea420c801710ba074c5968a6f1bc61e2c2e98dcd0a8e046c0b588e3094229543b987350c5e233c3088fa6894324c46fc9033089e13d4574434b8f6e139c01c8931000201543c2840f06961c4c1d48681095629bc2aa85d90a82390c16785a90942089c7ed8511206512ae17f89311a8203dc071831b119e3c0411f86148177139c01c80010ace29bc255882b0176005a255c0390002159c53785d90a9e0e4437a87b700aa073c2738a5b145611a41a58713075215043408017059e0b5c69f84a11c8623cc4788fdb063616a42d885ad11421444302852b09e612244428ab710da2a3435282710db21a2a1ecc4e700721e1420787f707b226741df8bb90b92295427a8ea687b300e41c88379007229ec5498785081e1fdc1ec84e70c7a01540e78327000211a41d48541002e2c3425543d989ce00e4000856714de17d44ce83bf07b22ee44158a55002e1aec7d645f5807200042b38a6f09ce18f402a81cf07220de42a0c7b709ce00e438983a9083617d400b445180722a1427380010b8215e42288a9312861f9427e8d051696187c0db8bc1007224c4000831b1e01114601c8a8517821ed4000857909ce170402a81cf007224c42a0863d0c1e0d2c1bb83a90836005c42e8b0d165a1e2454686cd0412091c22886508c7b0b6464f460f8072139c05d801700aa073c3da8541083a217459682ff000200e427385e90af217044988d550f122a3436682090e6a144433d8d910c223cec47f45e98af2170417dc72b05f613d22ebc75907521e022cac09d05a201322a0c0391192139e01c88ae89a724c4819872b0a2218447598ca289430bfc190826101ee038c246c23f119d11d6082855510a111b654a84398e7e26ea204ca8707cb1cfc4db438d9b662dac146431594ba14942278f82857f0054114899a84131cbc316903282871b4c6f040fd8e822a0a061c73d1501011e39e89968073) (ReplayFast.packedGroup 6 0x5942e485b914aa39f461086e11f6d05963bd8be9062103c63e689310ea605942dc8a551cfa1b846cb871f0bde306a04fc5f912fa276420781250cb219d43408a8d148a027c2c68a6f020a116c0ec8da5046e08e42fc87cd1456296c497875312e22afc40f8e9f019e034c0688b8b0ffe39f40428ba3034e29542f88d96813f1f34498875302ca17242dc8a551cfa1b846cb877d0f3e17bc1d48acb18362142014ca930f9a073c4ec8a2b125e1d4c3b38785081e29ec01480f1158e170404f8e7d14de143c2f185a7029e05f400b83a906ce26f45d087a301aa2a343868caf0c3e15e4522417d839e0e4468f83cd065e2124570882f10aa21741ae841904de0a2c3e4817d11ee034c71f428d808e22bc14689190b56173c33e899e8fb3157c530467d872237f443188330f8e32ac3fe45cf872a16cc2d78cab131a1bdc35489968b5f1abc6fe8aef1d4116ae3e3897f12c20e4c6fe8863106632ac4b68a1f12ed1106407897485f7258c14fc74112ed0a36457828d1c762a52146c29f115d05e62b48a66814f096481f40638f3e247c3d04047814e0bec02387530f960a343a987cb1132259c56e888d12123adc2a786590d06018c4cd8999131a173440783190ef626544c9869f0f8e13ac22d8c030d9a0266604879d07961f62031ceb70d0619643e5888d0ea61734407877b0d3e211416c900f0f8e37f4220886310661c1c2758ad4808f011c17d80631c76334454a86ad150d018e17d80a7081e32ac71d80990e521cb4395875f002e050c48c848100c619f433c8f031119018e24081db01ea3f64190854f043a089c1178c7705b237f41c6885f10c2218c432827104de09b44208aed104220cc450828f1aca1ff42ee89b10e7a1da40bc8a21112a16bc2d58e0b01722b2403185d48133029c17d8e3b19562434240809917760cfc57885cf08c619f433c8f171119173e6fe886310660b642b48df30b9d0cfe4d689bb136e06b66fe8dc5143d026617d80a71c76243424081db101e32ac193881905fe1e3407a8f2b1fb2005c0a183210a9e15a410e833f0796335c20c809910ba217c431885315da20cc63b82d90ffa0e343b4827104da1cf40bc83610b5e16ac6c181ad01ad243648c82fa8cfb110457882d91bfa218c41985cf8e7e098e5238263151d11064d689bb137213ac16c8dfd0cc6371a17dc0a7115e0bec5e143118b1a2932131c4eb0cc61c1a053c4410ea6029c3e5828d04c62df44c142c18f8e329a131c4410ea6029c3e5828d0f0a0b04131821e85830ddc735426388821d4c05387cb051a299400b82c1079a17343e58753130e0c440ed82630b26323416c80fc84c70f3418881db0bf21d4c3e585cd130e1dec532840f0cfe19f42e786b7091634cc287890d1bea04146418c8d1046213c16780cf104a30940998457008a098a188c7530f9617344c38df5020a320c42788370e8229d42bd860f156628fc54085591c5d0b063a987cb051a173453283cd0ef6103c1c589b503b6261c4d981050aaa320c646884f059e0b6441289bb026204cc33f867d0b9e1adc06780451a6630942878457121a098e0028007005e0c441318dd9058218c42038ba0930f15a4286857314990e2e3e581250af6183c07c8ab3135a26cc4dc81051906156422d8a2285331a7c700428d8b9a350a053c4410ea61d9c0ba840f024a26744a78987051a0ddc1c5837b137a005c07a8301053231bc47680a704050a365e1898714f6076c0ba8767129e27643a98d4307821e9c3e6878115261a7c6fe82d910be218c4208833051a005c6468a6f17ce26462b38a45143e2a124c3c1750ece253c3a987cf1a862f0a220cecb132222bc2208ec9130d137655f89b288831104023c047133d11064d281db139a110407a8e3b002e050c6558a95148e0b642af8b31191a16a426e49cd934a076c3df83930832217442f8ae115da03d464189b11c7633424d8c7690b521cf44d849a5879a40b400b4991923222ba14cc3a70531261e66189be92f320dc71749199232203e3ea880e92e30f2c6f3879f123f174c3668b608dff0b646f08b050dfd0a361d38301110208747ed828d02be2de2078c0fb020a29bc6f1856516dd029e0af80a681bf03c406f8890921b17b472b43498486100c1a44905920a2cec4c1490587220e2c4b140a78346029c0cf4823820a2c92322ccf712f9166e28985eb0a8d0146028822d006115b60e789db14e2120474f8ad90831150e5998418818b0ea471680c51ff61df229dc501182901be37a82ff1e3e24c42cd83430f421e7c0e086e1012e01bc2f844f985fe091c2a18f451746325c4988c6519ae3c1c78f85e718b2195c7ed82fd0d8e191427c87350a76187a2a1c6e90c563f4c7cb879d0a861942102c77f17461adc73e85130bd6169c3d08367040a003c18586311afd05963bf8ba31cfa3ee428985eb0dce169c3d08367040a0594203447f8a9a11fc23245098a122e8a165c73b1375027e5fb85e70cae0b2c6cb809f1192241441184070ada06fc232854d0e66144c33b49059192179c6cb8bf70a5e10046a985b70a26169c1b3877e91931af47724899875e1ae61fe83070d71221620285f08a132fdc2f38509036a195c16584068a132fdc2f38d811596195c312870d0a11215e3668de490a3141c391482d8a2617ac4f4450989861422415cd190d6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e1c882d9090237f4431883301362a1c356826281370e4404d40f98b5625d2078c31900dd026e2d985ae80df006c023899d12fa0e440e7809b14de03e43a9806f0f4e1f3c3e68a7b152615546fe886511422aac55680f1072237f442f884105b228ac52d8931125e04941bc82ff0752146c00b8611064208747ed80b9150a1ab41c6828f04de09c4096406f92fa26745e1875314de073c1c88a2b14b624c4497840f024a0de417f83a90a36005c3088f2b064208747ed822f01722a140378a9305b21ab40938a7b0f8e37f42aa838d10be21941378271108222841478aab155a04b60338ac8824f170456390330a561794093406f85fe1d4c498851b0c220c841178f2b0e6a04b40b2858d035a16e403741ad974611e40698ffa82cb1d4c17f89310a3618447958321045e04b42938b8b00df295403788851b2d04b62e088c9128614ac093c57908ad03e604d80470036103c0928d1b12620de417f851b07920fe45ee875f037218441ba8f2b05061a6c73d40d3848e3e6204dc04712fa073c4ce83910036026c06987a70f9e1f3453d8a931bfa21844318865104220cc45080f10f9a2a4c3e78a7b0f4e267420783790eee264417f8f1f06f22a4c3d3850d126237e42938a5d2066033c18d8d09047e1f643cc82fd148a11ec57c40d3808e006c04d897d133a04940938a93025a26f407c8a7b0f8e034a096c99d008e006c04d8127152625f41c8840f025a29ec3e38dfd10c620cc4c882ff1e3e24c47d1808906f20ea400b897d02ca033c5c5832102de3f6c08c8b4882cb0e445498dfd10ca2284431883310c2208442f882f0f8e0b6428681cf145624bc3ec8a45150a1ab40b285a914aa2d6c0e48fd302aa1b5c54641658a1a1d4c39a8931174608242508d3d1f7104b617f8f1f0ea6179c56384f91a7a195a093c753034e049c5668ba10f3e3d3410241278ea624c473882f90116069c28682ff0e6a0e3c1028a550ef21b84317871f0c220c847ed825318b1026e286897d039e26741c8840f1532026c3d381270dea0b6435787f9083e159442f8aed0ed216a468d893106f240cc1e483fd1889049e2078a931a3624c41bc82ff07923c7c7d1875f07fa0be41a08c450a82094c308832081372a64286897d039e26741c8840f024a026c16c87bd0d5e107c42f8aed0ed216a42d98a7b0aca179c30f85470c46046c05981fa8137103c5498d1b0a1a0de417f83c91e3e1d7c1fe8e7b071e1e7c62284da80531f1c275855f06e2379200dc047051a00a4093801b039e026c0968905043e026c0e787cb02ca264c4c180d50202153c2ac8bc50d0626320b2c1cf0f961d4c16c859302ca153c2bf81670f8e37f408e8865135a22842758c5b1c1637942d485d30d9a1dec6f3829882cb2f14341816482cf073c2a7857b136a0354080416585b2073c3e58753178a2acc32c816501aa04042ac8ad482cb26b44dc897109ba1052096c7cb0ea622343a58d4902ca242465586590a9e04b44c289c9139e27544e882d908b61f1c27588570e0904b650e8017079a04b44ca82c1132504b600b83cd143a0b640968a3b02f22f945344101820a040204dc125013d01363e381ac8037049c14680290f96011c092896f12c2259422082d903b61f1c04f8973020a15540968165120a258c6fe8ca11682006c43283d307aa379c45085d31c16026c02641658f961d4c22f8908825b005c50e8c8c813f1f2c2b9809e824f0a340328028823b035408281cf0203208c0988de70e16207a04fc569178a3e6c08e40658f961d4c2fa8e3b111a1d2c48484a90cb21a0c2a78569148629b44b8810508b6320c426884f106220dc4054029851a011c4ce897d0052027c53d87c700ca03c64de80d3842a2a12032c391013e29ec6fe886310662184410885f108221746188ae10f8e0b640e789d914b61d4c0788a6f020a155474f8c8d155e328406780d3002e0ea41808323043a2a143568a1f071a0a3c135806506da01341e5833281e3276404f8a7b024e0e446fe88631066217c454885d15ce2b843e38a2b14b624bc092850d150a1ab450f8a450ace04b4546865b1562304407880cf01a6034429484470c6a08844f3816481e3296c0788100825b159c28684610c9d04061c88dfd10c620cc3e38a1f0d5a2184410885f105e21745738ae105b2196c3838ab1182204b2078c3911bfa218c41987c7143e29142b386ad0a1a217c417885d15ce2b8416c81cf1456296c49780fb02022cbc5cf8459151a196c48b8643182216b40784127872237f4430882105b2073c0938a6f1d3e32340678f59002d049e32c83911bfa2194450886310662184410885f115220bc42e8ae715c21f1c16c81cf1456296c497850d150a1ab450f8de10e0e3044522867b0ace2a3436a8127025a033c06980d10a52111c31a822102cb1fec197412d839e0e4409681310bfa060c033804d07aa0cba093c50d0cb203ec080847f165e245c2e984590b5a180c321812701e30cac0b38182813f0b643a987cf0b821dfc04f83a91785027e2e087cf13b21d4c20780170a12347c537402980522f0a04ec32b146900a63a98a930f9a069c4be80290bf2276452d840f024a027c1d480f1002e29bc0b284690139069e72d8f4a813b155408281cf1a3e0f34168832f109e209474f813301a602740bec5db02a220020b2c7cd0ea6) (ReplayFast.packedGroup 6 0x31820ccc0f50a2214ac2e585bb00220bfc3ad87350d2a170c2e6852900161b2400d85670afe17c43ce87f90a0207240cc84f4839303d46b0417b811a056421f41798eb637c200dc0f50d920bfc6b08f1f0f1a0c841e083bd031206547d88abb1e5608bc11385270a5623fc5a4815900360464101858d016202ac243844f04ce0cf4123811d02ce05c47c6801082e31d742d341678ff2336208ec5f10b4212c4368401b8e8604a4743801b18c1040617f819d18820d0c1a28f2319ae093c12880b681fb08341088340813f116c332864281370bfc1a0409987aa0732037c3d305a23842032c75f08a20dd2023c047006a1f2c3c2801b081e3f9c03280fd00de04bc4078cab1d6e0c6469b848b0cb2026c1c08df51bde0a7c06a809f0b521d043e58a81147e116c04c8c5b0d9a37ac44d409f8f962e8c3a087cb0dea2a0451f8caf013203ec69e808b0122100c527409b8ea60eb435c406f80ca011c01a801b0f0a1f2c7f380fd024a027c2078101070205940b3806f002e37d40b88555023a205a037c9d100de026a0b8cd3712ea25943e38061820a01820b3c7cb0ea615ec38c8ac70c1e1aec61e850f1a6504063c287cb1fce1d4c1d68fad16ca3cfc3bf86bb1a6e16e469a84df1f0a04047c340fd82ca1e143e58fe701fa005c48089a912c636c40e78167025e203c6558eb7063226dc4dc89b5135a122c32c89b308b61f1c04c84eb0d9a300c382863f0d561a8416a82dd1166175465841678f0a1f2c7f3816512c6049404f89a313660f346418ae110ba315c3e3838b136905963e5875304560efc4848413064903f63e58753075a36f47d68f3f0efe1aec2084065806a011c3e5806515ba03f2080c0d50aaa0402032c047006a1f2c00d8065192e17ea032c04700ca00d209acb131c99035e33c824718ca1cc4329406f8af60c4c3c2897500de059c0bc409b92ea035469b878500de2744533874902021a0c245403584fa00d2037c73f18b900d6023801b024a00d44078cab1c7601bc390809b002e354406b8e8881e31cb43d240d7995605c47a380f701c63f5c46d88dd112e21e409688948137122c0928dbd013626fc4da89ad1376258c2758f0b0d9501be65585690a1a0c647288e731f3628643c88799188a03c47444035808e006c01a806f002e072406b89bf1292203c0ff40d7819e38ec7a3864b101e32ac06b89db152a29f44bf8a71079a1f1c0b240d7891634dc3db8135040a0f3420c885d10ca2b8442988a119060d844b98a6d147605ec62d406f803636f47444035808e1e1400d806f006a006c6de8ec880df24d44ed89bf1c7608ac6de8f47101e32ac54a806f002e25fc53e8a4706fa157c2b680d71ca2174c10acf9b143100d600b8d6d0392203c0ff8e3b1e8e32ac3db848b1a6e35b401a813593a21b746538a66806b08141e6803508322174430886515c2214c41088a1190635ec196836106be04d42ee897314da28ec15981550bbd08164b289d7139204b44e941ff934626d44d983cd03b61efc65341c9824a07162b48bc90add06b61448edc82e308ac5b9416599062b8c62b409b8ebe0c1c1fe8bdd0756381a030c3cd1681011e5e18165115e1f3454987cf14f61d4c3b387a70036103c0928c9704560efc4ec809b008e033c7b084d3002e1cc43998d9d060a01846b5885d10c22b8443a8171190606b45374171802e1e9c3e78a7b1ad621744298ae1081e04940ba81ff06fa1d4c2dc8a550eea05c40e2826b06bd0716498869d05461e543cb86eb05da025c0e2832e835b1d4c3c085270a562a14131854f0ace111c4168a4508b219a474c406192fa253c0e48f6d0362080c04582ed1c45011e00d88af192e27643a9822b013605943e78a7b03b6011c53781050aaa391a023c061003622bc0928047002e0df410f40478a1a08ac64b875312623d8402381ad04462c642ce820480c3006c4578c9713b21d4c115809b077e05943e78a7b03b61e9c20c885d10be21845708853105e208410a8017190629bc10f875306c20d7c0a7826b0442098c3c082a90b5201840c142638d86332a111c3bf01ee038c6ce88cf0e6a36343178fb2844317ac471421f877e191210acc9713b20efc1158753051204947b088811b860c0407b80e315523a7c4678a5514de23f413b83731ff22c64102c59b105a159c23241c98456262a0d6c3a50602328c39a8373043218420b2c01b115e1d4c07c83bf178503e67538f4a81370f2c1e68017074a328c45d86b480df0f2c1e680170ebe0e941808ca311761842023c22b0ebe0c0465188fd0c2100a6225804908e1006e037801b008e00a4655812f0faa1f2c77080f902ca1f4c3e587850136049e62e873d1cb903c617f86111fb100a6078806f0036011c092812f15ba203c655874b0e42122c32c81270ea607240d68905005225844c98999132e26544c689830f8e116c27580d501321b346018dfb0c7e18cc11188b481331d4c04c40299a6e0b64102900f0f8e37f419f8863042a20cc0148a3e840b25dc4ba804d12d906b63a9874b101e1e1417f878d0c2206b20e4c1250e422b740978a8310862b7449687530e96203c3c282ff1fae06b65b98f2b04a61cd430a8ffb15be35bc34a85f10f39049e023806f0036203c6558add025e31dc07c812702cb267c4cb8995131a0e54096c6a90ded049e6558add1232)) (q (ReplayFast.packedGroup 6 0x236c1e583ed103e21cc7a780171c32225c02481d11d3e05440688032807b0e042c1800d0006002c254803f1122128401e403f801a000c0058381011e1a0c43c8041010e12a446e808d008600fc3c288fb196622c2047c00d0016000c04783810952237404383df11220104245887911f63944458448b99560e02047c00d0006002c25f404189160034001800b0702023c02180410a7a173c28486950de20f7c25fc8c7097e0da446a46378702010c01f8569165d030e31b902080b30164061420d841a030a208c4110185040631b81008cab18dc69e40c58c6e031206bc0d70185034e06980c289f713ec06142098412030a329cd5d0185194631b8ffa8c9f3c1c061464598ca030a319cdf3018518c649180c28c5b3f4c061462b9f96030a307cf91018517f67d480c28bf73f0406145f59f86030a2f7cf97018517867e380c28bbf19440614095812a030a2eecc1d018504be09780c28bb718dc6f445cf9c3a030a2d5c88d0185092e12580c28b43367c06142cd859a030a2cdccb50185164e5cf80c2848b091406142418482030a124c2490185118623080c28ae71b94061456f8dd2030a2b6c6df0185152631680c2848f091c06145418cea030a29ec6790185147e33d80c28a3319cc06145158c6e1bba126c6370499144e32a80c28a13194c06144f98c6e2a9a27ac6e3018513be31b8ade89c318dc31844df8c56030a233c63708cd137631b86f289b718dc34244658c6e1192243cab70185021e245892c807b121c498808d010e00f401f8583177e404225fc48711c224c21b4c00d0006002c2438001112224c41b8832706d2011a1efc48707be24c225cc753126a12ce39e89268953121c498800d0006002c25488c70002203c44844a9890e2cac49844a1890e38c4498448b890e128449c80010916243a250c4871c7624c2245c487126219fc020803d168d0dc61b88907000630e479144878e72249a143c013050d0f9e1f3830706d9120e1dc8ea689030244338447f8fc61d321fdcbc5169a02f209fcfbd027e2e320c2c1850421030e0618e4b13710e863ac83a30fc61dfa14dc29b004e08ca10ac3a107ce3daa0d4c50d0ad6149a061c0c3042a282c1fd8001152206a454643eb8f9a2e8a15cc30516d1085615c83b50187030c547418d842a39420c0c3011eb237b41f5818d030236ba15ccb1316ee228c148c22f16410a0e14882b90505114621b843307e2024a11dc5d30796150a0d4c1c908a102861e6835315a6229c42c8f7b08320cb41af81a9055e028441c823a88e31f5c3d043ab875608440d0445f81d234a2228c7430516255a225c303044e2b92220c2a3141d105628985450bc217ac05e44138b4631b2208c6751f223192087c515021e152214cc5b30f760a620d3cd4d034e1d5452a440583ea10da011cef10a52001401142d3881e160c71a809515d63b3c3f68ed51da235cc2028ecd1ca214346438f9b165e151408982d30be5101620785831c6a13b42ec901f11e620dc629886714850fa66ac878e87ab1f8c57543d38ea62ff21cac30501c63f621c7c75b1e2a1e7a1c6c137018236ea1c5c453089e3d6a1c3c739132d083610686508703249c39c893086e3249c3a0890286cb0d5c023435d8e5e18bc18a433f8966004c0048011087e110c29243338d660a3c25c86348657011c539831915350c4639587570eaa14ac2f2800908ad0b761f084ee85ab0f2c19741af81aa3a7a0a8c5db02a214e458081ae85a314f423142a385462b7450642c186062ed215ac73f1da9056618f815906390aa615481c514090aa64e2812b1b350a8e74d8ed4853f282414f8e808047008c07e429f83923dfc05e42998d5e0e6c3b4428d824a0a2e0948046850b0a1410d427d8a1a1cd4181903284df176429c42238746372a10fc6cf0c7d084e5c7887c84230eac671827507d1081677c831e84070d046608cd683ff0d9416182808393160c484419987c60d7c15a878882b305640c8cb85134d063e39c8a0e82f7129425886c682f31d643bf41718ad237e20b3c7611ff105660718c0a82930014007810b0466036c0a2403b8a6a14cc083803a826b08fc7aa411f826a34b208ec58319563bc2080c0231c4903f6755814880b30914376401b81ea0bfc0bc8f2300363cac295401b81ea0bfc190802f063e0e9c0bc8101195603d417f8321063e0f0479181790d9205ec227805916a63c7c00d8f2b02b2149c7a980970ace16042448579090603f4123824f023a02dc0c78b4902e20cf40088f8d02cd03f61a2826703723eea02cc44f05fe3c8c07a8321001e03f410681ff080a335c1a2850d0a32016408f417b81ea0bfc190802f063e0e9c0bc8101a02e115c25284bf003604020a1c143142226241c389de82f30bfc0bc80f51e463caa0bcc1c90322172c2dd85c305fe03d40ba8203000a003c0ac801116921d6c0bc811906421cd408e86950f4a066428f8457179205ea101c2ff04061d6c39a862f0bd20bfc79184448407138439e8fae82f703d429481c90322172c2dd85c30b9a1b2417f81ff203600bc791817b087e00445a48f1f0eb6046404b873508ce04747ff87f90d2a1e720ffcfd10425066620282ff01ea002c2888cd70a5614a40cc81ff02322d240c88d6083ff03d46b082ff0b8603d42e686c903222d24086858d1d0e04a43a181cd806a) (ReplayFast.packedGroup 6 0x7de0fb81e883f307e40f441e183c207a20f2c1e503d1079e0f381e88b6f16dc0f445658aca07a230dc61b03d1161e2c381e88c27184c0f445038a0607a230cc61903d113fe27f81e889fb13f40f4460d8c1a07a22f1c5e303d1179e2f381e889ef13dc0f445bf8b7e07a22e2c5c503d1170e2e181e883db07b40f441f183e207a22e3c5c703d1182630481e88fe31fc40f447eb8fd607a22bec57d03d117062e081e88b1316240f447e58fca07a23e7c7cf03d11fbe3f781e88fbb1f740f4457b8af607a20f9c1f303d11f863f081e88fab1f540f447e98fd207a22bcc57903d120663e688188d931cac3aa87570d912136230850890933adc63188188b171cf452f43fb8d06162c5a783fa908b3754416484383d2352452d48398e822942416c4d509b218fa40fc0010a5e0caa40cc73b170a000464048178afe313c3a4480f81ee3fb2405c5591c310b861cf82e1054120061cf81df0cae140479247fd8fae0fcc21a45dd8bba173a3fdc2ed05be025a3fcc6850486311c5c644118822121a08fc2890762047a3ecc4611c111f260868bdc8f6f015c7d047958d022e9a3c8c30b1ec51e3e35c85268f1b07d47624779860207723b2c2ff171a33d434284b3192a051238cc2ff0c9d1c2e28f805d0bc11bce18387b485270b84280829302b60eaa36ccb6301de160c18f83250e660c0c145c6df0a5107a676081e914f61b64503800118ba29fc575828b12a51bbe0f182e8821f118408746ed89ea1e72375c0ef06411ba61c888aa8db7150428945938ace164a36ccdef136a29f41da901d162623747b48b208cf30b9433c46c99f0a0c52348c75509be15b434e451d885e1ddc21a45178e66145c28e83ef029a015c25983de87df1ccc34281f507de0f7a324c23f188a19d41f784b3179e1a1405280af19a9165e2a483090e690dbe32484651ccd0da61b4836e8823104402b84b288db12cc21a4439884a39a404943e98222025a1f1ca830ad21cf454a8d4912123fd2081c0ef0351027607d8439061e153c2c1857f0af629b44ac8a4308c629e40818105013a275c32c853d15060ad44bd83e3152e0fcc591884287c72f2c4f982bf1b32116c1f181d110e6226c1ee846d0db218fc57f88b287c70f8c36d83e888db11b430084e51b1632f40aa8597111511b62d685b11b150f760258c98856b0f74364846c813b03ec1878a6d020a275c207874b1daa3b4c04e86c9056a26ea04eca7901f60c3c536897b013a04ba21cc40f05961d32187c5691ca23e6c597409d995617643d380fb1486116c2a8830f15ce2cb43c583cb0e7e26ec5918a83013a275a187c89b1c422bdc4ac81c70b06051c077843885973b9c76a42bf8ba6176450c8a6c857710cc15d81b30162025a0b3c9f30596059a0b6c00f04ee0a747fc416782ce2a540b68439063a2c4c15f82890d890b2e4f98a0d02ce1ba40b684b10d221a4c187882b0596210a187c6930d2205b4258846d05972c4c5688ff882db0c34187801482cf1bac165869102ce0dcc18089bb15e20b2c34886eb02ce0dcc18089bb09621d044154167941a1bac16584b1000a1bbc3b386f30e1605b40d8816703761c643768a928e33283476a84328e17173407982128de712c4377882b000a00bc379888110851bce25881670602210a109c9131e3a084a165ca0d05961bbe236800706023f5c19182310d891b9654982d312b10b2e22883a115261b947ac82ca8ddb0c0416546eb941a31dc34986e988a20e84373ca930e722a0a372ca9301ee0b2a228c5c90b7235c2001c00308a104fe001813e830b000c0c243ab80060eaa109c00304250846001821084fb000c13e438b80060e2a371c0031f61080e00182028dbf000c5a940c58006031236ec0031e01082600182088daf000c59c46d1800640ca35cc0031e551aae00188fe8d43000c7ca462b800618aa342c0031f7917f600185fc8cfb000c72c45e180061782308c0030c2119ee00187648cf3000c6144675800635da1eec00307b919ce0018f288ce3000c7614665800633f2178c00305e1195e0018ce28497000c12546378006306a0b4c00302d115c6001891a8a03000c63d443f800610fa222c003088912b600184ac897f000c5cb44af800612ba221c003088512e6001891085c3000c17044a38006128a259c00319bd12a60018b888943000c66b43ff80060ffa245c00317a10f7e0018bc68703000c60942e980060ba21b8c00318550da60018b8e812f000c04b40938006024a0bcc3a308d902f62b38544811f03546eb40878006103c03188d50f0a02f425184ad095e021a031c003094612b42578063011e1d0c00080471121023e001808f11b6103c221844506a20d6c7528c3900023764448408f824a1cdc4678001112204a439b8767000200d4448408d875205e2043c5f90afa3e1419f4063801a28a2021c73b1171010662a81150ae22f4a01fc6810a02395201ec541048e1422019c3b5086d003639c889480171b9c1fa87a28007002c001800d070200f446a8369118e00cc01f8e31112100ce1c0800d0016000c01e84a911ba021c047868310f201041b88327008600cc3c288fb1c8222c2019c08f07021d1c006800b000600f446a8369118e12a446e868310f2157c04384eb008219641b88891025212e431b88b1020a369422d84b300c6076411c8237198a))) (q (q (ReplayFast.packedGroup 6 0x1ebc69840a39c86028c2ff416181c603dc251415b998e056a0afc2f702be1fc4218415f8fe221120adcb13112e08c4590411380de31e203ac415022501ce3dd8ccc80e31d9c1c18399072e27e44c0829d00e2129c258827b1d522244039822d05c101c61cf82d70526061c0c280751d161d8c0b083ab00e201cc2b8836880eb0a7403a81a102be056c448802b1912007c1558275098602dc04b418785ae0a7477f8211030e057c80c880085af172c2dd8e8a844b284c68b880909063e243bf40df80ba2922037c06f15110266002800f01c61b44295857908ad01be413822512be026403782d716e63bcc35c80df19522a7464b89a111020ddc17f8c5f19562a5c52483950cd20b6435685690af61a9c19a8a7311820f2c22d8ae71dee0d0216bc06f19522a7464b89a1044a257c04c888106ee03dc0718063104e317c655851b188a2a5c5248319079619a416c86ad066a317206fc06f19522a743b9812f104d026650980df142601bc16b8a9d01320e745ac8d611796030477942d7910a284a04cc981142639e404c8737153638ac1cd411f89663384332409980de0b5c04c811f13410b5e54b8cad1d5e2b7204cc22512be1abc37b8a49195632b2037c22512be204440b806f1426037c440898106ee0ec44d08cad1c563abc65586af0dee2922037c8170e6e08944af840b0f1e205c40887a713ba28cc49b8a9b195607144408a4914e60ddc2ac810500c227e481683011b7a26044d086b100de026420f82cf0cfa0b5c54b859f0cfe1fac2d9833111ca227c3b48aab0cbd0cc6410884b0266011419846b1844a257c4ee81c514e604146558a490ab222041bb878f102e20443d3885f10c22bb44108131019e1ae47ec857b0b662a2435887688f1f205c112895f1116260407a80df1426076c2e18737153615ec3c7488b902e2044112895f039e074450987ef1959205e54e822512be221475f8a1310221e9c4ee8881102e0f044fc8981079a315c42e8ae1190629cc54481c5104d22161da888196262ddc7798b211121205e1d48ef51bd920465b889dd044a257c18c85ab0e9a205c56e8a730a9e15ec5448a97020a0e6c5098ebf12f2213c4658481134236f440889f887371d341cd8a9d10120ed46118b130a423bcc401439b81be260456e8a9715121d342bd8817044a257c1cd812d134236f473c40df876620645bb8ef301be32423efc2ff048e18542fe422581de1ae4112822f18e6047454d422581de1ae430e83210606224460c8225151232a454e83bf076a2684509873915361f7c57540db81b604343b240e581ca0364448487f8b821dea0f8c1f1012d0fc62de8d42822f0fc408b834690db0bfc7e6486b8da62ca469048678f8e103c0ba81d70792106c70588091461216e2408dc508351d863ac857485070c042188433012623b40d8876106d62d645bb8282908b12cc0fc800282ab054c0aa865c8f5b0dec7bc45458bce1512178c3b10f5a0bc2402c3bf100920e60da88389087079c0fc809690730b0c04b45c58b6e171426a4113822617ca416c5a30be50e6e1cd8c85152d0e6e1cd8817902e29221cdc6af07361bdc42847df95121f7c5448a49081e2a5c33486ad105a17e424088c311521b6407785830eee149c2968733088e27ec190482d95121cf462e47df8fbe3a0a40cc3b3107d205617f8734810314340404803876a0c922c5c86b0b1509f6104827c8ea306a440980fc8d4f1f1c666467d80020b6402389a08143022c26e872280ab0154050459580aa165232fc0550d4d197602a8ac8879f01541e745bf80aa20522d2c05510d9167e02a88028b17015443f408580aa021226cc4f70c5101fe3f4807e89af0ed469644d59a1a00440098009010d12762cf8a02893716940b9449781de160c011901b16e5122e2b48632839714346da40bd89ee16fc30f40838a06122a02aca5100aa162a040c461017901fe2e2878280ab20e44d78055140240741da807f1626216a03fc839135e015450083b5052101560e5805514b6000453187cb051a31344a6405594962064421808114a220b457388c100aa020c52b807f14b620e44d784d709b21a0c51b88fb14c61d4c3e581650392263c4a6848116c228044e583b50cf90156525884300fe296c75b8a6300aa318c500408380fe296c33f807f14b61f7c041854f0ea1020e5258819010220b4459883709ae1354299408180fe296c40c808114ae198c6558a36810301fc52d881914a2197c5aa8a3680ff292c42185531032135c26a88451032127424d84970106020403f865d1b05210e0e5884290af1f8442848558b82187c386879c90a315ec3a648199032072c52d48199032298c3e585aa9033072c52d80010b561f8c50045af8a92090442645758b821dfa0e5c49d0936125c041808100fe1ce46c1415183960542062c0c50b550e4e1c985ae806b102c01a43dd8abe0f720d7c34d035d117e0f5845e80cb0ff4032409986a20262240c7c7143d100e2018480821f15d408747f7869a320a364c5790d91002e3ed800a8feb1f9c40c45f98bf21fd23f9c5f90fe507f62fc81fc840317e410045d18bf217422c6c5f90b19189e2fc87f68a0f17e4283450b8bf2142a282c5f90a0917ce2fc85f28be317e42f841e98c4e07a2310c62103d1189631281e88c47188c0f4461f8c3e07a2314c62903d1) (ReplayFast.packedGroup 6 0x1c42d986a90ed2237c5738c7f1956078a108c13f04d208fc1218147005a08443f78df6842304fc134823f0486051c01682110fc637da108c13f04d208fc1218147005a0a6c6fb87ed04210a6e09f8269046a090c020868501be00b404f85d90f4e009c37a88fb1a9e1fcc478883103c60174628811f9cca024a04fca6f0fc64032016c027008204fc13482430d0a037c2338147047e0a6c016809f14e5037e08a8fbf023d027e6c2854b021a0b5a016c29b027e09a412181470d0a08fc020809f01be043401680ed10f100b609f82690486051c02086850536027c06f81390222024c19e842f012e0434013823f0f2a0acc2978467005a224206fcd8501be052a04fc29b004e04fc1348243028e08fc11a8041013e03ec6c2817718e10a6e0138269046a0b8414d80fb055e027e22d85571866027a157c26904860a6c0888097027e051c09c810d01f60b8411f8235004e03b42978467087e12bc25684a310f200fc2478d7109fe22542a98cea853709a41218685027e052c02e82e10a5e009c14d8269048604fc0778146805b00b424782af09fd0b8609f82690486051c342823f00820b840a58d0700ae047c06e88b085c304fc1348243028e08fc086811505af03b445841478d0a1e341f4814685373fa43f387e90e763fca134c43904be083602b84b300820f7a09fc581027e0834259842500ae097c134823f067a1d1c6fb8cf4841b04fc02080271892083411a829b01f604440a0809304d21d1c522854f012609a43a38a6f08b630cc04982690e8e29bc22d86590c850a6e0208342841b10e41a3814104bd04fe020813f05ea10941ef413f8536009c2c0820d0e8604fc21784b300ae136c134420d885208342c38795055e0ace3e88fe8855f1d0c3f983b51705083621480270e8608340a0826909b60a6e3f38fe8841b0834125c0ef170508363b28b8283c7290c51f8d111491058e2cc85f0808301040b1825f04d21fe419d8337086a052c3a382ff17860bfc5c141638126078c0208111028a03b4184830b05fe22e406dc7411129010602082550ce9010617f830b0612014c45c805709661fe421a8041190a1fd45f1404180ae12cc3fc843505fe0c2c18480531172005402088910fa21ff45f1404186160174184805310f2009c020836f11610106369866305fe0c2c18488b91bb61fbc3f48be2804f091c31580270c62097c029805704960bfc5c18d0a804f18ac013805704ba183c12540278c56104412382af0116009c17f864501b6089c1178c3b07e60a6a013c2af011618ac20882470082191461d83f3004e152410686f10d1a1a5c15985e10a7a058a159c6450c5a145c2118780804f091c0208c3b0c8a0fcc1a2810d055e07d4045862b08221c2c36f829b0056009c2da814d05661bc425382d6856707d40a6862b0822091c38585df05660b5e282857c85671cbc260852a853712bc22286f10bbd010615781f501121ccc1858309053604542fd814507e600ac32684ad00810a6e184830b0e620abc0fa808b0c56104412385df05360fcc19c86f1028a00ac257429b8e62091c2ef830b06121b7c15781f5011618ac208870b0bf630b4217829b19aa0acc0a6802b095e128c37885050fb90ace09d86190a0a130448942af8bc214f43158411049612cc398873305fe0c2c18485fb0dbe044408a809700b20acc1578b830bea00ac0a682d70fe615f216bc51d12250ace2fd862b086a0abe09b813f0a510ab612f87f900ae11b2155c4df0d1a242c2ef429d8aca14342a2429383ee079404b42758a22110a138c2890789064e0c981fa84db144422984428423037457d41d58bee18920c3c57909fa18a20c2c7e90ae9055e2be85c1102500ee01d8fe8820f0b9434240e7900e12aa01dc03b07c20f5c39c873b002e26dc02a83010eb23d645bb861080ab0ea41da89de807700ec1aa834f06a60152051c05d0b02053202ac7370e722a1c4db8a09076a2ddc4aa8b6301de22541178802807717642a987af08ea061444d88d10e6e1d1439c873b17c223d447988a7106e409419685330c762a1c01d80a30b52039c0ea8dc90c0a11742788869030d00ee3d78475030a23442a987370e721cec5f088f5114e0cb43a285d911e620dc299863b150e409402a803b0b5216b4073cc2704ea26dc4aa80e71626112c10883248077015424c87af030a23442a98be111ea229c19682350e8a176447988370a66116431d86590a26226c3c285ff08d600ec22e82ad10e2221c27986f50de2137c28440558f5e154c0c288d117c223d4453832d046a1d1432c85d911e620dc299863b08b2144c366852f087a23c439c889b00aa17fc235803b08ba0acc4378869116e19bc37d84e90d16169202ac7af08ea061446885530e6e1ce439d8be111ea229c19687450bb223cc41b85330c762a1c197810701f614bc21e9025118216a40ab8055136e25540778b13064a2ddc108c22f0d55015645390250e761ce43d789b706ee21641df83b50752005c02a835f131209c413685be82af154c3a285330c76116411a86590e721cdc25a85b1097612dc61382110cda055c543827586ee1cec1dd83af0782005c02a89a682af1ce454185130ae615b439c8a87170625547d78b77162603bc6128157087d084611a86590c76116428986cd0076117415788690e06061e45b866e830b)) (q (ReplayFast.packedGroup 6 0x1ae45b988cf079204345a4875302de1cd425884ee80872a140138a0f00860bfc0284043804e283c0008a9b0f2200c45498a851f42015c6008fdb00a101060138a0f00022a6c5798fa10942342c1a38f1b022218da01fca93004e283c0008a9b013e14bc1838bdd07f21f243da804f1f4203ec0888235047e091c02982f908ce00fc522804300822a12021ca9b07fa1d7c5498f390a0607dc3d08065016e01ac273404198fe22cc41b845b0a5e119c48e85368063009c50780011536010401887c9008500c60138a0f00b20bfc01840598042009c50780170082000454d809f1f42015c02c810d0f220d0c12383cb150a003c0868fab12fa1e4411a80b9000a26741bd821d05b224bc51586ad0cb608cc7a08b67028a153c0e381f70f8e106c42e885f10ca2b9c105884111522284320828f06662aac36780670cb901660138a0f0082010e7ed8030808300840208042809f342c0138a0f00022a6c3e4848d0f69010e0138a0f1a16010c3c888cf009e1604542901500a31d0406f404f804e283c0008a9b1e3e1bcc04f852f1f42015c1328877009e1bd426d404f8a9217bc1424043804e283c11f8df716e600c2020c027141e001c6fb85e900632e4406f402180a2036c4678053045a010401085811bee114c731803100da025a010ca85148a014c0288027141e000454d809f1bee00842f4830717ba1d7c3da83fd00863e8407d8235048e3c4c70684db0ba61e843878c2e80432914029822d0082013c0288027141e000454d809f1bee17a40218021059e0bbc1b882ed152603c402c87c70cb613ac366845b0e0900862f48053045a0104371825f0042091c26d80b31f42128404b872d036e33fc38787a4816702cc03680311cbe11541e387cd0d7e339c1528d6f050d036e0278051004e283c0008a9b000a0c2c08687c906922eac37180db1bee14445a4816f094a167458e40db821a009c507800115360c2c7d0805716b9013e0288027141e000454d804f061604347d0805701ba0512028c027141e000454d83090f6e04d2027c8cf00a2233c02980ed17e2091c0278f410bd1013e522809f0a5e009c50780ed08c6014c021891d013e116c789865900a6013c6fb814501f6036c444887281db014c1168041012e0444076814480a3009c5078001153601447d0873318310146176806d1e2633542428df700a104d60078309047e2fc47d0411f8bc616dc3124115877e3af2072c57d02ae170436f852c8087037c02181f703ca1cec04b8041045a090c09a8001022a293c25087911121010e02180e5000204542be814a822b04340888097026a01041168115119d039639d80de80b3091c04f852f1f421284398834700b20fa2021c57d0085036e2a78089026a0bb4086813b119e01b402880b7088e3f3a021c0e5021a022409a80df0086091c5f780da808703940868089026a037c08f80430e76233a021c2ed0085047e072814d0e8600040868089026a03b408ac07d1121010e789806d016e13fc02140df81be22b2078c4a101e23e8206fc743000227040e48e88807f00fc01786d6813f027c2b5809f01be30ec1b7824681bf037c04f8115066e3e747fb40e580ae07dc0a540df813e04541b785fa81b303745a4409f94d21ce4534874113662f3480a407d8b121f543a6404185be3ae2016c23f044e0992010c0531e21000e0168003004209743244021800600b402081390282043401086df088614a2021c50309b500b6016802700061ce439b873b136e0bfc63a883c805b043406e802c804f009c06f8cab15d61f8c59b402d971a1a140a24027804e0dbc0018043021a03642c1802c80e32a2447d8a82805b01c401681f50966010c09b83ef021a000c622828a80e3000c010805704ba12cc3a78d0b07bd00b60218111012611a40018027029a00ac03e84b3012e10bc0388b810636039426d87fd188a00b408f407d8006053401580430222024c0868469004e039403e88cf09b62f3a03ec09f01ca053407480430222024c3fe800300560434234811f0456089c251807c823f000c0158043021a009c57587e3020e311420483cb05a63a0c47d8e9480fb141403e8cd4820f12bc25684a30ba20cfa072ce3901bf000c021810d01b33f6c5e1409f829a010c0888093021a01c419e8267013e057c3f8867f0a062fc431481970999027e234802709b61fbc3a64071813e1fa43f788ae80872e3434280410296160c5c68685008205145cd8df68083000c128805709660d1a016c0e511d603647f74003808200b406f820d028a000c11f804301ba0b5a021c36f004d010610680df005a052c2be8041000500b60018243005a010a001c02d01be000c1568093084239a2020c02d15d6037c121823f00e2010402981450087044419e8c2d012d010602180df005a01045498107119d010602083211705041e08682f719ea11b2038c24b1bed010e0168aeb01be00b408382ad086a08fc259833d00e233d407680ef01ba010a083c02d01be000c02082f508420f7a06fc1070ff1027e08f843480e3009c0388a9b11f6291402e802d03ea0bd4616825f067a20a2038c02d00823e841f98c2c805b04fc1348243047e051c01680710fae37da038c13f04d208d411f8243028e010434280df005a027c3d38027081e084454d84ed1c56345c0bb80e50fda2a744e089811512) (ReplayFast.packedGroup 6 0x39ac070875501ea1b1c26381711fe603ca02fc135000a017a038c55f0aba256a02fc5cd115a007605a8136801f17343f38d1501ea0382002c1351e9e04642e68469062601c407087e3003a2c3c39587590eae271c2959017034a068c22f81df0cae07bc21680b91882163424d854d000a003c232805f0466091412f401d88d203843f1801d0b9a131c26785e50a5a117c08b401d88d203843f3817b0fc61734363813f0a5614b428685110b1a117c0f5819f003a01ec04480a9014a05cc10a8914803b07ac0cf817b042600746208144827f1a34349846901c21dac3f18f4f0b9a405c22b81a50346117c00281df0cae109c21680b902e609fc1f387331ba62c642c6854d08ca0b32070c5cd0f060c445ea4071826a3d3c08c85cd208e1f8c3c18bd50eaa1d5c0708013098e1af40b880f30e8201c453440f38fc616aa070c0e101e6128c64286c682771d644f741398042276209ac19115a203d41828c0b0649046608c813515ae1f846d3413781ea14ac48985110ce62b9209ac5cd08d21cb43958b85134e03d44e380c10166069430d8782823317343f481f3030a1d8439587550eae04640098011067e00242bd88cf0d5603d439d8928823317343c190010bca133c31280e10826068208bc50d0b1904463ce879f07ee17c2078c803063e0c1472640ed873a0a0a06fc3cb1905036e22980f70a51034e2d181bd0be1032e22980f71ba1031e28685650a4d028e07780a281831cac364860a817306f441640b78f8a3d7205ac0f508960c9440c86de816714ac2f28f73064502be15d8430815b1504392400b8fb6002c4218624815715946fc406d8e56143428882ff0ce60c8407787210c2101ae17f87350f9e21fc32882ff001e085c56140678b8215e4368826d0a59019612485490a32213202dc51f0b5d01662c0901480870e1c02140479c9a3a5a021c99700861cf44cf4043808e010c5be8983076a407401b8b1301ee220a028c3e108e9010e0218988809f0fcc23887a30e5a1d6c28a82c90681011e49e899d132e011c575873d1db5011e023899d009e265c341867f1f361964000898900a2015e3f78aea80a3266c369898d09d63ff43d9857708fe267c3548e130f0d013e470899c808f02544ce4043933a000414689a0808307b42be85c30c4500fe5898b771fb61ad4192403187e62e643d1875d0be1009e0338026805712c428a402780d20552010cbc3004200c45424021807e00ac010895b141e00040138a9b137a0bfc00d83791e3e010c37986150682010404b804704c22dcc0718d3b0d6a05ac286804f0792097c052826109b601445d487351afe09e4143879b0f260bca028c0c30c5e0a9436087150e123ee4514404f8a1a1d4c11087350c5e136c52a8e7d07d5011e0218041141e000454d802112b6009c4de86f306f2006c17f802b04563f6c18d822f044e0f2462c85111de21d4c2c687350f9e194443f40438042256c5078027137a0bfc0008a9b047e1ad42f4832100c63bec115802112b6283c01389bd06f2000454d801b00563f6c18d851100860f245ee8e7b018e030c1ba40438a22006c17f87531eb21cd427784b10d2a05bc15c833d02320e3c38987a4808300844ad8a0f004e26f40008a9b05fe3c7c1bc801b007e00ac3798615012e016c12f826704563f6c18d83c918b214443a9873509de129c25886951ea617043bb85f10f3900fe015802112b60b3c01f8a450086283c0008027153626f417f804100360de41018f1f0c2a0d043da897d06ee2a4c3fd809707960f240e7899d015a02d454286ad0cb6011c190821d04b63f6c62c84670922125422385790c6a1f1c70f40478ea60bfc3da86150036038c69d861102d6159c28682210e6a18bc52a835c808722bc021824f09ae2f0a021c8af0126045c5e18fdb09ad00fe5e1803f0126010417f8614807f00844ad8a0f004e26f417f80410c2a00fc31b8a92808308fc12786b516e500fe010895b141e009c4de82ff059e18543fd8a0f00022a6c010895b004e26f417f87b500360de41e48753133a0d041e583450056198c37a83771e3e11a454284db0d5a0bf419a8fdb06361f3c2e080cb10fe179404c402b8042256c123803f0dea01045078001004e2a6c4de801b05fe193c32283790c2a3c7c3da83cb09420ddc01582cf0ff612a405a899d07921d4c54286ad008e291433483350f9e170443f862505561b1c2f384c70085011e50780010a3e0bf47ed831b019618b452a84791e1a144c227838b1c361b1c6b7402b941e000454d82ff0c8a1284123802b148a147c65f402b92b6283c1bc837700022a6c17f86450942091c3da801b12fa00ac54c83c904562fbc12f8b73150a02ac05780e31a7604b4467850d0bce15942cb879303d100ae4ad8a0f06f20ddc17f86450796000454d86f5192e18f43a9899d150a1ab433483350f9e170443f802b0aca09f2017c02f199d00ae123802b0d1a1a3c2ef402b8d8a295436384c700560d14021cf0d158500ae685891300563c62020ca85178600c60188378807f2a4c2a0824717860bfc32786150c6e09847ed80c118b200fc50780011536034c1018462807f2a146b08031876a2072013c00106ae011c54d402180622a4c01082470a820102010c021006200fc5428043047e1d044de82ff004e283c0008a9b10da37dc00d85e906f2)))) (q (q (q (ReplayFast.packedGroup 6 0x10a0b6c16d00850a5e3fd8042852b331c021418185120602147c483008507fe14481fe82930a240a441438512050a145c2c100850a1e269804281f303e4021426384c6010a0d6c1ad008505960b28042850b28e402142838b0a010a140cc97008509fe5ba804284f73b6402142799e86010a13bc8bb008509be54f804284db380c0214269981a010a133cbaf0085098614482c484bb0a246334251974a010a127cc4b0085092e5af804284930a5c021424385c6010a11fc27b008508e614a8042846f1aec021423385121b1a118c277008508b61e1804284570bac0214077851201da03dc28900f508a6144828084431b0c021421f85120f22109c6bf008507661d68042835f0e940214197845a010a0bcc2290085059e118804282a70bbc02141518456010a073c3bd008503461d88042817f1d641b6409d820a156c723408f977a010a002c0050dcd013e1db89aa800b3b9c0028a0d0e86065c146895903922a52002c005002e013c4dd840f011e059c7c08af0811f001400b8179009f2d641ce8b131ad10016207800505960f8c4eb8003011e04a454b895914da32ac521855908c602742d5885108b62a0c02782bf1c1a2c0411a88ef0e8226ec10980bf1529023e04782b512f5023e001895907c629b46558a430ab202742078175025e116c04787a71daa3abc3f785b304de0744073408f87c629b46558a4302ea04bc22d800312b2156404e874b10a20744027889316022034477808f026226ec067821316e62a5412980bf9af2026c54b83cb203d013e29c826f0ba6013a014c15301a202fc4498536800b0f8c536809d081e289c495800512f606bc7698a9710a232ac3a5874d15d616ac0948a83148619642a7895908b636940e881d9047208dc01480850ffe054c06880bf11262ad2042c3cf02a202120d7c00512f61d0c1f086e51dce06ba10bc7ef10a106be1f18a6d081e2a5476a821313761fdc42381ae842740741da8b131fae35a440141af835e2142002c40f0e86085c4dd873f152a3b540028bd504261d5c5ff4217876620fc5bb8eef002908566de8042809f013c54b421387762cfc3be87550eae35c2087c2a10085016e087846100ba147c02d8c17097d039607783bf176e0394191421181b62252106c0ef018d082e1e68bf4830f13f42c387e50b8203bc0c3861f171607942fb420587520c040468f3d0efa33bc43e8fae81870c043b680c306e5080e3968b6d127e0ed480e820483ef0efc02141f590ae2e744ad41f383da25120f1c37711b2235c56988a1083e0b3c0f141f18d6e1af426a41ed817625520f4cbb30085078e2d4877709c5078627586a90d9506f62bc85c11639068e2e0878083431c1c15886fc833f17241f54197952e0004151418595120004504417182e2010a0bbc549088903762bf86830926017422784950a1607d474680dd0f1905c6115874302e20a347a38c611956160c04a80ef11a6119435c84c5092e17442f58a1882e308ac02382a314220a7c4a286f50bf205c400b81771e8e25a20bbccab13fe0a8c1c48173825a28220b8c301074a328c407875f0c2209dc25c816c82ab04b44ff4107853e251202fc6d91626235403188c6808f0a241d88cc7008e1fbc5898e4d16260c9474b8106808f0ec41448b13008e0ec402f815508622c4c663828902e203dc08381f9107239345ca417187622c4c66383250462128c25685d110a105561d8850103ce077c5898cc705123d9c083c0f70a42041a02fc3b119e5012e01588ac806317046fc85e70f9e2be423b861e805700c44dd8743005627040008c85134d00c60b88031009600ac4e0815508d2394c2d5404b805627043a180011d8e22f2018c56900bd00ae015893f0b06017a015c02b1c6205ca015c57b005615fc4d6402b936e05cc3eb85ab1c7626ec334804b059e153c2b489b308b600ac42788b30c7e1b3437c89b302e61f5c0928e3b137604a401889a3020a05dc0e382d5086905de08281770ba60b543d141779b72382a0a5c1b7086900c63eb87fd19fe00c2015c9b302e61f5c0928e3b0222268c201804f0ffa33fc018802b0be104460828978809705cc71d89bb09d6153c3eb85ab136e196c025814b022226fa025c1730fae26dc2d58e3b1376196c27589a9120223044628c3115ce21d418c89b31c32116c63f804b1d3a087c31f82b7089217547b741118ad204420a5c6a900e504463eb87850ea6052c38086cd0222129425885b91ade1b1c1dc83d282e71d0c14689a682e315ec02fcec9137e017c48489c080bf1d0c000805e82bf3eb40214155995626b20a0c97705f639fc207901d1ac605020a5c69f0d5a1df40a3c3b9008505065898e611642225a09fc6a1026f01bc63441358876162c226411990fe1d543ab84d51011045e1d485748227159457c40f38c0e164430240e19daa000476f87d3022502e63198a98816b0e1473a83d902a902a60f081f0814b3e94283400f800a003c1dd83c11725007616d8c0e801f00145c185cd003a0f6c002c00f1722003c0028b8508fe15fc56a40898afe0c52007c005001e173450789bd07762b4474b8d9d01ea3702007c0890afe15ec4ff83bb001d0226811805f88fe269a020c0e90b9a01040f6857d02ae104c5a88e3c800b00141dd83c1032100162348119026a001402f800f801e17343f1878317aa) (ReplayFast.packedGroup 6 0x582050c4f70d7a002c09b85c50fca136430f81b70c6e02840fd40838fca01fe25386b7023101ae09b805f0e7201d2009c0130d6e1d540aa401380be004c73e8a2900be2a1403f83b5008f1d04015401380261f945c183b50b821e0a018c72d0ef5004e37a87391a31003e2e0857d067d002e3f2805f0ea6003c01885c11846002c2f18b831cf9002e2e0800f0fca002c041801280631d4c097400f8ea604bc023800f0ea61f9402f80311cf9011e39c86bd001e03a43a987e51f5e00c62f18854801f03a402f800f0bc6011c35e8030808f003c30483ea801f15f4007403194521ce47d740138f461c345d1400f80be369c00784f701d200443f287530c26140c2ba812f0026238c287870d0e361c5c3d183ff0376025c163803104e2062c78d81bc806315d46a18030801f1d4c3f2800f0f4100c61d4809902d5003e007805f1b4d003e2be80e90fca011c007808b0ea61f9437680e90d7a084c008811f015200c42ba836711c500c63a98acb0aea00c4287806b04e1003e07487530fca15d42e0812f0afa004c31286bd036a07ec0c4800f11c60042074c7530d6e04ba06ec353033500ae01589bc80fb01f400140b9829a051429f8e32812b0a5c0cb810e80eb0004507405781ea0452027c13706ee23344658ad311420aba021ca4711f629c2001c05f000a010c09b87430002160c0018a11012a0fec75a89ff009e23ec502830f00ea0632027c7e115d5000e1ea81370086330c2c1805f000a1d0c00081250056005408386d901de013c02b83b5002e1ecc05c80030d72276c543894107c21ab432d814d10d610ac2758b57148d010e2c18043026e1d0c000829e8087010c02b407b80be0012021c1370e8600040218e9a809f0e7436c404380be04dc002873d008601ec3578015009d01ee02f800500f63a841bb873f0db200aa03dc09500be001401b88df11ce2cb44198dff16f600d404a800300be119c06e8a3a8087000c2d485b302e2204c08a80e903d638dc678878d01fa048c50b8053037e067402184c900f505c62d485b30a5a03a408a41658b8604520adc5511eed01ce6e28072822b045415341558fd221fa018c29d0aca00c423241418a1e05e2097c7cf10fd018e07780e301ee018c77c41298a1a164a075c0eb1f8904563a1814112d200044bb8981051a24ec0e48e7e8203001c08040e1842607dc3be872d04d902f62928a5d08ae129427b80bd161618a202fc6f500be3214151406f8e8200aa02fce3b0e86103c0c280010dea2b740378ec901c1013e39f802a808f1e146b7819f0021004e3a9821310fd00460098010806f1eec0024035990e28fa00dc28b16c60a8444a4015802a034400d803513fe15fc00d801501a200d45e489fe806b006c00a80d101ce25a408382a303ee28441bb8173009d005601b80e301ee006c00a8b77118d00561528015006a07dc0f4805f01ee059c1924015806a1f8c00a874d0a4209ea00ac035003607dc112804f0fc60a3c0f48b13008e00543d983190db2093c61182690d560884396872b04061d5c45880f504a202242ec855502b608e45f981d1086236a47054015802a1144134404783ee09fc133847f0e5a3d5a01ac151042a013c00b8129006a034402381151d2e2c4c36c832502b61ccc07b8ef903a21b4444888db1872153c2b487ab0b660f8472185d9116100d600b81290036013c083801714260a8c50887a9053e00d417f82a8806b00d419041298036013c1818279022a2844151810712d21d0c1588cab02aa061208ac0d10639006e3a18001003601ba01ac0f701c619ea00dc1150e660c0c1828129056a006c0fb87cb05560f4c79f85b9046e002200dc01b022a0bfc01a401b822a0c0c182873302520ad40b380f705fe006c02781711ba6244c3a381008253013c07786d915d6160c0fb8164822b013c094812f02e2045407785830dd6204c144852c822b1d0c094811482f31cac0d7829b02da09d2097c74315d604a4027817901ce1d343a5854f0afe0a3433f812e82f300dc57580f701c62ddc15a412f800a257449d895503c2252a008c01100120ad2094c1f70ea61f2c15583d31e7e16e411b8676822b04a40e6401b822a006c0974115822a1d9c027817902e200d63a18aeb006a31820bcc1ad022a013c0bc82b703521cc439986d10a9e15a42c1846309f60afc4aa894b03c2256215ac06311a906a60bc82b7058203bc0d486eb056a125a160c2c1022905e608a830302f21bac160ce8f0ece1d0c01a42bf8e860a320d6c1150ece1d0c0d6830302f209e4375803512750aee1bf8060835b0aec0d680ef1df106b615d82bf1ba6160c0d642bf857606b436c858301ce0c844098167112d06b60d6893a85771d0c08a876700690ae620589c900c228ea15bc57f0da21ccc39582750c223cea0b2c1710a4d04563a1811502ca0a344ae4115809e03bc36c8aeb0b0607dc0b888131ba60454190404f809e1f5442842b582ce09d2027c04f10a10a3e3aa828e809f1d0c3f082b50fde1f840278a10856b000474242b38256041a158c37f1e4d0a260bc86de809f1fbc3a1873d0309010e027804281cb03940214047808e010a08ac115008505ee144817a801f0a2400742af8512219a156cf610085089611280428557201402142a585e2010a09ec13d0085056e0ad8042854320ec021429b901e)) (q (ReplayFast.packedGroup 6 0xf2c38c80fb00b207b4123861500ce027454185fd008201147228a68813b288449281db00021584140812b05b210746d1885d10c221940678853165a20844508d611eb2361c099824913de006455680b480cf00042bc80130b821b2405d828909f20824033806d1029019e2bc86c90b8209f45348283025600044e983d701fa07b40e7809d019e019c1bb83a900c227ba07ec57901de01740ab80fc851302ec00980050d9217042bc800102560a241bb83a903ee27bc16c83d11a4a105c13e885d10c229a45708b2d163e1e2c3a2855b0a6207d4603805913a50a2613d80678b8215e403342838b8215e4124805700cf019c6e981d28323084c11c417f87a205fc0c8824f02cd09fe1bb864b04f72ddc03142798e722a6213ac1cf02c9044e03b811284e7004c13442719f6a08420f0c1e303c2025a134c05f115d099e4aa835b141100460088d0c8457072410840698d6616c403484490979086e3f3802b076a05ca0e5c02b076a3c120d7c71913a506460958c571aea015c1bb837b0515063e5048159820e063a094c1b30db50446286856500ee151a02ac3a100a9034e28680d281af017c2d5824701ae08ac0d785ce820f3a1c02ac19102220a8c0ac87e10252015447d8a050ad2072a02ac12908d205643f087a7020e0a7c088848b140a118c0e089c5056601520e0c05f05fe091c2ee803c825332ac4ff40818a1a04a404087d903822e2c10d415984ce3a8c4ff40559b36277c02a830102b1099e08882a30b560c6450288fb10a109762e982148223345c3a582670af6345c00183190ede1d0c29e8a0902221c843a0802b00da0bfc30887350642194427082531ade1a5430a81238be20852088c53d0cb2000c4a28d170632281475189ff0ab21dbc4e2812304ba04441e5884f1905099e68b874c84bb084448f820c83970a8c5e489ff11f628140c6830f0382086c25285b90395087e0d68197042106ae0d58340840306dc391417582ea087a0fec17503f905be0ba820080f305d403c416b82ea05ba08ac17502d5039e0738114845b08b408a425b8b8e04520efc1df022906560ca811483df07bc08a424f8b9a0452125c3af022909261e0811484870eec08a4241876604520aec15d022908e63c2862684571e142fc42258f0a103210dc7850be504de3d28136842b1e7409b42118f4204da106c79f026d082e3d1813684071f7409b41fb8ade04da0f5c5ed026d07a6200813683c70fdc09b41e187ea04da0eac5eb026d07361f6813683930fcc09b41bd8f3204da0dbc6e1026d06ce27a8136835f1e5c09b41ad87fa04da0d4c7cd026d069e3e88136834b1f2c09b419f8fae04da0cec75b026d065e3af81368327159c588404f85b2013a0c5c1e3002502761aa809c83030e8c0c040c38eb2030a062c759018903fe1a882ba805303fc014406186a201820c4c5610f59061e0e786e8830b1ae47ec40b786a602da04cc5110131060e000832a82ff04ac6a3417980be35320b6c30d02d9045e3ac811682e7017c0d3417185f214ea0b3c2750ce10506180814082c31adc34840038392000a0a9c2ff0c89053602f8e7c8247102c091406b802a01aa09ec563158100de02f8036825f38d4001412b8f620002091c9c502560d5450740c98246032469741218a3e32e208fc013000904662f181368017103c3dc87c30f8a2a1c0058a8281c31cec0708b6c81eb1cec07040f192b6017c4ac40e98aa2316a070c00106ca04da05ec5c9027902c63e78136815f15ec54c4027945624bc2d48a5502fe060c3438026814b0bfc04d80af068502861e6832c81071b3c36a827280ff0e9c08a40778bce04da02dc58100b501d6052871c80d722bc0fb828305423672032c1a502290106032850d0ace168410840258b7a045200fc167076a03c400f8025049608ac621810e8063038c07b88b08027002c00987570fca16dc611805f17861f9400985b70eae002c6118b828017017c005813700ea2e0c01887e5002616dc3ab877f07e20454046800b06ee04dc02f807500d628244f787b106b60f446a3885d10a62cb41b0834b1aad00f61238ac280631f9400985b7001607d4287857d041a061c05e4013801604dc3f2805f002601d403f81f10b82046443f878309ee1ca43958759010600f405880e1008202a4050803107822e0a018c0b10f06129c01881fb036201dc2958b4908aa10fc0a9827104ba089c120821a80ef148c2688249004a01da050c61f138e06dc0c94041807a020c0058137002607c43f2887f0eb217043c180a10afa010414989c7048603bc13840e1810600f40058137002607c42e087e5006201fc25486370366194a01ec083001604dc00981f10fca21fc3ac87290b82046427b80a100fe18a4312857d0aca174c16881f5007a1e0c1bb80e10a821c72070c2cf026e017c03a86cd0e22142411a80e10f62270c1ad8afc81c3277c50289c504162272041c7e5001604dc00981f1023213dc03f8082815306cc1c680c70241020e2a0872680ff004c3f2807f010613f4005813700261f9426a86bd0d02176a050c6c910fd020e005813700be004c03a8b830026002c09b808309aa1af43f2887f0eb21cac39484f70bb61714018878301c20f04054872309ba022c04880e90206159405040e98026002c3f280bd0afa07ec0ea40a984b6095c12e83210436) (ReplayFast.packedGroup 6 0x4417f824f00e20194000840b150a274c02f81a5017501c60228301002e0044127837d0b82076c00085a905fe102c0928303060a0ad4399872d002a07dc4ec80f90f4e06a40028f5d00c2219453788a118d6032c5224065808a0c0400b8011049e0df42e4812506060c1415a85b9001217040ed800105fe1ccc03280db0afe159c4ec8a6f00c21e9c3e38073152501960228301002e0044127837d0b9204941818305056a16e400485c103b600042d482ff00e201cc032807b00f30df42058dfd10c620cc24080bb139101ce3968731029a05cc0db820d03fe1a72038c001034a06a4032c9d9148a2a4c1e680711661004602282ff081604941818305056a018c180873314ba244c2a7844708a6405c03287a70022000400b8073034a02c40d489d9150a29142c6808f15260f3403c837b1a1d01e654984eb0602005c17f89d9079a00041818305056a1ccc39681f70f02098c0ea85a7029e2c642a6845908de21cc43d885315a63d740ae8363012901ce00b840b010e01cc03c8015103901e600b80870f4e22bc20781430816017c678857b00f2076c668808080e700045428a87147e017c00a857b1e6e0dfc6688072810f005c0438a85150e274c00a8cf10af601ec1bf82d9145a29a2043c0170f4e103c033808f000a0054678857b0cd2050c0ed82b880cf017c40e40119fd202bc3a180650f4e103c092804506060c1415a80631226115422984470e6629742a782ff08161cb400680b1035216347c7874511ae20d403381f70f0208dc002801103aa169c58c854d08b21ce474c8a3e80cf3e3c0c4800480cb0114180801700ca021c0328125008a0c0c18282b50e66297417f806713b2017c2bd87c713ad019e02282ff0816207c03380b3024a01141818305056a018c48984530e66297417f840b06021cb405a80790efe092405dc00503060b6468f40b580be2a642c6801281670194092804506060c1415a873314ba1ee43df857b12d5019e032804500ce011400a88af010f1ce400540678e5a07dc3bf4065808a019c04380150cd60194057cc050089026639b8a8480cb011404382ff00ca039c0e780150e6e102c4ec80ff030501961bf8045010e0054182830300c6244c09282b508a6405c17f840b0e6e27640c18061038e073c032408780ce021c02f89ea810f019c0228301024a0c0c18282b500c6244c229873314ba0bfc03c808713c1023e7c78005150a19a45224087808a0c0c2078063024a0c1415a830105fe1ccc52e891308a6019c03c8cd10286102c00b8cf10af61d2c0ed865901030ae403d807385b201cc6fe4079881e050c4fb89db150e291c54a83cd0d5a0b643348739066a02ba033c125008a0c0c18282b5081e018c489845508a61ccc52e82ff06021cb43bd877f001a07dc124806700f208cc34682150386101c15e82c7005d01e6399872d00be004c35b858d0022075468e811511c5019e3968211041a1a34119801100be004c0ea858c809706cc106404581ea012a020c39d047900ee000800d170500e6127824b0efd0036000840f007200341a9835b03e600ec02c819a80770004207835b03e60d4c01d9015033500ee000804504920ea402085c103ae16a4207835b03e604ac2a7803b013e1764301889b165a1ce47f540418002103c1ad81f301de1ae429585270afa00ec6a28b73013e115c11385d90946043438c8ac10e722c0c7f5403b81ba0002006c039001a00ec02080570492093c03c80810aea3df42958527202e019a040c72d0e5602ca03cc24f03461e0c4e380c100cf186c032404180ae092412780410f021cb418f40418492093c0008743081e0104395850f0efe07c411c404180ae14ac2f28a4108ad00ee01d800d007201040958001081e01e40338861163e020400985c11f1e1d1405d813d147e07cc2ab810314d10206095807900ce218458f885d165a214c000840f0102153c09e855d0aa607cc4f28a3b202a143416e89c88103000409581090722103c3a28739002e199c45f8f8f0f121e2c1b08a2106be06642e9814f04d61a2424f88e302c212d426a407983ee0112020c03b001a00e400087430256103c3ac83a90602020414d8141017a115c020808f1f1e02d411c85c1034603940558099046e07b449080871c9a13540e787450462347446c8ad3083a0b3c087807901160a047a840b58eb202f40af8ddf046e1352047c0390eb20ea4006803b0102084c2eb85b902da018c156408186021d64000812b00ce21744308b2d163e3d6407b80ef01c607b409e8745117e3e3c39c817700262f844858a6880cf0e4481a841700260b64002404186020ea43ac8eed06da09dc11f816909a900ee1eb80390002083c0cd400d8072019c020803b008a0ddc1d48cfb000201640f68d45025635d442e8739165a2f84690878b14d22a0c2e985671b9a064c006811b044e1b7201dc03900021ce40208067000204ac4e983d7007629a42b3850d01b6074c04081d700ba01145a2837715e902064e983d700021d0c095840f03da15840ed8081016a05fc6ba841d027627bc4f182cf0722054405e8287050a018c26a808f0322377a0e9c24f00ae327205ac3d7000204ac31c408187ae00040958b1a8083019c00080410176274c01d8a690ace016c040409d8606074a022cb771626018c77580868083000439c82ff0c8a))) (q (q (ReplayFast.packedGroup 6 0x6c0088a69013e2a1402f8a8300020e444aa8319034a049c5438cd10dee00d2016c12710a100460058a8500be2a0c034801b0022217c4328aed114200b403e829900062a1a016c52f05fe002c542805f15060004034801b12aa073c655851b1a8a01b451f80631de215ec14c80e9150e16a43b781a50ef61cd432885aa802314bc0058a850036017c54182d900d20e440088955039e106c1e58cab0a36054c6a2806d164628fc03186631de203ec2ac845b0af60d6427588731136230438380f308e6056c55686a3009204d2008c00b150a006c02f8a8305b201a41c8807d03ae106c1e58b23021a0bfc75d8c451129002e005801b00d20e4402d807112aa00240e7802d002229a40408077030e199c3308fe900ea27bc03089d300da1c6401e862d03723c34471838a80eb006c0348391001601d40388955039e01dc16c841f10c2208442e8ae1005a00445348fe90076061c33080810012016c04680b1010e274c0d68152810f0ea43b78f751d3e0f2c0678137017e02741304077802229a4034807112aa073c01d805b0016006c1c88a8300ee274c03089ef1fd206a4046407795060204008807112aa002401d805b0e8601a400d840f1a8a01b428d889500c61b44589852b010e1cdc2c68a8709121dbc03b87df0e6a12c4270408795063624009821f02e902062e98081010e3fa2040c02d00e22554034801b0102061a043c01114d201a40388955039e002401d805b00161d0c00d8391150601dc0d480130962143c0f5808d0c6e27bc03089d30a36127403186d109c214ac2c68489090d02060088a69005a01a40388955039e01d4005801b07220b64330841f10ba30c429a80fb020a06ba008c02d00e22554004803b00b601a400d850d0022075439b8a870ede1cd402280770cce061a03bc76f150620ac0d4877a802300ec016806900e225540e7807500b6002c00d839100ee327439b8a870ede00443a288ab11b22a0c56981a904e100463b788bf00223e3a03bc03b0a1a00b4034807112aa073c00480750016006c067806300ee159c39b8a870ede1cd42a48465117e2f7c2a640778a1a073c00583910a8e03ec098882110c2107c20c82d907962a0c39b8a870ede06a4108402d80e2255401d805b0a9e04f42ad856114d2031c088811300ee02ac031847b08fa11dc01680a90c4101c602d810301de01d401d800b00d21ae429585270a9e16042be846300e2274c39b8a871eb227bc05b885d10c22b8458f80a10e8a08d445f81291f1d01c607782ff1a8a01c45b940758076016c034840f06a6099c4e980ef05fe3514036805916e614ac038c45717b6129408680d900e601c41a1405b80b617047f4405b8b52002c00d80690722103c0eb805b12aa099c00487370ac22a1c01d85b90b923ebc03a89d3010200ec543876f0012021c1e583cd13de02fc5f586990d3604dc0698734810f1584004800b0832150c42e85d315c2320c1978a6901f614342a6819308ca18b2040c0690e6e00ec543876f0ac2075c2d4800b00360e443bb83a913de02541e6825d0a8501d63b785a900da1cd4317869500c635843bb808680b71cdc02d4073835a0d0a02dc0ef0d7201a4543803b1eb227bc03989d306a60f3405b805b10ba153c2ae8ae1128228fc19780fb168901ce2dc85c91f5e03bc7ac876f0d720bfc5b98d610e6a2f6c3bb8695021a2d241068071837605aa02dca870b7217247d7803b0ede03bc03481d70b52002c00d839100e22a0c16c87c115b628fc330805900ba160402d84df168a398c06440718b921dbc0d486b7036e1df40c587450cb201d438f805d0b02398c31b401183520042034c40f00e625540348057003602046b0807106ee09240478a8500be01ec6558cd105b228fc0c2857b0ad229a423180d70cc6116c353833511820f2c5738d950c85023e02b80690e6e01c2040c06900ae0c845ed807312aa102c4e9840f00d2015c00d8071063e3ab403f89ef079a1cdc54281c500f629a43de82d9186e320a039c06900ae01c435c8ebb023a0262038ca8704920c7a034c057001225541818305112a08bc1928249150e019c2c1809880cf08bc19280eb032a374a00dc015150a1cdc00d8a8703ee0a54031401b950e07dc00d895500120a1a00dca8703ee006a032c1c904190116286856701b60d740b3401183660852006c4e500d100260328fe9010200440398733008a04941818305056a019403385a905fe102c180872d0e6217042e485b9049e00343e280090722023c04a869d045201c416181a9026e174c30188a515a637f40024095836e07ec27c89f10009023e2d4872d0eea1a34043c20d04760852040c125008a0c0c18282b5002201cc03285a905fe0c04399872d010217042e485b9049e07dc0068009046e1df40d480050816005c3e0819b06fa1f1403086470e72036c2b38a6881033fa4032407383b609d2033c54f01b604f2032c04500ca019c00a88ae80cf019403380730002049c4574073808a0c04008806704e6059400b82ff081602ec42889d880e30c0c180872d04520984161820c80cf01940228301081e050c00b80110b520bfc205812506060c1415a873300e2019c205807300f6076c205839305b237f44ed8c8d10c629c441985690902036c523407395320e4c5494071950a2a1c02f8393150501960228301002e) (ReplayFast.packedGroup 6 0x1dbc06780631d3e060c6f18a6f0b36030c39a8b190432064c0de836c804f256c09c8351072237f442f88a90012008416c86ad0dea1dbc0eb80bb191a378c53785670e6a009c64e85290eee295422383230c5a087432d8634804f0b644ad81d70722323453785671bc60d446fe88631066217c417885d15c224bc51587c70d5a033c03187d9040e196c0138de10e0e35ec022858f010500660d28ea2800f1d9c1c881d7000a01ec01a80f1027200841a8817303060ea42978555020a005c64683cd059e320c427882502663a7c00c80cf02fa165423480b500d22e2c0a6400380ca015c0118391001e075c00580070f8e0b6401680ef00063d6409c8a45002e0f3442d402d8046001c16c800f0f8e002c356806500ae0e440eb805d0b0203bc01580030d72028c02c875101b6398c7ac81391b9e1ddc52a8d9d02de005c223832115960f3410e802d0836196c30b400780ca001403d8035005e03bc35c800705ce18dc025806100a6029a030d03d00421dbc01180610c3a08441b880b880c33f6c18b8149021606c4066404b800a18dc0df804b04aa0964030404b837e06d40a2402f806a00140328057001e01742c080ef01462e2c731814d02e205ba003c0ef001e1dbc002803500f6008481e83a9009601a435e814d184a115c003822f020200bc384824d058e0832034c76f0ef601a452a8acb036e0832034c76f0ef6172452a85070401012e2a081b30096085456581c30c6e025c0388f31048a04842834061806a01ec002876f064236740298265028a097c25487110419015e005873900c2014401d824900d2015c0364069849200aa030c00b0e72002c030806780f62072030c0510046003c00586ad05b200ec030813900ce015c655827f0e7a25744ed8a47001219a42408185066a23042b483cb15ce29c40d5815280cf00ec03080670271018601d80510016003c034881d00ae0c9c3e381c504fe01b403f80170e7a257453881db00c101b66c78009063d01a601d800b103a019e02b86b90b06314c08e806703b900ae36c903c8047002c39c818f00d201b4070802b02a2008c004825080db01b400540698016063c03480f500aa26fc00a827880d3002c39c805500162a64011806e806b06940d48a92801f003c0348035076a019603a800a806b080c01a81e10ede080c2198065041618343bf40758e72011a035c28f1a6501a6005800f00aa1ce410b8a9880cb10cc21881e70701016e068803e80ab1cf4005402d833a07ec1064023802a01ac4ad400f80161ce4007401384f63582007c00f005a04e2007c18f00ea003c00980b1004607d402a80f506a200ac05d8117002d008e19380750b8215f401d80ef020603f4011403b808e002a007c76f016221fc3b3805b00d2019411b82210056038400781190076238a03ac00b005a2072039c739001501c60d980ac80db01ac023403b8b8215f40ab803a80d3005454c876f016207dc2ba4065832e07642ba405b8ede016a02ac76f0162096c0fa805501ea00aa02dc0b1045a15d202ac2490efd01460838a0e80730c1c03980fb06b1002e01c8a8700160f9201cc00b170600e201dc62303ca045201cc039141200ec00589b701ea255454281a515d500e600580390fc6402201cc00b1706016c542805f00f616ac03a817b00ee0c6453480390ee201444e9874d0afe28fc47d822b00ca17c4048865480a3002c4db803900ee01c44aa824303a20354542831914d216ac1a68105195e01b201cca85063229a403b85ab00f600e44e9874d027e15fc47d8a3e80732a1418c8a6900ee01c44aa800b136e0d3401c89ef00aa01443b7405580ee01c44aa8a8500b6017c03a817b0efe3cf42d4824f00d23eba01cc07700e22554542831914d2155402d805f00ea05ec207800b136e01543ac8039099603540e88faf10461a4c1e58433086219e41b5407790a22a1203ac05b028e08dc1108ddf1f5d01c60018a8480b7002c5c18a85025e2554542805b0eaa1dec2d4877d04860554034c06900db3a8c51f406983a2002c4db80d500be2a0c3aa84b109d6157c2d5831914d223ec4248069195e0d344e9822b0ba60d6444d860080d329a407d810513a6072411583470be2095c0a5405b80d23ebc2e4877b0e561dbc02d8a8500be02245418a3f0b56215c18c8e1680d31d5c6af405b80162dfa00dc759011a0604111401185d21012005c00b1412006c0088a8680471ae4011401b8036026201ec1c9014900d60fc8d7c8037005400d8a870016282401a8377048204bc4aa821700be334454186f7195628fa01acb7716262f6c59088948037002c5048011876a40745898bdb112a03dc401400b80162a1402f8a8300221f1c3de8857150d004600d800b150a017c54182d9000201a41c88011006a25540e7840b083e217c576805b007a060a02dc05f150606940938299150d00f6005800100d2006c542805f15060b6401a89550022274c68f8017032e14bc2058009007a0ea408b8205011a377c0f481630d4a085201ec391039e017c54182d9083e218c419885f15da21745708a87053215ec3a486590dfe1b3406f820c806b006c0058a85000201a403e803514d2000c0eb805f15062a1c2d9829911d222840748c53147d00d603e805f15060b642bb8c4d0e9e069432c8a8719a20a6447388330d4e00d2008c00b00d2)) (q (ReplayFast.packedGroup 5 0x144006803b0012003c00287b300161ab45bd8011118214342b489fc800f0004028800f09d604bc3d98327038a118c00885ab0fc6001c4ae8a71002e17645848787046a1b342e74011801e23ec02183b5203a2c4c0189038801f291c1da901d16260a4443c400d9956002602a8a9900060004028803b076a00fa002c00b0e7a01cc002811f0019001e1ce80411e650016039800500aa001c0018065001a000422083b50fce002402f802105ee00cc218801b036a089404581fc801305e402f80090eaa3e4a003c005000e017c09280030002110403283130395001e02a800c8007002c39e8007001e005433580070006002c0d3828f0e7200540a8826d16b2007c6ce400f801630fc0038003034e1dbc0a38ddf017a051c3b781a7027e09bc0e6806a801b2a6402f8a94800f002c39c800b0006004c008800b0026001c2d5881c800f01cc0098065000e000c007800b004600140088025005600f400c800d070a20743a5874d1d46153c013801d005204b44e4402b803200341bb839d002e20743a5874d1d46153c013801d0e7a00a64ed81c91a8a311404d88db04a6038c5b94027945e04b450a401d9d460c6439e865b1266291c53884eb020a116c0148329156a223c40d883110160f7455880490ffe0212006c65b0d5a256c4a388f912ba1d3401b82990b663a8c2a788e711d2252c41988a109d6003400e86fd034217fc36785d50632254200cc0110482006417a809303c2077c2194025802e07340764023802609a200cc2410862006421b401380161ce4009401983de0782009c76f000601941da81a71e7a308c562901d002608cc01f8b130e9a12bc2908eea8027000c0328313043500263be8179004a0532003c0730016000c00380088023067c40e40098e7a04bc54c400780ca000c1da81a7000e002421886ef086500260f1801103c1001e00181a70ede2b1461183b5203a132c7b88b13095e08ca001c00b02b201cc03280570046003c0058003000e019c45780090e7a0b6435687c70722075c4ae8a470abe19a424084eb066a230446688cb07962b4c4508db30c0a102c2e9801302a606340ba803914e1002601585830ef205d2003c003001632ac40e400380ca015c0118391001e075c005876f0006001c3e38019004e06942d583190e961d34062854f002e00bc031806d0d7200b44a5800905720c8439a825309de18542588695024500be00b86f50a362ddc03c894b005b013c24040278272256c522835100990066011800f00ae019400180070016006401380171eb20194005800f0046015c00180070032256c0138017075204e41a883911bfa218441080090042) (ReplayFast.packedGroup 2 0x6002c0028739000100160058739001600140038046800300040284007802a016a002c00b0e72002c39e800300020144004821700760024001800100a2003400580050d5a04bc0078669000e00442d586330a7a1f8c2b48bfb0382276a008c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287717 : (runProg 6 (evenMask 217) (s2287717,get4 s2287717 0) p2287717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h84 h92 h106 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287717 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3325,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z808,Z4068,Z808,Z808⟩,Z1595,Z2457⟩,⟨⟨(R u7 Z315 7),Z3670,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1070 u69 69),(R Z4153 u114 114),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1853,(R u84 Z2692 84)⟩,⟨⟨Z499,Z3903,Z499,Z499⟩,(R u121 Z1268 121),Z2056,Z2882⟩,⟨⟨Z676,Z3979,Z676,Z676⟩,Z1506,(R u106 Z2264 106),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z871,(R Z4091 u114 114),Z871,Z871⟩,Z1634,Z2483⟩,⟨⟨(R u7 Z342 7),Z3762,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1123,(R u101 Z1889 101),Z2754⟩,⟨⟨Z544,Z3924,Z544,Z544⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2156 106),Z2908⟩,⟨⟨Z702,Z4016,Z702,Z702⟩,Z1529,(R u101 Z2316 101),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3528,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z4109,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z415 65),Z3826,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1167 71),(R u101 Z1933 101),Z2795⟩,⟨⟨Z581,Z3943,Z581,Z581⟩,(R (R Z1389 u92 92) u123 123),Z2205,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z749 71),Z4033,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1545,(R u106 Z2367 106),Z3281⟩⟩,⟨⟨⟨Z247,Z3616,Z247,Z247⟩,⟨(R (R u84 Z1018 84) u92 92),Z4129,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z1799,Z2652⟩,⟨⟨(R u106 Z473 106),Z3874,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1210,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨Z635,Z3961,Z635,Z635⟩,(R (R Z1470 u25 25) u61 61),Z2242,(R u121 Z3149 121)⟩,⟨⟨Z788,Z4051,Z788,Z788⟩,Z1566,Z2409,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4073 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1603,Z2462⟩,⟨⟨(R u71 Z320 71),Z3716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z4157 u114 114),Z1076,Z1076⟩,Z1859,(R u37 Z2716 37)⟩,⟨⟨Z514,Z3907,Z514,Z514⟩,(R u121 Z1276 121),Z2060,Z2886⟩,⟨⟨Z681,Z4002,Z681,Z681⟩,Z1510,Z2268,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z895,Z4096,Z895,Z895⟩,Z1647,Z2487⟩,⟨⟨(R u71 Z363 71),Z3776,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1127,(R u101 Z1895 101),Z2764⟩,⟨⟨Z554,Z3930,Z554,Z554⟩,Z1346,(R (R u106 Z2167 106) u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z707 7),Z4020,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1533,Z2329,Z3266⟩⟩,⟨⟨⟨Z156,Z3574,Z156,Z156⟩,⟨Z958,Z4113,Z958,Z958⟩,Z1724,Z2627⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1174 71),(R u101 Z1938 101),(R Z2804 u114 114)⟩,⟨⟨(R Z596 u92 92),Z3947,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1393 u123 123),(R Z2220 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z759,Z4038,Z759,Z759⟩,Z1550,(R u106 Z2372 106),Z3285⟩⟩,⟨⟨⟨Z267,Z3620,Z267,Z267⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4141 u114 114),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z1818,Z2659⟩,⟨⟨(R u106 Z479 106),Z3878,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1217,Z2025,Z2843⟩,⟨⟨Z644,Z3965,Z644,Z644⟩,Z1477,(R u106 Z2252 106),(R Z3182 u61 61)⟩,⟨⟨Z795,Z4055,Z795,Z795⟩,Z1581,Z2418,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4077,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1608,Z2468⟩,⟨⟨(R u71 Z330 71),Z3722,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z4161,Z1103,Z1103⟩,Z1867,(R u101 Z2734 101)⟩,⟨⟨Z525,Z3912,Z525,Z525⟩,Z1282,(R u121 (R u106 Z2100 106) 121),Z2892⟩,⟨⟨Z688,Z4007,Z688,Z688⟩,Z1514,(R u37 Z2278 37),Z3240⟩⟩,⟨⟨⟨Z87,Z3463,Z87,Z87⟩,⟨Z907,Z4100,Z907,Z907⟩,(R Z1654 u92 92),(R Z2537 u114 114)⟩,⟨⟨(R u71 Z368 71),Z3789,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),(R u101 Z1901 101),Z2771⟩,⟨⟨Z569,Z3934,Z569,Z569⟩,(R (R Z1365 u25 25) u59 59),Z2177,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z733 71),Z4024,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1537,Z2344,Z3271⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3579,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z999 84),(R Z4120 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1751,(R Z2642 u123 123)⟩,⟨⟨Z441,Z3858,Z441,Z441⟩,Z1184,Z1957,Z2808⟩,⟨⟨Z602,Z3952,Z602,Z602⟩,Z1400,Z2228,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z771,Z4043,Z771,Z771⟩,Z1557,Z2379,Z3294⟩⟩,⟨⟨⟨Z287,Z3645,Z287,Z287⟩,⟨Z1032,Z4145,Z1032,Z1032⟩,Z1842,Z2678⟩,⟨⟨Z483,Z3884,Z483,Z483⟩,Z1222,Z2031,Z2856⟩,⟨⟨(R Z650 u69 69),Z3970,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1497,Z2256,Z3193⟩,⟨⟨Z799,Z4060,Z799,Z799⟩,Z1585,Z2430,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4083,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1629,Z2478⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,⟨Z1117,Z4165,Z1117,Z1117⟩,(R u37 Z1875 37),(R u101 Z2742 101)⟩,⟨⟨Z535,Z3916,Z535,Z535⟩,Z1320,(R u106 Z2145 106),Z2900⟩,⟨⟨Z698,Z4012,Z698,Z698⟩,Z1519,(R u101 Z2304 101),Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4104,Z935,Z935⟩,Z1659,Z2601⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,(R u71 Z1158 71),(R u37 Z1912 37),Z2783⟩,⟨⟨Z574,Z3938,Z574,Z574⟩,Z1379,(R Z2195 u59 59),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z742 71),Z4029,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1541,(R u106 Z2361 106),Z3277⟩⟩,⟨⟨⟨Z185,Z3596,Z185,Z185⟩,⟨(R u84 Z1008 84),Z4125,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1765,Z2647⟩,⟨⟨Z467,Z3864,Z467,Z467⟩,Z1197,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨Z626,Z3956,Z626,Z626⟩,Z1410,Z2232,(R u121 Z3138 121)⟩,⟨⟨Z776,Z4047,Z776,Z776⟩,Z1562,Z2388,Z3298⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3658,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1056,Z4149,Z1056,Z1056⟩,Z1846,(R u84 Z2682 84)⟩,⟨⟨Z487,Z3895,Z487,Z487⟩,(R u84 Z1227 84),Z2052,Z2868⟩,⟨⟨Z657,Z3975,Z657,Z657⟩,Z1501,(R u106 Z2260 106),Z3204⟩,⟨⟨Z804,Z4064,Z804,Z804⟩,Z1590,Z2435,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,Z4069,Z809,Z809⟩,Z1597,Z2458⟩,⟨⟨(R u7 Z316 7),Z3675,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1072 u69 69),(R Z4154 u114 114),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1855,(R u84 Z2693 84)⟩,⟨⟨Z500,Z3904,Z500,Z500⟩,(R u121 Z1270 121),Z2057,Z2883⟩,⟨⟨Z678,Z3999,Z678,Z678⟩,Z1507,(R u106 Z2265 106),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,(R Z4092 u114 114),Z882,Z882⟩,Z1636,Z2484⟩,⟨⟨(R u7 Z343 7),Z3763,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1124,(R u101 Z1890 101),Z2757⟩,⟨⟨Z545,Z3926,Z545,Z545⟩,(R Z1339 u122 122),(R u106 Z2158 106),Z2909⟩,⟨⟨Z703,Z4017,Z703,Z703⟩,Z1530,(R u101 Z2317 101),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z4110,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z418 65),Z3827,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1169 71),(R u101 Z1934 101),Z2799⟩,⟨⟨Z583,Z3944,Z583,Z583⟩,(R (R Z1390 u92 92) u123 123),Z2207,Z3052⟩,⟨⟨(R u71 Z751 71),Z4034,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1546,(R u106 Z2368 106),Z3282⟩⟩,⟨⟨⟨Z259,Z3617,Z259,Z259⟩,⟨(R u84 Z1019 84),Z4130,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1813,Z2653⟩,⟨⟨(R u106 Z476 106),Z3875,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1212,Z2011,Z2837⟩,⟨⟨Z637,Z3962,Z637,Z637⟩,(R (R Z1473 u25 25) u61 61),Z2243,(R u121 Z3150 121)⟩,⟨⟨Z790,Z4052,Z790,Z790⟩,Z1568,Z2411,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z833 u25 25) u49 49),Z4074,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1604,Z2464⟩,⟨⟨(R u71 Z321 71),Z3718,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z4158,Z1079,Z1079⟩,Z1860,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z520,Z3908,Z520,Z520⟩,(R u121 Z1277 121),Z2061,Z2887⟩,⟨⟨Z684,Z4004,Z684,Z684⟩,Z1511,Z2269,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),Z4097,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1648,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z365 71),Z3784,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1128,(R u101 Z1896 101),Z2765⟩,⟨⟨Z563,Z3931,Z563,Z563⟩,Z1358,(R (R u106 Z2168 106) u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z716 7),Z4021,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,Z2332,Z3267⟩⟩,⟨⟨⟨Z159,Z3575,Z159,Z159⟩,⟨Z961,Z4116,Z961,Z961⟩,Z1728,Z2630⟩,⟨⟨(R u65 Z428 65),Z3831,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1175 71),(R u101 Z1939 101),(R Z2805 u114 114)⟩,⟨⟨(R Z597 u92 92),Z3948,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1395,(R Z2221 u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z762,Z4039,Z762,Z762⟩,Z1553,(R u106 Z2373 106),Z3291⟩⟩,⟨⟨⟨Z284,Z3635,Z284,Z284⟩,⟨Z1023,Z4142,Z1023,Z1023⟩,Z1824,Z2661⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,(R u84 Z1219 84),Z2028,Z2847⟩,⟨⟨(R Z646 u69 69),Z3967,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1494,(R u106 Z2253 106),Z3186⟩,⟨⟨Z796,Z4057,Z796,Z796⟩,Z1582,Z2420,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4078,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1609,Z2472⟩,⟨⟨(R u71 Z331 71),Z3724,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z4162,Z1105,Z1105⟩,Z1868,(R u101 Z2736 101)⟩,⟨⟨Z526,Z3913,Z526,Z526⟩,Z1288,(R u121 Z2102 121),Z2894⟩,⟨⟨Z690,Z4009,Z690,Z690⟩,Z1515,(R u37 Z2285 37),Z3241⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨(R Z915 u114 114),Z4101,(R Z915 u114 114),(R Z915 u114 114)⟩,(R Z1655 u92 92),Z2560⟩,⟨⟨(R u71 Z369 71),Z3791,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),(R u101 (R Z1904 u69 69) 101),Z2772⟩,⟨⟨Z571,Z3935,Z571,Z571⟩,(R Z1366 u59 59),(R (R Z2191 u41 41) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z736 71),Z4026,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1538,Z2345,Z3272⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3589,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1000 84),(R Z4121 u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u106 Z1753 106),(R Z2644 u123 123)⟩,⟨⟨Z451,Z3860,Z451,Z451⟩,Z1186,(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨Z605,Z3953,Z605,Z605⟩,Z1401,Z2229,(R u121 Z3132 121)⟩,⟨⟨Z772,(R Z4044 u114 114),Z772,Z772⟩,Z1558,Z2382,Z3295⟩⟩,⟨⟨⟨Z290,Z3652,Z290,Z290⟩,⟨(R Z1046 u5 5),Z4146,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1843,Z2679⟩,⟨⟨(R u106 Z484 106),Z3885,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1224,Z2034,Z2858⟩,⟨⟨(R Z651 u69 69),Z3972,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1498,Z2257,Z3194⟩,⟨⟨Z800,Z4061,Z800,Z800⟩,Z1586,Z2432,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3410,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z4087,Z859,Z859⟩,Z1630,Z2480⟩,⟨⟨(R u7 Z339 7),Z3758,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1119,Z4166,Z1119,Z1119⟩,(R u37 Z1879 37),(R u101 Z2745 101)⟩,⟨⟨Z538,Z3919,Z538,Z538⟩,Z1331,(R u106 Z2147 106),Z2901⟩,⟨⟨Z699,Z4013,Z699,Z699⟩,Z1520,(R u101 Z2310 101),Z3252⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3503,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z4106,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u37 (R u1 Z1666 1) 37),Z2604⟩,⟨⟨(R u1 Z392 1),Z3820,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1161 71),(R u37 Z1913 37),Z2788⟩,⟨⟨Z576,Z3939,Z576,Z576⟩,Z1381,Z2200,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z745 71),Z4030,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1542,(R u106 Z2362 106),Z3278⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3613,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1009 84),Z4126,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1773,Z2648⟩,⟨⟨Z469,Z3866,Z469,Z469⟩,Z1198,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨Z628,Z3957,Z628,Z628⟩,Z1413,Z2233,(R u121 Z3142 121)⟩,⟨⟨Z777,Z4048,Z777,Z777⟩,Z1563,Z2389,Z3299⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3660,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1058,Z4150,Z1058,Z1058⟩,Z1847,(R u84 Z2683 84)⟩,⟨⟨Z493,Z3896,Z493,Z493⟩,Z1228,Z2053,Z2871⟩,⟨⟨Z659,Z3976,Z659,Z659⟩,Z1502,(R u106 Z2261 106),(R Z3205 u122 122)⟩,⟨⟨Z805,Z4065,Z805,Z805⟩,Z1591,Z2436,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,Z4071,Z810,Z810⟩,Z1598,Z2460⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3690,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1073 u69 69),(R Z4155 u114 114),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1856,(R Z2694 u114 114)⟩,⟨⟨Z503,Z3905,Z503,Z503⟩,(R u121 Z1271 121),Z2058,Z2884⟩,⟨⟨Z679,Z4000,Z679,Z679⟩,Z1508,Z2266,Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),Z4094,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1641,Z2485⟩,⟨⟨(R u71 Z361 71),Z3764,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1125,(R u101 Z1891 101),Z2760⟩,⟨⟨Z546,(R Z3927 u114 114),Z546,Z546⟩,(R (R Z1340 u92 92) u122 122),(R (R u106 Z2164 106) u122 122),Z2910⟩,⟨⟨Z704,Z4018,Z704,Z704⟩,Z1531,(R u101 Z2322 101),(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨(R u84 Z950 84),Z4111,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 (R u65 Z1704 65) 101),Z2621⟩,⟨⟨(R u65 Z422 65),Z3828,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1171 71),(R u101 Z1936 101),(R Z2801 u114 114)⟩,⟨⟨(R Z593 u92 92),Z3945,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1391 u92 92) u123 123),(R Z2217 u123 123),(R Z3077 u59 59)⟩,⟨⟨Z754,Z4035,Z754,Z754⟩,Z1547,Z2369,Z3283⟩⟩,⟨⟨⟨Z261,Z3618,Z261,Z261⟩,⟨(R (R u84 Z1020 84) u92 92),Z4131,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z1814,Z2655⟩,⟨⟨Z477,Z3876,Z477,Z477⟩,(R u84 Z1213 84),Z2022,Z2839⟩,⟨⟨Z638,Z3963,Z638,Z638⟩,Z1475,(R u106 Z2250 106),Z3155⟩,⟨⟨Z791,Z4053,Z791,Z791⟩,Z1569,Z2412,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4075,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1605,Z2465⟩,⟨⟨(R u71 Z327 71),Z3719,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1098,Z4159,Z1098,Z1098⟩,Z1865,(R u101 Z2729 101)⟩,⟨⟨Z522,Z3909,Z522,Z522⟩,(R u121 Z1279 121),(R u121 (R u106 Z2093 106) 121),Z2888⟩,⟨⟨Z685,Z4005,Z685,Z685⟩,Z1512,Z2274,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),Z4098,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1652,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z366 71),Z3786,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,(R u101 Z1898 101),Z2766⟩,⟨⟨Z567,Z3932,Z567,Z567⟩,(R (R Z1363 u25 25) u59 59),(R (R u106 Z2169 106) u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z720 7),Z4022,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1535,Z2333,Z3268⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3577,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,Z4117,Z969,Z969⟩,(R Z1737 u42 42),Z2632⟩,⟨⟨Z436,Z3832,Z436,Z436⟩,Z1177,(R u101 Z1940 101),Z2806⟩,⟨⟨(R Z598 u92 92),Z3949,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1397,(R Z2222 u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z764,Z4040,Z764,Z764⟩,Z1554,(R u106 Z2374 106),Z3292⟩⟩,⟨⟨⟨Z285,Z3642,Z285,Z285⟩,⟨Z1025,Z4143,Z1025,Z1025⟩,Z1837,Z2664⟩,⟨⟨(R u106 Z481 106),Z3881,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u84 Z1220 84),Z2029,Z2850⟩,⟨⟨(R Z647 u69 69),Z3968,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1495,Z2254,Z3187⟩,⟨⟨Z797,Z4058,Z797,Z797⟩,Z1583,Z2424,Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4079,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1627,Z2474⟩,⟨⟨(R u71 Z332 71),Z3735,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,Z4163,Z1115,Z1115⟩,Z1869,(R u101 Z2738 101)⟩,⟨⟨Z529,Z3914,Z529,Z529⟩,(R Z1309 u25 25),(R u121 Z2106 121),Z2896⟩,⟨⟨Z694,Z4010,Z694,Z694⟩,Z1516,(R u37 Z2291 37),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3477,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4102,Z917,Z917⟩,(R Z1657 u92 92),(R Z2564 u49 49)⟩,⟨⟨(R u71 Z370 71),Z3792,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1145 7),Z1905,Z2773⟩,⟨⟨Z572,Z3936,Z572,Z572⟩,(R (R Z1367 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z739 71),Z4027,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1539,(R u106 Z2356 106),Z3273⟩⟩,⟨⟨⟨Z182,Z3591,Z182,Z182⟩,⟨(R u84 Z1002 84),Z4123,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u106 Z1756 106),(R Z2645 u123 123)⟩,⟨⟨Z452,Z3861,Z452,Z452⟩,Z1191,(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨Z609,(R Z3954 u114 114),Z609,Z609⟩,Z1404,Z2230,(R u121 Z3136 121)⟩,⟨⟨Z773,Z4045,Z773,Z773⟩,Z1559,Z2383,Z3296⟩⟩,⟨⟨⟨Z293,Z3654,Z293,Z293⟩,⟨Z1051,(R Z4147 u114 114),Z1051,Z1051⟩,Z1844,(R u84 Z2680 84)⟩,⟨⟨(R u106 Z485 106),Z3886,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u84 Z1225 84),Z2048,Z2859⟩,⟨⟨Z652,Z3973,Z652,Z652⟩,Z1499,Z2258,Z3198⟩,⟨⟨Z801,Z4062,Z801,Z801⟩,Z1588,Z2433,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3424,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z4088,Z864,Z864⟩,Z1631,Z2481⟩,⟨⟨(R u7 Z340 7),Z3759,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,Z4167,Z1121,Z1121⟩,(R u37 Z1880 37),Z2748⟩,⟨⟨Z540,Z3920,Z540,Z540⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2150 106),Z2906⟩,⟨⟨Z700,Z4014,Z700,Z700⟩,Z1527,(R u101 Z2311 101),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3506,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z944 84),Z4107,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u37 (R u1 Z1672 1) 37),Z2613⟩,⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1163 71),Z1931,Z2793⟩,⟨⟨Z577,Z3941,Z577,Z577⟩,Z1384,Z2201,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z746 71),Z4031,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1543,Z2365,Z3279⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3614,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1012 84),Z4127,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z1788,Z2649⟩,⟨⟨(R u106 Z470 106),Z3868,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1202,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨Z629,Z3958,Z629,Z629⟩,(R Z1468 u25 25),Z2240,(R u121 Z3143 121)⟩,⟨⟨Z785,Z4049,Z785,Z785⟩,Z1564,Z2392,Z3300⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3663,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1060,Z4151,Z1060,Z1060⟩,Z1848,Z2690⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,Z1232,Z2054,Z2880⟩,⟨⟨Z673,Z3977,Z673,Z673⟩,Z1503,(R u106 Z2262 106),(R Z3206 u122 122)⟩,⟨⟨Z806,Z4066,Z806,Z806⟩,Z1592,Z2446,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z4072,Z811,Z811⟩,Z1600,Z2461⟩,⟨⟨(R u71 Z319 71),Z3691,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u69 69),(R Z4156 u114 114),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1858,Z2700⟩,⟨⟨Z512,Z3906,Z512,Z512⟩,(R u121 Z1274 121),Z2059,Z2885⟩,⟨⟨Z680,Z4001,Z680,Z680⟩,Z1509,Z2267,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),Z4095,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1642,Z2486⟩,⟨⟨(R u71 Z362 71),Z3775,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1126,(R u101 Z1892 101),Z2762⟩,⟨⟨Z550,(R Z3928 u114 114),Z550,Z550⟩,Z1341,(R (R u106 Z2166 106) u122 122),Z2911⟩,⟨⟨Z705,Z4019,Z705,Z705⟩,Z1532,Z2325,Z3264⟩⟩,⟨⟨⟨Z152,Z3572,Z152,Z152⟩,⟨(R u84 Z952 84),Z4112,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1712,Z2623⟩,⟨⟨(R u65 Z424 65),Z3829,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),(R u101 Z1937 101),(R Z2802 u114 114)⟩,⟨⟨(R Z595 u92 92),Z3946,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1392 u92 92) u123 123),(R Z2219 u123 123),Z3095⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1549,Z2371,Z3284⟩⟩,⟨⟨⟨Z264,Z3619,Z264,Z264⟩,⟨(R (R u84 Z1021 84) u92 92),Z4140,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z1817,Z2658⟩,⟨⟨Z478,Z3877,Z478,Z478⟩,(R u84 Z1215 84),Z2023,Z2841⟩,⟨⟨Z641,Z3964,Z641,Z641⟩,Z1476,(R u106 Z2251 106),Z3158⟩,⟨⟨Z794,Z4054,Z794,Z794⟩,Z1580,Z2414,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4076,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1606,Z2466⟩,⟨⟨(R u71 Z328 71),Z3721,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1102,Z4160,Z1102,Z1102⟩,Z1866,(R u101 Z2732 101)⟩,⟨⟨Z523,Z3910,Z523,Z523⟩,(R u121 Z1280 121),(R u121 (R u106 Z2096 106) 121),Z2890⟩,⟨⟨Z686,Z4006,Z686,Z686⟩,Z1513,Z2276,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),Z4099,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1653 u92 92),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z367 71),Z3787,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),(R u101 Z1899 101),Z2768⟩,⟨⟨Z568,Z3933,Z568,Z568⟩,(R (R Z1364 u25 25) u59 59),Z2170,(R u121 Z2942 121)⟩,⟨⟨Z728,Z4023,Z728,Z728⟩,Z1536,Z2343,Z3270⟩⟩,⟨⟨⟨Z178,Z3578,Z178,Z178⟩,⟨(R u84 Z997 84),Z4119,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u106 Z1749 106),(R Z2641 u123 123)⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,Z1182,(R u101 Z1941 101),Z2807⟩,⟨⟨Z599,Z3950,Z599,Z599⟩,Z1398,Z2223,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z770,Z4042,Z770,Z770⟩,Z1556,Z2375,Z3293⟩⟩,⟨⟨⟨Z286,Z3644,Z286,Z286⟩,⟨Z1028,Z4144,Z1028,Z1028⟩,Z1839,(R Z2670 u20 20)⟩,⟨⟨(R u106 Z482 106),Z3883,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u84 Z1221 84),Z2030,Z2855⟩,⟨⟨(R Z649 u69 69),Z3969,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1496,Z2255,Z3188⟩,⟨⟨Z798,(R Z4059 u114 114),Z798,Z798⟩,Z1584,Z2427,Z3309⟩⟩⟩,⟨⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨(R u65 Z853 65),Z4080,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1628,Z2477⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3756,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1116,Z4164,Z1116,Z1116⟩,(R u37 Z1873 37),(R u101 Z2740 101)⟩,⟨⟨Z531,Z3915,Z531,Z531⟩,Z1319,(R u106 Z2144 106),Z2897⟩,⟨⟨Z697,(R Z4011 u114 114),Z697,Z697⟩,Z1518,(R (R Z2299 u41 41) u61 61),Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3479,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z4103,Z932,Z932⟩,(R Z1658 u92 92),Z2594⟩,⟨⟨Z386,Z3793,Z386,Z386⟩,(R u7 Z1148 7),(R u37 Z1907 37),Z2781⟩,⟨⟨Z573,Z3937,Z573,Z573⟩,Z1378,(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z740 71),(R Z4028 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1540,Z2358,Z3274⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3593,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1003 84),Z4124,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1761 u114 114),(R Z2646 u123 123)⟩,⟨⟨Z454,Z3863,Z454,Z454⟩,Z1196,(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨(R Z621 u5 5),Z3955,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1406,Z2231,(R u121 Z3137 121)⟩,⟨⟨Z774,Z4046,Z774,Z774⟩,Z1560,Z2385,Z3297⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3656,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1054,Z4148,Z1054,Z1054⟩,Z1845,Z2681⟩,⟨⟨(R u106 Z486 106),Z3889,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u84 Z1226 84),Z2051,Z2863⟩,⟨⟨Z656,(R Z3974 u114 114),Z656,Z656⟩,Z1500,Z2259,Z3200⟩,⟨⟨Z802,Z4063,Z802,Z802⟩,Z1589,Z2434,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z869,Z4090,Z869,Z869⟩,Z1632,Z2482⟩,⟨⟨(R u7 Z341 7),Z3760,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1122,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z541,Z3923,Z541,Z541⟩,(R (R Z1337 u92 92) u122 122),(R u106 Z2154 106),Z2907⟩,⟨⟨Z701,Z4015,Z701,Z701⟩,Z1528,(R u101 Z2313 101),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z4108 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3825,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u71 Z1165 71),(R u101 Z1932 101),Z2794⟩,⟨⟨Z579,Z3942,Z579,Z579⟩,(R Z1388 u92 92),Z2203,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z748 71),Z4032,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1544,(R u106 Z2366 106),Z3280⟩⟩,⟨⟨⟨Z189,Z3615,Z189,Z189⟩,⟨(R (R u84 Z1017 84) u92 92),Z4128,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1791,Z2650⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,(R u84 Z1209 84),(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨Z631,Z3959,Z631,Z631⟩,(R (R Z1469 u25 25) u61 61),Z2241,(R u121 Z3144 121)⟩,⟨⟨Z787,Z4050,Z787,Z787⟩,Z1565,Z2408,Z3301⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3665,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,Z4152,Z1064,Z1064⟩,Z1852,(R u84 Z2691 84)⟩,⟨⟨Z497,Z3902,Z497,Z497⟩,(R u121 Z1265 121),Z2055,Z2881⟩,⟨⟨Z675,Z3978,Z675,Z675⟩,Z1504,(R u106 Z2263 106),(R Z3207 u122 122)⟩,⟨⟨Z807,Z4067,Z807,Z807⟩,Z1594,Z2456,Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287717 ok2287717)
