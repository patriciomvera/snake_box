import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2313457 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644097059) (lf 125356540198966) (lf 6644097059) (lf 6644097059)) (lf 34638576148527) (lf 106389051217826615441096736)) (node (node (lf 385055) (lf 3522871) (lf 385055) (lf 385055)) (node (lf 57727112224777) (lf 126458065109076) (lf 57727112224777) (lf 57727112224777)) (lf 1044953874766020744) (lf 57731273498665)) (node (node (lf 1237015) (lf 3244397) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 85837127663781805736280084) (lf 116558433779736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 6241869851) (lf 2056315))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (lf 1144019320927797406) (lf 7181459491)) (node (node (lf 2214731785) (lf 3293509) (lf 2214731785) (lf 2214731785)) (node (lf 32438613270563) (lf 131956697071716) (lf 32438613270563) (lf 32438613270563)) (lf 7315497029) (lf 1974505)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (lf 91882494582086001678942224) (lf 990910679573217476) (lf 9372026984762097385646)) (node (node (lf 8117414155484147122316) (lf 116558702215196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94902964506261946789871642) (lf 53332555767885) (lf 16846250171))) (node (node (node (lf 319495) (lf 3326235) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 14362001475) (lf 125905692598437) (lf 125905692598437)) (lf 46734412128261) (lf 13134568226422339960868)) (node (node (lf 12013707411) (lf 3391829) (lf 12013707411) (lf 12013707411)) (lf 59927477755949) (lf 909391) (lf 15772442795)) (node (node (lf 101715631349909) (lf 12482723847) (lf 101715631349909) (lf 101715631349909)) (lf 417811) (lf 122609976533143) (lf 1007735)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 139103322218709) (lf 1139548160517701820))) (node (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 14362001487) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12027736546106338197510) (lf 108202919607636519910162470)) (node (node (lf 1946329093) (lf 3408225) (lf 1946329093) (lf 1946329093)) (lf 8707709976289488486540) (lf 132506252353681) (lf 139104127639781)) (node (node (lf 50031738740763) (lf 16107044871) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674337337364) (lf 15101272279) (lf 1728691)) (node (node (lf 53330676293657) (lf 117659287601196) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021037) (lf 105785658228184424664121374) (lf 8523751521)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 139650191573046) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 1013431976714764496)) (node (node (lf 1433745) (lf 3244351) (lf 1433745) (lf 1433745)) (node (lf 89464347826474012186542088) (lf 123159664394326) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1695949) (lf 15638257893)) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 48933972254741) (lf 69826572574823)) (node (node (lf 103914654638235) (lf 126454038577176) (lf 103914654638235) (lf 103914654638235)) (lf 35737953558569) (lf 16846135515) (lf 8523833451))) (node (node (node (lf 4630814725) (lf 3358995) (lf 4630814725) (lf 4630814725)) (node (lf 24741763391493) (lf 647232) (lf 24741763391493) (lf 24741763391493)) (lf 4362592289) (lf 15772475619)) (node (node (lf 11879456909) (lf 3227975) (lf 11879456909) (lf 11879456909)) (node (lf 10994736881380318601250) (lf 138553901154406) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14832771277) (lf 1925227)) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 97318390276241) (lf 990910679573102740) (lf 62129856946225)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 68725718556749) (lf 8389615709))) (node (node (node (lf 1368199) (lf 3440927) (lf 1368199) (lf 1368199)) (node (lf 1026915284316102818) (lf 15301640259) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14295867589) (lf 130307497435301)) (node (node (lf 14161240211) (lf 3408215) (lf 14161240211) (lf 14161240211)) (lf 97318390292645) (lf 1958095) (lf 68726792478821)) (node (node (lf 7969714099905612644488) (lf 1597575) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 999917878962077846) (lf 1007715)) (node (node (lf 14966841503) (lf 126455112319016) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 139103322218653) (lf 8523735103))) (node (node (node (lf 42334217805837) (lf 3211569) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617059377319) (lf 15302516836) (lf 100617059377319) (lf 100617059377319)) (lf 14564253893) (lf 131407277777095)) (node (node (lf 86321931657363) (lf 3391845) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 6107603027) (lf 132507057823949)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 93696104730989123407855638) (lf 15101272277) (lf 8523800631)) (node (node (lf 123705863954585) (lf 131952938975276) (lf 123705863954585) (lf 123705863954585)) (lf 138551150198940) (lf 140202699612375) (lf 8389533761)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 12482895930) (lf 12013854883) (lf 12013854883)) (lf 105015911309471) (lf 1013431976446263456)) (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 138552827412566) (lf 101716705222821) (lf 101716705222821)) (lf 1794255) (lf 132506789404841)) (node (node (lf 47830836371475) (lf 3539313) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446959) (lf 12544182333624451366932) (lf 140203907735787)) (node (node (lf 103914654638229) (lf 92369446043676) (lf 103914654638229) (lf 103914654638229)) (lf 4362543129) (lf 14698569883) (lf 8255135803))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 15033172032) (lf 55528088969221) (lf 55528088969221)) (lf 680003) (lf 1876069)) (node (node (lf 11879587985) (lf 3244363) (lf 11879587985) (lf 11879587985)) (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 13758931085) (lf 7181459499)) (node (node (lf 48930482233353) (lf 10201653272) (lf 48930482233353) (lf 48930482233353)) (lf 797232803100295312) (lf 103366625961301253300994070) (lf 132507192107241)) (node (node (lf 6375596055) (lf 94569274638376) (lf 6375596055) (lf 6375596055)) (lf 138001528610971) (lf 105181121531399715726917660) (lf 14020088513050138345532))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 16107044931) (lf 1368103) (lf 1368103)) (lf 14295801989) (lf 1062975421309026468)) (node (node (lf 1946329107) (lf 3211609) (lf 1946329107) (lf 1946329107)) (lf 130303739125901) (lf 16174948557) (lf 62129722662957)) (node (node (lf 1269787) (lf 14228185172) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 48934106603545) (lf 811059)) (node (node (lf 35736342749213) (lf 100067101294636) (lf 35736342749213) (lf 35736342749213)) (lf 4362575901) (lf 139103053652125) (lf 140204511707358))) (node (node (node (lf 95117487743109) (lf 3424565) (lf 95117487743109) (lf 95117487743109)) (node (lf 8486285992611741450374) (lf 16107823216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15638143175) (lf 131407143297191)) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 6107586579) (lf 132507057627309)) (node (node (lf 837756402579759250) (lf 94568200896536) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091751) (lf 14564368537) (lf 13798732086115580952630)) (node (node (lf 123705863905425) (lf 12214337590) (lf 123705863905425) (lf 123705863905425)) (lf 35738356244527) (lf 9371950412022486253726) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 123157785346106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551833775) (lf 7181475939)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 131956428636256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1925339) (lf 16175145189)) (node (node (lf 84023517546408279781031942) (lf 3162487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62126769446957) (lf 121510330785941) (lf 140203773485231)) (node (node (lf 6936696433977169445004) (lf 10469507100) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12416639129) (lf 53332555816989) (lf 16980598971))) (node (node (node (lf 13221798021) (lf 3522841) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552483) (lf 16912449600) (lf 95119098552483) (lf 95119098552483)) (lf 1728707) (lf 13134568226422340206628)) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 15906726115)) (node (node (lf 84628054252200188107210760) (lf 11543085063) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1466419) (lf 103367511432038389123694614) (lf 1085498367919587536)) (node (node (lf 10805829783) (lf 11274838056) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 139103053766869) (lf 139104127525053))) (node (node (node (lf 92918464454789) (lf 3457321) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628003282983) (lf 17046683715) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 57731273252903)) (node (node (lf 46731190542357) (lf 3211615) (lf 46731190542357) (lf 46731190542357)) (lf 130303739076749) (lf 132505178579089) (lf 110016824881924623630434348)) (node (node (lf 50029725442067) (lf 15033491552) (lf 50029725442067) (lf 50029725442067)) (lf 1387141674337452068) (lf 1549291054346977304) (lf 2056403)) (node (node (lf 35736342732817) (lf 13087637548) (lf 35736342732817) (lf 35736342732817)) (lf 4094009373) (lf 1826911) (lf 1148555359906676926))) (node (node (node (lf 112710479093893) (lf 3359031) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663433) (lf 17047347326) (lf 26940786663433) (lf 26940786663433)) (lf 1044953874766020804) (lf 1071984270166769830)) (node (node (lf 954848893111279762) (lf 3539303) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702695) (lf 14698602707) (lf 139104127393965)) (node (node (lf 18143888236565) (lf 10201096216) (lf 18143888236565) (lf 18143888236565)) (lf 855785096552530070) (lf 15101272217) (lf 1769656)) (node (node (lf 1008894837821472912) (lf 13893025846) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 35738356211743) (lf 6510338129) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 6644129827) (lf 126456051843126) (lf 6644129827) (lf 6644129827)) (lf 34638576148511) (lf 123710025212121)) (node (node (lf 9961593105864873607174) (lf 3359035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128457) (lf 131955623329876) (lf 57727649128457) (lf 57727649128457)) (lf 1044953874766004360) (lf 62129454243881)) (node (node (lf 17044108140563) (lf 3309933) (lf 17044108140563) (lf 17044108140563)) (lf 16040452267) (lf 48933972369477) (lf 9298240007367613317292)) (node (node (lf 85837127663780156267462668) (lf 117657945423896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4362543159) (lf 6376087579) (lf 8389615723))) (node (node (node (lf 4630618117) (lf 3260687) (lf 4630618117) (lf 4630618117)) (node (lf 3020202019) (lf 139650460008506) (lf 3020202019) (lf 3020202019)) (lf 35738356260913) (lf 15504023779)) (node (node (lf 3288473609) (lf 3342661) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 138553766936676) (lf 58827831877675) (lf 58827831877675)) (lf 5167947789) (lf 16175145129)) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (lf 97318524526761) (lf 990910679573217428) (lf 9372022478413690945710)) (node (node (lf 8117414157133615890572) (lf 117658213859356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178124558541550665770) (lf 68725987057749) (lf 16846119099))) (node (node (node (lf 581639) (lf 3490077) (lf 581639) (lf 581639)) (node (lf 125905424130181) (lf 14362894422) (lf 125905424130181) (lf 125905424130181)) (lf 55531042021381) (lf 130307497681093)) (node (node (lf 14161191059) (lf 3490133) (lf 14161191059) (lf 14161191059)) (lf 90673421238059478307651620) (lf 1712335) (lf 9224444023324234498218)) (node (node (lf 101715094446217) (lf 12483354682) (lf 101715094446217) (lf 101715094446217)) (lf 3959873587) (lf 999917878962176198) (lf 974947)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 4362575931) (lf 123709890928797) (lf 139104060407996))) (node (node (node (lf 24740957921293) (lf 3440941) (lf 24740957921293) (lf 24740957921293)) (node (lf 88859811120685952352403462) (lf 14362992726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15503909063) (lf 108203214755541699262988326)) (node (node (lf 46731190509573) (lf 3490145) (lf 46731190509573) (lf 46731190509573)) (lf 8707709974640019669132) (lf 8855446076609906966672) (lf 130307900350637)) (node (node (lf 10404368998033204142098) (lf 16107233392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 123709622509721) (lf 137454121795762)) (node (node (lf 87046200935750735069642768) (lf 123156845821996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021021) (lf 140202833862875) (lf 8523751489)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 12482773050) (lf 12013838499) (lf 12013838499)) (lf 96114251527134608856825886) (lf 8302034753247350751392)) (node (node (lf 1695889) (lf 3277119) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678565896) (lf 125358687682646) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1679555) (lf 15638257893)) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 51132995510293) (lf 62129856897071)) (node (node (lf 121506840682651) (lf 131951596797976) (lf 121506840682651) (lf 121506840682651)) (lf 35737953558553) (lf 14832853147) (lf 8523833435))) (node (node (node (lf 9463472261) (lf 3490067) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 1695808) (lf 55528357437477) (lf 55528357437477)) (lf 96716463925156082222497824) (lf 15504007331)) (node (node (lf 10805715081) (lf 3342663) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 15906513101) (lf 7449976939)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 1761367) (lf 7584194665)) (node (node (lf 2080595991) (lf 131951865233436) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 51132995575837) (lf 68727732019261))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 1026913085091496068) (lf 15302418532) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15369609413) (lf 1062977070778040516)) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915460059301) (lf 1712209) (lf 59930565189677)) (node (node (lf 7969822186296669536392) (lf 1105999) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550856883) (lf 999917328870719638) (lf 1007699)) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 139103053717709) (lf 115457101795695841518534718))) (node (node (node (lf 9887797112474236461060) (lf 3244337) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 127005875298467) (lf 15435874383) (lf 127005875298467) (lf 127005875298467)) (lf 15637995717) (lf 131407277777063)) (node (node (lf 117108257235091) (lf 3424613) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 5704933395) (lf 132507057823917)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 93696104703966975552176150) (lf 15101272277) (lf 7986798679)) (node (node (lf 88521223381137) (lf 138550008840236) (lf 88521223381137) (lf 88521223381137)) (lf 138551150084252) (lf 140202699612319) (lf 8389402689)))) (node (node (node (node (lf 1597603) (lf 3326217) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 13893058618) (lf 15235080355) (lf 15235080355)) (lf 140200551866551) (lf 1013430876934635680)) (node (node (lf 1695903) (lf 3408193) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 139652339056726) (lf 128105521160357) (lf 128105521160357)) (lf 1925327) (lf 1908967)) (node (node (lf 47832446984211) (lf 3359091) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605737) (lf 12544200348022960848916) (lf 140203907735783)) (node (node (lf 121506840682637) (lf 94568469331996) (lf 121506840682637) (lf 121506840682637)) (lf 3825541145) (lf 9224371956933029675162) (lf 17114833147))) (node (node (node (lf 13221601413) (lf 3375385) (lf 13221601413) (lf 13221601413)) (node (lf 3020201989) (lf 15301640256) (lf 3020201989) (lf 3020201989)) (lf 811075) (lf 57731139264581)) (node (node (lf 14027071633) (lf 3260747) (lf 14027071633) (lf 14027071633)) (lf 837765199746654370) (lf 15906611405) (lf 8255266859)) (node (node (lf 84626873552489231146975240) (lf 10470088732) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1080961229026328744) (lf 103367511432038939215151126) (lf 132507192107217)) (node (node (lf 6375858207) (lf 100066832859176) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 123709890978005) (lf 139105067180253))) (node (node (node (lf 9739988966106397196292) (lf 3309863) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239321546787) (lf 16107724912) (lf 30239321546787) (lf 30239321546787)) (lf 15369543813) (lf 1062977070777794724)) (node (node (lf 5704425491) (lf 3342681) (lf 5704425491) (lf 5704425491)) (lf 103915728511141) (lf 14027432081) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 14362001415) (lf 32437673631771) (lf 32437673631771)) (lf 12550824083) (lf 53332287348761) (lf 679987)) (node (node (lf 35736342749209) (lf 102266124582956) (lf 35736342749209) (lf 35736342749209)) (lf 8389140541) (lf 9298167940976811344076) (lf 140204511707326))) (node (node (node (lf 95118293082253) (lf 3473717) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 16912449615) (lf 1384489) (lf 1384489)) (lf 14564335813) (lf 1071984270166999238)) (node (node (lf 117108257235077) (lf 3359079) (lf 117108257235077) (lf 117108257235077)) (lf 4228243499) (lf 14430150867) (lf 139104127590605)) (node (node (lf 981871590655615122) (lf 100065759117336) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 14564368537) (lf 15638143161)) (node (node (lf 725166411895472272) (lf 12214362166) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738356244511) (lf 1843297) (lf 3195139)))) (node (node (node (node (lf 1409359877) (lf 3326221) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 6778806307)) (node (node (lf 1140957193) (lf 3178821) (lf 1140957193) (lf 1140957193)) (node (lf 8560118009301034107016) (lf 138553498501216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1053962173398220994) (lf 132506789388457)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (lf 35737416572945) (lf 117112149942421) (lf 140203773452463)) (node (node (lf 8117288054694580748428) (lf 13087506460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12416524441) (lf 68725718605909) (lf 17114816747))) (node (node (node (lf 7231862348606289805445) (lf 3195163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130211) (lf 17046683712) (lf 125905424130211) (lf 125905424130211)) (lf 1859779) (lf 107598382910851810972958756)) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 663631) (lf 15906726059)) (node (node (lf 84628054252200188107194376) (lf 11543830572) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 450611) (lf 122610110881991) (lf 1085498367919587504)) (node (node (lf 12819112095) (lf 13087604776) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 121510733455517) (lf 139105000063196))) (node (node (node (lf 9731907717) (lf 3522857) (lf 9731907717) (lf 9731907717)) (node (lf 56628540153895) (lf 17047249022) (lf 56628540153895) (lf 56628540153895)) (lf 8412670172895966150788) (lf 56631493189671)) (node (node (lf 1677893637) (lf 3244383) (lf 1677893637) (lf 1677893637)) (lf 6936768500368374268044) (lf 16175079633) (lf 132507057873125)) (node (node (lf 50031738724379) (lf 15301927012) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674337452052) (lf 123709622509781) (lf 2056371)) (node (node (lf 53330676293661) (lf 11543371820) (lf 53330676293661) (lf 53330676293661)) (lf 8389107757) (lf 53332690034775) (lf 8523849841))) (node (node (node (lf 112711552966797) (lf 3408183) (lf 112711552966797) (lf 112711552966797)) (node (lf 57728185999399) (lf 117661971955796) (lf 57728185999399) (lf 57728185999399)) (lf 972891882010476680) (lf 1071983720075411622)) (node (node (lf 954846693886673028) (lf 3359083) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819243183) (lf 14430134419) (lf 9298240007368016167116)) (node (node (lf 18143888236557) (lf 13087473688) (lf 18143888236557) (lf 18143888236557)) (lf 828762948696850582) (lf 1777817) (lf 15571026104)) (node (node (lf 1008894837687255184) (lf 116560447045686) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 69823350956087) (lf 6510338081) (lf 3293443))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 131953610063926) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705591) (lf 123710025212113)) (node (node (lf 1187975) (lf 3391803) (lf 1187975) (lf 1187975)) (node (lf 89462576903014139050622984) (lf 138552693194836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 876635) (lf 62129454227497)) (node (node (lf 30238247673875) (lf 3162479) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 46734814781461) (lf 1957999)) (node (node (lf 85837127663781805736230924) (lf 123155503644696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3825655849) (lf 6107586587) (lf 8389615707))) (node (node (node (lf 2483200005) (lf 3293455) (lf 2483200005) (lf 2483200005)) (node (lf 6778298403) (lf 548928) (lf 6778298403) (lf 6778298403)) (lf 4362592317) (lf 15772459235)) (node (node (lf 5435957257) (lf 3162439) (lf 5435957257) (lf 5435957257)) (node (lf 58827831861283) (lf 139653278580836) (lf 58827831861283) (lf 58827831861283)) (lf 7315496973) (lf 16175145129)) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030849709) (lf 972894631594852500) (lf 1974385)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 2072701))) (node (node (node (lf 1122439) (lf 3522845) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 15033172035) (lf 125905692565637) (lf 125905692565637)) (lf 11953868503918561476612) (lf 130307766132933)) (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (lf 90673421238059478307651596) (lf 1695943) (lf 1941613)) (node (node (lf 119309428007061) (lf 524295) (lf 119309428007061) (lf 119309428007061)) (lf 3691405347) (lf 999917878962176150) (lf 974931)) (node (node (lf 12819095703) (lf 123156577386536) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 139103322218701) (lf 2089087))) (node (node (node (lf 42334217707533) (lf 3457325) (lf 42334217707533) (lf 42334217707533)) (node (lf 100616656707747) (lf 15033172047) (lf 100616656707747) (lf 100616656707747)) (lf 8486466157489704943750) (lf 108203214782563297027211302)) (node (node (lf 5704491029) (lf 3514795) (lf 5704491029) (lf 5704491029)) (lf 8707709976289488437388) (lf 1728595) (lf 139104127639725)) (node (node (lf 10404369013426501148690) (lf 16912449543) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307581975) (lf 1777879) (lf 8523800679)) (node (node (lf 88521357631641) (lf 125355869110316) (lf 88521357631641) (lf 88521357631641)) (lf 139100905906333) (lf 140202833862871) (lf 8523620417)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 12482797626) (lf 15235063971) (lf 15235063971)) (lf 96114251522628260181950494) (lf 1013431976714764448)) (node (node (lf 1302663) (lf 3309887) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 126458199326806) (lf 128104447402149) (lf 128104447402149)) (lf 1794253) (lf 16175145191)) (node (node (lf 47832447000599) (lf 3457393) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622125) (lf 12544200349672429731908) (lf 110621361578709332567638062)) (node (node (lf 103914386186389) (lf 138548666662936) (lf 103914386186389) (lf 103914386186389)) (lf 31339772715033) (lf 14967070931) (lf 8523833403))) (node (node (node (lf 10000343173) (lf 3211543) (lf 10000343173) (lf 10000343173)) (node (lf 2751766533) (lf 14227767360) (lf 2751766533) (lf 2751766533)) (lf 565315) (lf 15772442787)) (node (node (lf 11879456905) (lf 3162443) (lf 11879456905) (lf 11879456905)) (node (lf 129204361732267) (lf 138554572243056) (lf 129204361732267) (lf 129204361732267)) (lf 14832738501) (lf 7315742763)) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (lf 132503030833297) (lf 52232641470487) (lf 7584194609)) (node (node (lf 4228112411) (lf 138548935098396) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 68725718556701) (lf 8389501021))) (node (node (node (lf 1122313) (lf 3359011) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 15435874371) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13758931077) (lf 1062977070778040484)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 130303739125925) (lf 12396716465226540220432) (lf 68727060930661)) (node (node (lf 7969822190145161576584) (lf 1695879) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388643) (lf 1777753) (lf 1007667)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 121510330736797) (lf 140204578824415))) (node (node (node (lf 9887797121270329483268) (lf 3375413) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005875364007) (lf 15436734566) (lf 127005875364007) (lf 127005875364007)) (lf 14564335815) (lf 131407143526567)) (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 6107619411) (lf 139104396091597)) (node (node (lf 120409073885339) (lf 85772107743256) (lf 120409073885339) (lf 120409073885339)) (lf 93696104730989123407757334) (lf 123709622493337) (lf 7986798647)) (node (node (lf 123705863938201) (lf 139649520484396) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 140202699579551) (lf 7584096321)))) (node (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 1859683)) (node (node (lf 1695919) (lf 3440961) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1794243) (lf 15638257833)) (node (node (lf 47832447049751) (lf 3391859) (lf 47832447049751) (lf 47832447049751)) (lf 26941055115281) (lf 12544200349672429617172) (lf 140203907735727)) (node (node (lf 121508719763613) (lf 100066027552796) (lf 121508719763613) (lf 121508719763613)) (lf 35737953443865) (lf 1810525) (lf 16980599019))) (node (node (node (lf 11074183301) (lf 3408153) (lf 11074183301) (lf 11074183301)) (node (lf 6778363941) (lf 15435874368) (lf 6778363941) (lf 6778363941)) (lf 1614019) (lf 59930162520133)) (node (node (lf 14027202705) (lf 3293515) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 14832738445) (lf 109412288176133265261609002)) (node (node (lf 84628054252200188107210772) (lf 11274616839) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1080961229026295952) (lf 103367511405016791359471638) (lf 132507192107185)) (node (node (lf 86441664369572614550798358) (lf 102265856147496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7010609527555859234970) (lf 139103322218715) (lf 139105067180221))) (node (node (node (lf 9740061023700435124228) (lf 3375401) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 16912449603) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 1892455)) (node (node (lf 15944596496389) (lf 3277149) (lf 15944596496389) (lf 15944596496389)) (lf 130304007577765) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 50029859676187) (lf 14362402902) (lf 50029859676187) (lf 50029859676187)) (lf 837769598262853778) (lf 53332287332377) (lf 13651140118577370775602)) (node (node (lf 35736342732825) (lf 11543248940) (lf 35736342732825) (lf 35736342732825)) (lf 35738221912093) (lf 8265136760400524181660) (lf 140204511576254))) (node (node (node (lf 112711552868493) (lf 3506485) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 16913129596) (lf 22542605918217) (lf 22542605918217)) (lf 15638077637) (lf 1071984270166999206)) (node (node (lf 117108525670533) (lf 3408231) (lf 117108525670533) (lf 117108525670533)) (lf 4228243495) (lf 14698586323) (lf 139104127590573)) (node (node (lf 981886983952621714) (lf 102264782405656) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107859607) (lf 1843417) (lf 1900760)) (node (node (lf 1008894837821505688) (lf 13087719478) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823350956091) (lf 6510338141) (lf 3227907)))) (node (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391523) (lf 126456320278586) (lf 24741763391523) (lf 24741763391523)) (lf 860289795624386718) (lf 7181492323)) (node (node (lf 2214731789) (lf 3195205) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 1908965)) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (lf 62126769446953) (lf 121510599237829) (lf 8855513644349823500462)) (node (node (lf 8117414157133615939732) (lf 10469629980) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717040758936) (lf 51133398294557) (lf 17114816731))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 14227767363) (lf 125905692565667) (lf 125905692565667)) (lf 1613893) (lf 13134550210374361710628)) (node (node (lf 10134659219) (lf 3260753) (lf 10134659219) (lf 10134659219)) (lf 26941055131685) (lf 647239) (lf 16040943843)) (node (node (lf 119307280507029) (lf 12214255623) (lf 119307280507029) (lf 119307280507029)) (lf 483379) (lf 122610110881943) (lf 1085498367650955440)) (node (node (lf 14966595743) (lf 11274936360) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 139103053766813) (lf 139105000063164))) (node (node (node (lf 10268844169) (lf 3195179) (lf 10268844169) (lf 10268844169)) (node (lf 56628540137507) (lf 14227767375) (lf 56628540137507) (lf 56628540137507)) (lf 1630279) (lf 108203214782563847118798918)) (node (node (lf 46730922074117) (lf 3318163) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486564) (lf 15101206673) (lf 139104396091627)) (node (node (lf 32437673615379) (lf 15435874311) (lf 32437673615379) (lf 32437673615379)) (lf 1387139474911428628) (lf 14564384981) (lf 1859795)) (node (node (lf 35736342700049) (lf 13892943916) (lf 35736342700049) (lf 35736342700049)) (lf 8389107741) (lf 69825498701911) (lf 8523849825))) (node (node (node (lf 253969) (lf 3473719) (lf 253969) (lf 253969)) (node (lf 57727112241161) (lf 123159530176596) (lf 57727112241161) (lf 57727112241161)) (lf 1044949476048404616) (lf 1908841)) (node (node (lf 954848892909928580) (lf 3178861) (lf 954848892909928580) (lf 954848892909928580)) (lf 16040468655) (lf 14698569875) (lf 9298240007368016167084)) (node (node (lf 18143888187405) (lf 10201194520) (lf 18143888187405) (lf 18143888187405)) (lf 855785096552431766) (lf 1794139) (lf 15571026104)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (lf 69823350956079) (lf 6510321697) (lf 3326211))))) (node (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 138550679928886) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 123709890961617)) (node (node (lf 1302673) (lf 3211583) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582308) (lf 139652204838996) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12175328519692063703106) (lf 132506789404901)) (node (node (lf 47830433718291) (lf 3244399) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 51133264076869) (lf 62129856929895)) (node (node (lf 88521223397525) (lf 125354526933016) (lf 88521223397525) (lf 88521223397525)) (lf 3825655833) (lf 14967087323) (lf 8389615675))) (node (node (node (lf 4630683653) (lf 3326223) (lf 4630683653) (lf 4630683653)) (node (lf 3020234789) (lf 1597504) (lf 3020234789) (lf 3020234789)) (lf 4362592305) (lf 15369789603)) (node (node (lf 10805715085) (lf 3211591) (lf 10805715085) (lf 10805715085)) (node (lf 10994736874783114616866) (lf 131956831289446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027432133) (lf 1908905)) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030849705) (lf 990909030104334484) (lf 7584211053)) (node (node (lf 2214846487) (lf 125354795368476) (lf 2214846487) (lf 2214846487)) (lf 105016045559987) (lf 68725987057693) (lf 8389615725))) (node (node (node (lf 1237127) (lf 3408159) (lf 1237127) (lf 1237127)) (node (lf 774711505958748292) (lf 15033983072) (lf 774711505958748292) (lf 774711505958748292)) (lf 11953940561512599404548) (lf 130307766132901)) (node (node (lf 12013756563) (lf 3359063) (lf 12013756563) (lf 12013756563)) (lf 90673421238059478307602444) (lf 1827023) (lf 62129722712165)) (node (node (lf 101715631349897) (lf 1105984) (lf 101715631349897) (lf 101715631349897)) (lf 3691405331) (lf 972895731106496662) (lf 974899)) (node (node (lf 14966579351) (lf 125355600674856) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 123709890863261) (lf 8523833407))) (node (node (node (lf 24740957888517) (lf 3522861) (lf 24740957888517) (lf 24740957888517)) (node (lf 127004935774371) (lf 15301640271) (lf 127004935774371) (lf 127004935774371)) (lf 14027382981) (lf 128108608643239)) (node (node (lf 5704425477) (lf 3375461) (lf 5704425477) (lf 5704425477)) (lf 1433647) (lf 5839167571) (lf 139104396091621)) (node (node (lf 102815008792731) (lf 16912539772) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730989123407855654) (lf 14564384921) (lf 8523800663)) (node (node (lf 123705863954589) (lf 126455380754476) (lf 123705863954589) (lf 123705863954589)) (lf 103916332482716) (lf 140202833862815) (lf 8389533793)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 13087752250) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 1013431976714698912)) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 101716705222823) (lf 131955757547606) (lf 101716705222823) (lf 101716705222823)) (lf 1925325) (lf 16175145191)) (node (node (lf 30238650327059) (lf 3482023) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622121) (lf 12544200349672429731860) (lf 132507192090855)) (node (node (lf 121506572230805) (lf 139648178307096) (lf 121506572230805) (lf 121506572230805)) (lf 4362543145) (lf 14967070875) (lf 8255266875))) (node (node (node (lf 11074084997) (lf 3227927) (lf 11074084997) (lf 11074084997)) (node (lf 6778331173) (lf 14362001472) (lf 6778331173) (lf 6778331173)) (lf 581699) (lf 8634112179769926238370)) (node (node (lf 14026940553) (lf 3195211) (lf 14026940553) (lf 14026940553)) (node (lf 102815948431523) (lf 139654083887216) (lf 102815948431523) (lf 102815948431523)) (lf 15906480325) (lf 7449960491)) (node (node (lf 48930482233365) (lf 10200743943) (lf 48930482233365) (lf 48930482233365)) (lf 132503030800529) (lf 103367511432038939215151174) (lf 111225344864161882050265136)) (node (node (lf 4228112407) (lf 139648446742556) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 68725718491165) (lf 8389369917))) (node (node (node (lf 22541666164741) (lf 3457315) (lf 22541666164741) (lf 22541666164741)) (node (lf 1026915284316102788) (lf 15436636262) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15369674949) (lf 1044961022799544484)) (node (node (lf 1677893651) (lf 3539287) (lf 1677893651) (lf 1677893651)) (lf 130304812884139) (lf 15101206733) (lf 62129722662989)) (node (node (lf 7969822190145161560200) (lf 14227767303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12282388627) (lf 53332287348821) (lf 811091)) (node (node (lf 18144022470681) (lf 139649252048936) (lf 18144022470681) (lf 18144022470681)) (lf 4362575917) (lf 139103053717661) (lf 140203773386943))) (node (node (node (lf 86321394720901) (lf 3391797) (lf 86321394720901) (lf 86321394720901)) (node (lf 6715398561535624495238) (lf 16107044943) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15638077639) (lf 127008828350631)) (node (node (lf 86321931657349) (lf 3506533) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 5839151123) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091763) (lf 1777877) (lf 7986667575)) (node (node (lf 123705863938193) (lf 102266795671606) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244535) (lf 8265145767599913156766) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 117660227125306) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 6913040483)) (node (node (lf 927837191354318982) (lf 3522881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 126458870415456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1925315) (lf 16175145189)) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695672361) (lf 121510330785989) (lf 140203773485287)) (node (node (lf 121508719730837) (lf 102265050841116) (lf 121508719730837) (lf 121508719730837)) (lf 12416639145) (lf 53332555817045) (lf 16980599003))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 6778298373) (lf 16107044928) (lf 6778298373) (lf 6778298373)) (lf 1630403) (lf 13134568226422340206660)) (node (node (lf 7674638256168252833928) (lf 3342667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064430763) (lf 15906480269) (lf 16040960235)) (node (node (lf 84628054252196339615170568) (lf 11275395112) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1080961228892078224) (lf 103367511432038939215052822) (lf 132507057856721)) (node (node (lf 10805829787) (lf 11274813480) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 123709890977949) (lf 139105067049149))) (node (node (node (lf 84122371432581) (lf 3408169) (lf 84122371432581) (lf 84122371432581)) (node (lf 30239724216359) (lf 16913031292) (lf 30239724216359) (lf 30239724216359)) (lf 117111747289221) (lf 61029942616103)) (node (node (lf 1946361877) (lf 3342685) (lf 1946361877) (lf 1946361877)) (lf 130304812884133) (lf 123709085556881) (lf 59930162339885)) (node (node (lf 32437539397651) (lf 15033171975) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172407341076) (lf 1549291054346977364) (lf 2056419)) (node (node (lf 53328528777241) (lf 11543273516) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 9298154428528259072156) (lf 140203706269886))) (node (node (node (lf 95118293049477) (lf 3522869) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241189) (lf 17046683727) (lf 57727112241189) (lf 57727112241189)) (lf 15637979273) (lf 1044962122311188646)) (node (node (lf 702645114753925252) (lf 3457383) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449600047) (lf 14295916691) (lf 130307497500845)) (node (node (lf 1286173) (lf 10201071640) (lf 1286173) (lf 1286173)) (lf 855785096552530086) (lf 15101272217) (lf 1900728)) (node (node (lf 1008894837821505680) (lf 12214460470) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738356211759) (lf 53332690051105) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 3211535) (lf 4630585349) (lf 4630585349)) (node (lf 2751766563) (lf 131953878499386) (lf 2751766563) (lf 2751766563)) (lf 1144019321196232862) (lf 6913024035)) (node (node (lf 5435957261) (lf 3227973) (lf 5435957261) (lf 5435957261)) (node (lf 32438747504683) (lf 126459138850916) (lf 32438747504683) (lf 32438747504683)) (lf 6241755205) (lf 15638241449)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446929) (lf 121510599237781) (lf 9372026984762365821102)) (node (node (lf 8117414157133615939724) (lf 13892812828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 68725718605853) (lf 17114816699))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 95119098552453) (lf 14228676692) (lf 95119098552453) (lf 95119098552453)) (lf 55531042086981) (lf 13134568224772871192612)) (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (lf 59926403964941) (lf 778319) (lf 16040943787)) (node (node (lf 88520954912905) (lf 12214919222) (lf 88520954912905) (lf 88520954912905)) (lf 417827) (lf 122609976631495) (lf 1085497268139327664)) (node (node (lf 10671579287) (lf 13892911144) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 123709890928845) (lf 139104999932092))) (node (node (node (lf 11342585993) (lf 3244331) (lf 11342585993) (lf 11342585993)) (node (lf 56628540203047) (lf 14228774996) (lf 56628540203047) (lf 56628540203047)) (lf 12027664488512300269574) (lf 108203214782563847118798886)) (node (node (lf 5704458261) (lf 3342687) (lf 5704458261) (lf 5704458261)) (lf 8707655931444491223180) (lf 16174948497) (lf 132507057873069)) (node (node (lf 50029859659795) (lf 15436144742) (lf 50029859659795) (lf 50029859659795)) (lf 1387141673934684180) (lf 15101272279) (lf 1859763)) (node (node (lf 53328528744465) (lf 116559775957036) (lf 53328528744465) (lf 53328528744465)) (lf 103916399599773) (lf 52232909938719) (lf 8523849793))) (node (node (node (lf 385041) (lf 3506487) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (lf 1044953874094915720) (lf 62129454243941)) (node (node (lf 954848893111279748) (lf 3195245) (lf 954848893111279748) (lf 954848893111279748)) (lf 11745452199) (lf 8043744303020015894674) (lf 8855504637150434525356)) (node (node (lf 85835946946058649289785356) (lf 13892780056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 855784546461073558) (lf 6376104027) (lf 15571026104)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 6510288977) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2313457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf944f6823506b221bc40088570af62d6c3bc8775139e0e64349831314122f6455540758f2628ec3ca87991446296c53c8b8f17e23034552833d06b621cc40288ed00ea26bc55b87c307ca27b411a88070eea19f434986a115562abc30b86d10c71201e19e835b10ea201c461886f1002224c41a8575153a2f843bb854d14f225ac52d875b0af615944c78a9303c2139c09a813b0a220404086804d087a28241cb89cf062610ac1f687ed06fe2abc268873917a619c423e4be18aea304c54e4ac78c7a1d3c28840758f261e543cc8a2314b629e45c78bf1067a0d6c43a8807118628ec6068aa502ee302454e8ac717c20f9c51d833d06b621d440388c318122a742ba87750cfa05dc439880511da21bc40088931476133c34986a10d4e2ff45558aaf139e185c18e822f0c7a2d9421e8a090972300403a8b709813169460987750a9a1594604850e98271a846054c118af61de2606c793180e2a7452d8a79171e28ec3ab8c0d0896192a607c5670ef1303634b8c0b8fda2aba604c4e71525301e2ba8c058d3a1dd2601c69d0c9930061cc8bff8af21de25fec1cd03aa076c4c78a9d0af2184a5fcc7990f26288c19e8a5b14f22e3c3ca8bf897f70f943e14bf98de61be45f88aa515ea27b25fbc21b06b92fd606f851097e71a9439f4bf194f2296c1e083cb079226bc4f68ab711671be43e1426584ca0dda114c22905151fe624387f911652fbe03d82e497db095c200836682eb06fc0ba483791ca20da5f5c7570c4a2b1c3dd4be990e221cc4018805124a23b43d887490c712f961e48be497cf0f8415882e297cb0cf457c4aff83d22bfa5f1c11d06f52f863e187bd0f2a2b1a345c62308c61a2c33b4bdf8eda096c1b34bdd8cfa18dc3208617046a08bc4f3869513612f6e01f804106d52f66340825b050d2f5e3b183bf09ea06fc0b941fb83f61ef42568b8e97ab1a5c3bb4bd3890611f42b28464979716e45e54bd18b8215ac29448c781be0d82127c92d118d09261248007049d2f3e2c58172979b020c206888b904624244454bcb89ea149a5e4c7110dba1ce25e3c4f50a410c9e1938096978b1b6c5e1c6250c952f060798524977f1d5c3e94b698f262da25dec4df012d22b605882fd012d1fc63f888ad090d2eee19e83c306b12ee630b8638971b1adc38f830906060eda0fdc7c30f7e1b743768b8c83eb07d404381fa976f139c2994bb58f1a0e8a5d9c63d17432b4c1ac45778aee2e825d8c40f012e2ebe0b384110771103e155840e975b113c3254bab8d8a0b1a457c8af090d103e20783b69087201c4214b6587862d925d4c415082e025a5d3ca330dce28da5d2c5e50fa92e8e15783bc974307b40a44b9f8f321e7c5584b7d87720ef40dd8b7c973b0c8c04b4b9b87c61efa5ccc41306f12e5e3508774972b1e4c3df4b938eba148a5c8c4cf0c252e3e3ca8b8d8f2e126a5c5c3cf0786274a5c4c381170f1a9c3bb4b85960614425c1c54d0aca14445c0c4e713052dfe1e783d313d52df6180809696f7188c3254b798af61dd25bbc6e70c992dd636285950f752dce19586ef0e7d2dc63048613037a07ca14dc32b05352dbe25784ad0f752db62b7877496d715d43ba4b698e261f4a5b3c7930f752d961f7842a96c71e7c1df4b6188c6151a5afc39b16991dfe2b7877e96bb15d43bf4927921e249a5adc39b0af62d66353877e96af10d421b847e96ab0d745a9cad30c792d4617d81bb012d2d3e4028872969b15ec3bf484590122112432c90f10c923a649188e896971bbc3de4b49912610aa5a3c48108fe129c22d4b4589ce14425a1c4db0e7d2d061ee85ad0f6120b6416883b924220ea48ec871123a218a59fc9d5065628da59dc6f50f792ce61e88b3916752cf655f889296770f44215485d9242217259cc893100221bc1ab4a3f947e005259bc4db09012cd634f877e9667254452f80968c77185c368867f058e18ec43188eb923a23aa507ca0f12860052598c7930fa12cbe3448774965b2b6c42a4b2b838605ca594c55d0ef12c9e09a887990f224b44194b258106121c40f8921115d2c8e1bb837b038a049a590c5c30a452c7e34b8774963b15ac58c4b1b8b9e1efa58cc5c10a452c5e344877691c723944714b158ae61dea440c809110124ae496892a9627173c3e04b1189ea1d8a587c3c10d8a1ef243bc80910ed2c36279854296171ccc3074b09826e2c1e4378b05924620d2581caed10e92c0607584f70a452bfe0f880969227244c3aa4afd8106015440e891f10192bee03982e4904f22ac3ffc0830ffe209a57cc22706b12bde1ed8af5846a0d62579c6970dd61932578c22f06b12bbe560892495db201c4614aeb867a0d6a574c04d016d2b9e1cc8ae58ae61de2571c4e10c1d2b863b686170456096c31c865f15bf239c479c92d11e52b763b683890626096c21583671123224456dc92d10f12b66351877695af000404187f31242207a40cc185030201b40ab88190fef00043fac7f70fe92b5631c8ad390e62b4648788ec959f0cec1ad48979012225a566c5b90b96126a565c41307cd2b2649188c0958f16d42e2849a958b000424387f5123622c2561c5c10f75175e24c85d69583200c4384abf924621ba55ec3df075e0b8255dc1ef03ce025a24bc49700292ae63b7810d0aa614d255bc5bd0ba2126a55ac25f0e16197a559c44f0a41) (ReplayFast.packedGroup 6 0x2372466c96b119922f649b88bc911f24ec44749158f2e306224dc94d093510de025843688cb13142324461897a118222fc4bd08bd1186217846088bf10bc22f449b9292126a009c01309350026004849a8023004424d401594a60052487ca470029243652b8014921325ec00a490593ea005247fca27002923ee521801491ef293c00a48e59336005246eca4b0029233652d8014917b26ec00a488f93b2005224ac495002910de21b8014887310e400a448b8916005221ac435002910ee21d80148ffb223c3fe4841911e210240dc88f1035204e4478812890f2374243408391ba020a000c8dd0001228646e88a0916b242445e485192362142417c91b105d22a648d88a8915f248445747f392421fca452c92111fd2276490889c902f248440b4771923e1dc240ec91f1039226648f8904910b247c452485b9132216a433c89910cd20ae491882a909f248c442482191ca2082426c8e5119920a648788289093243c4864847921e23da35ac92d0d6908164968204817724b405d477192321dc23aac9170ea920ae48a87548d6b23ec35a4487916a121a102c84d040920a64278204836b21240da4825908e06d205dc8290175208641580ba81072094041481d903a020a3fdc821010500063fd80008ffb1ff40004c1798aa316a606c03f18192ec61a58bb0970715ec5c14b8d8866305a0fdc43503f52d5e2648b8c968f2d5c5a34ae18d022b8257ec03d15f932762a88c9c90df16fc4374beb88762faa5b2c38316c92ad63b68ab4983313d460c4be78dca2f9a207c34b081d098e020826284c30104130470d89821c32266c4bb0999111e21684468bc312fc2f04445885a111202ac03d00a9014e01e805288c3010c230445f8086117a08cc03f0231045e01f81168e47132439148ad899222b2030c04500c1138e26184e2824f011c0934129808e04a2092c047024909c602482708e3b132438e426f809209ba27fc43909fd1c7e264871e8e431324390462f887618ba2f8c4c70be117be26385ee88cb10dc2324c4986063122651c4dd012d328630b865e993f17943064c9d89ce043429948239046020a3f9c7f30001326e5688640910724b44414b5181622d4264cc9250f61325e3a886388abf179426d855f0c11244e4968912864b0cb41928096992b0abc1db483d8f420eda3fac16300021fd441e45898b12161c3ea4b4f969e0d6a25ac4b3096a0b82649c04700920dfa648c11d0a91323e1a58c8d87be3222645c34b19131e8415883b6990f1c443e94c8592de08bc4c34c83845e2a82640c0ad007531fe3d08c7d8d6e1f4a425c083103a247c4254c7b8e2e1f4a63cc4c70986184263bc0fd02912efe231854891171fc444d440b8816222c04148239212208a1ddc713177e30fa1dac3bb0eb60ed263ac22f13c931ce19d8bde98e316242c583b898cb01cc0cc4c5b98b6319222dc43508b515de0238045126615dc4984c6f8d1e1c4c39e4c6d86ba21641434c6b97b221641ae45058e9e141431e4c6989ce143a633c4c9098a19e2632c73d0e7e12cc35b849a98c704042994c61846a089c4e34c5f8092012c33c4c5d86762be262dc435086e11e262cc4190836025a62bc235130d175e24785d698ab1324261873c8a6b139c29a4c538d32192a628c7470e8a30ca627c623187d313620987d4989710f424147238c4618943914c498d7e0ad2623c239055e0b6a622c2af0431310e19e83cd06bd230603981eb03451fbe48f87ef0001227e48d889e8a1b248c21e88c10a19310651887e7146d204648d8810987f1c4c3394c3d8c561d8a61dc75b06de1f4a61ccaab0eda282261bca930ede282261ac5610a8930ce1ad8b030a1d30c6351877c985f0f4c51d48b7916e121a616c55501be3082615c22f0d0a0a2a614c6eb0ca5309e128837e984b0e743be4c238c2e1a045ec817b0c71308609d8c1f960e0d6a60ec33d07860d6a60dc33b06d530662dc859291db1d343a887b111da18e260bc61d0c3e2b12448c5a30a1d0e2e1c583ef068610ac448892696bb1a845ae4c158e96143a606c109020a2b5a604c22f17fb0cec1ae4bf9879a2baa5f8c39106c12f861ae8b4f8ea6143a42ccb4f10b12e3e2b08778924f04343b7836891db249c4764b058ad61de241cc56b0a4120264048838959b1fb451d481f903e020a55bc79300ea2a1c52d8a79171e11243c98a5b14f201d45438795159a1d642b7852086af0cf4117839306ae22c6583813a90e30e6c572486f8eb2184c253852090171a4c3ba4805900a2162401c8b1090d200658288c082f723a442b407582f601d22fbc3810ef105ee3c983810ef21ddc2bd86a7131e0e4c4e740758f2601d451d41758bee04d203ac79300ea2fe4438880310c621bc400889310ae20d4436880b1106296c53c8b8f0de62a9437c89ed046a1bb455784af096e12ac3d987b50d8a1e543cc8a2317e20cf43cb878106320b1c0bd83ef156e2824080817517c21fb454e8c01131e037c09981350aea01342a8860908f615045494be1839a2ff45f0417b874a10ac0a8817b039a2f860cf89ae956f1d6c1f683ef156e28244e7837f0d0a2f4e1288286956f1d6c1f683ef14120e5c1bc48c3809a0a2a403c55503c204d20bac0c502e901d63c98a3b0f2a1e645118a5b14f22e3c5f88c0d154a0cf403a80e501be26bc4c78ab70f86)) (q (ReplayFast.packedGroup 6 0x36c6c8813b106a2afc564835d00522fd26cfc23706b9364600e801f1b2136766cd890d192b0d4464a4d9b86a605ac1dc4d93841e0ad2193c32f064d141e28386a71399141e6c985070d262aa268cc393045e34643a8874f1b232e141ae45078d422ab46c8867d0a0d36661178d95867631b2283c5750bee365421f84430c2e03645398965147208bc0ea831d07a2231c43a8873158220dc4218aed100a2b4444a8c2b050e349431c842b00a20964368806d0a0e167409a81af1abd01b60c08185035a01b440b881e9b2f15d43bc4d95872628e430b822f07a218f456988c69a3308bc68c48278cbe197412c882708bd364654d86a11b21364e34e8aa29b232ab43f68a389b1f136c2414d8d908e21f26c5c5bf09aa184a6c4c21104dd328e30686130bce328a6b7c5b30bc6183206ac04f01aa04ea277c6cb1add13b627684ef1589177e40185df0ff5361e085810715ad0d1e11583170da2308a1a2c345068e1fca6c2c5e51619360e3ae85249b031c643e945478c46151c6274d7f8daa33fa6bec5610ee935ee40081369af3136c6bbc5750c252d162a88b449aeb154463441cf82a6073c0c04d738aaa2242200c40308021fea6b1ca651ac535c62318a889adf186467f4bed86862fb26b6c7110f361f426b5c8030c361fda6b4c85d103d359e1a18bde9acb25845288b249ac7255c5228b249ac32f6c49e42218c3608826afcd0b1a722c92383c7070cb908a60278228843b087412982869abb189c21d4d5b8c4e19426acc04f04620a2a6abc74b0f1e1e4424f88b69a5b349469686cf115d297e53a801300120044486493394be24ca663c7970f2a25fc0048cc69aab08bc4634d538dce1eea6a8c7950f2e333266bcd4b19ad0c5618a828a9a9f33343768a369a9b1bbc37c8d489a971b9c3798d4994e2004c00480110029335e5508a690dda004c0048cd69a7b1bbc69e4d4793d21b9c4f2491f923e27526a2c33d19a9350e18b831d13a908861108638984f0fb46134d4180a2077409d4cc792fe1e543cb8cc69a7f127c3fc4d3d8dea2a824ecc43908761d8a1a4c8b70fe21ff444d834913b2111a69dc04f00520a2a24fc50f093e14423fcc7f911aa16c269cc431085a144269bc6f50f8134d60e981b1026915fe274857f0a1d34ce06f8c1c9a63207440f889b0fe613ac2878511093e111a697c4310866244a696cd250c8210fc4574d29937e34a2695c6cf100534a60048013002222f2693c2a51051349636386190c71348e08081349a4313a42cb850e98a7112c6294d1f820604d268ec639050e185412886749a3702440438334926700244994d198c7a23c4477887715da0d743a98bf49a27089c1c988c710e6219443a8cdb058e0b0c03480671a25345e16382c300d60a8c3f888149a2b1a4c30b8a1c9a27037c19e82a1053e0a8c40188b70fee1ffc275815702062082666ca2b199934463498a349a1f1a8450f4cbf801232fa63ac22718e934361f286ef1355342e01f803d026d34265fa8023094601aa683c8a9148e117c1ae8d058cba340e423887287ff0ff41ff87fa9a03185c340863899ff08ac31c4cfd8d6e1c7267dc37706f6071467cc0bd024d33de03a8ba499eb07840ea89a499e727e4009800900222412678c4e70aaa201c2998833849e20ca676c55501b216942874b618c461a24326454788d2192a1bac7570eb219dc1ba85468d171a243118ced0aca118c345867300920dd4136826b16c21c7c27d84970d6e114c3254cef8b2e168445b4ced8aca33ae349877c99d31fec454846099cf1db412d868119cd05d608684e70aaa21b443a824f106e2bb40ba4ce78c2e198a0bac91902ea143a672c565180933060048cc099c71a4c33a4ce18dde1f0a66fca5b06b9077e02881df0275337627880ba99b70c5403182c6993f158464f4cd993ba27a43768cc98012332266bc01111b933360098011001223fa48fc7bf0f2e1f0c37c86e514563334009891e9987284c6614cd581be0d6a669c69319a315943ba4ccf8eae1f42661ccc3199b1efc3e187950f2e1be40044ccb8d1a1dda664c0110026223a663c01300222422662c46308f5330e3df87c30f2a1e5c37c8cc1802600445074cbf802600444724cbd873a1de2499c013126532ee493891907da17643ea4cb984562ee265bc22b184532d63628638878f0f1c4c983c5132d0f1e1e383d513a532ce346877499631da41b34caf8e2e19ca656c1bf018a04a2655c3df00e60b6a654c7590a45329e5228a6512ae2b5a652c4e10e7d2bee1ef8afa91bf1ffc46f4c9d8e2e18a43614c8988b200e437d82e498b70abc41e801298330d4c64480109763137405b4b63867625441ad8a5b957e21ea52bc7a30b25294e3128762949f0d2c2098b6294970d4c1a8849485a30b44166803a948f0cfc1a087f69487059c20883b4947f0d2c209879f076d289e02c80b693eb186448949d98c36244a4ddc3510779266e3ac852492f7264411789a692a30cec1b4494d86760d9a4a4ca5f055e0ac400489338022245a496c4350a4d248e17082db0dbe1bac00980090495248651582b1001228ac15782b1123f004447f491b87be2ec248cc76f193900564b18014921f2564487490d92ce2432484c9311211241649f890491ff251c47f491792a228fa47dc95511f523de4af88f691cb24cc47248dd92b6) (ReplayFast.packedGroup 6 0x27ba61fc68d187d07162f285430a921d6427d8125038a1f5255cc4e7157101862ba8c24806315d426d8479090200c403080ab015a35e43088587182d30fe38983bb187e19e4315830504dd0d161a2836a9bdf301450d4ded92ea15ec6f0cde1172e287a6f5c39b1bb9343e50580ff14421fa46878a151bc6287a6f4c39101ae07544588bf09bcf0e5c56c4de597e20d6406d8a469bc715bc5cb4c97992e0d625dcc6cd045e2ee26f0ca0b01fe1fa45104ddf872e377634f87769bb71f9c50c4dd9872e326a687cd0f01fe28842ba8dd594321fac5054d0f8eea1de41cc897501fe288450583d3072e26d41c08693143a343c50d86971ba9343e33e80ff144208bc30b88c710e62b4431c86cd1a1d37563f48a1e9ba71a1411782869b9f1a9c3bf4dc789ce037c4484dbf8d2a19e25acc56516b132de1c68cb69b2f1a845b54d2b869a09ac1bf4cb98f821d5c3264b27964e254240ac56508c91e2e40e881500d51e263c4878a98a3139c2974bc18d8e34aa5bbc4f30a411e2e3c58b24928316e429142b988a22f0207fcd97143e03fc140c6a10eed03fe50582b9143203fc3f28ab681ff0a046cb8a1f0d4603fc6688a1681ff0a041cb89ef067603fc6cb8a1f0702282c15c8a191b8e25d40f08a130aa604346dd8dbf142a274c5bb83e70b9e354c3dd8a1b0dba1bb411a8cc106b213d443a8837026a03342b7852285030e0450582b91432371c4ba81e11b2e287c4a08a11136a373c1b180ff1ba62adc3508cd10eea285c2a6856f142a037c1408d530f76286c36286ef045e274c463831310ea21cc560883710ca22544038d41058610ac506c10b05e62f32140c0df14160ae450c81e11282283450885951aea314445f88c511e6225c43b88091baa0d6c403813b1a8208bc10f822d0ea209fc14082751b0e286c21582f71972197c50e4dd78d423342391c73f0e720bf43914dd586c2231c06b8a150b9e265a6e9ca0b05721f9450c4dd18d8a34061178d009b9f0e746e3cd97143e37063508b789b7f0cec07f8a0b057228640f0810d1b7628546df83e5132e035c6decc1f026936ee19d80df02ea335264dc6950eed03fe50583c107a22e2c4cb80ff0dca326a6ccc4470ffa228a6cbc2b914321fb45054d558af63012578c33b15e1330e2b7880a9937284c66186f91935345666189d296ef284c6dd86dd0dda2ddc6de8cc081ff284c3e187bd0b7a17446e040f981f2001407f4cf78a5e2b244644cb98436089c5b086f513a532de06f81751811326e2de8cc097a7213443a4b718aea202a58ec56b0ee9283e576887e857315d415c47b586121c7215cc2b90ee9129e06f8b62878f0c4c65b42b99b2e1a741c082b90d8a286c2538a15078e0f043da83e5132e039435389b5045e0d84569867d1a2a18e23dac3c70782129c50a8a1b05721b144e987b511e221dc1c0823506b2231c6aa47b593a619f43538693136a32e450e43c7878e129c50a82b91416284c3df879700ea1e5466086ed0fc6287a1e3c4a7142a286c15c86c51416284c2e285c90b6a265c66086dd0dca287c4e983c706321ed23dbc23506c11ed61c0867d0d4e1a4c4da8a1d0456185c6cc863912ea23c406c873790ee0d82253c6a70b820ae43b987370f7e0f0450d83810cfa1b1450989b5094e25d41cc89ef045e0cec1ac887315a2190421e8bd10a4203c427a83e70df21b9466044a78b820ae43b98737094e1efa39bca130eb21e5c3ca8521095e3302253c9b5143608bc2e08773070219f415c86c514260f0425387370df21b941f28cc1132e13d406b852106c210f464d88728e6f0f0450d822f0b821dcc1c0867d0572282c4e983e706261edc3da86130e6e1bfc35d86b908ea2f4429080cd01da03d43b08361141e21cc10c880517a51ed615c87b507821b145058a13039a064458e8bd109ea10f466086410dba1adc4788a1f112e10ac3f183ed0fa6288a3dbc5c1095e12ac5e881910c25129e16b82488573284c6038dc70f6e28542b585c10f761d643cb8795195214843ba87791982115c25884a710de05040c88b7101ee0f9c04480b1001e0ae416f829304951ede6038a1b14162dac6cb87b7142e371c5098cf7143a1a3450f87e3144601d42f287bb0fa217142da87171981346606f8d1899ef33dc35389b499ef19f467b8d0e9aab25d419d839913dd33de30b8381063a33dc4ba83991b3227bc4cb834707ca274a67bc31d045e0f0406f8bf110e62b0456888950c721b444e983e5132e075421587e307da33dc51147b78ee60e0433e8dc7078214ac35386a10d2626d450f8a1d063a1edc3dd85950b92265c6cc897501b235d446288771aa936661c0839913de039412d8d988f6f284c3cb87930f2a1edc6608b91099e18240de85f09b9b075428788010269372e489886c9b93144c3a7863c9b8f284c3de87c30f2e1e542e28cc09b8b2c0c4634dc38af21dd26e0c795198136fe6dd8cc30dca2dda6dec7970f7d36ee3de87c30f2a2dda6dcc533106604d26dbc68304b61c241b58d8d0cbd2dde50985b916ed36d63c987629b67075c09a41fb8dce1ef40fd87570c9536c625686529b5f22542154dad8b821efa6d5c7610a4536a655b8d5296ef172c660469b8d362dda6d3c5550676037c1c3889116060d6a616c1e1072230b26d2c3cd1415368e18283070fa5364e17f8d929b43))) (q (q (ReplayFast.packedGroup 6 0x39f64118831023139ee55283fb140139e65cb8a829bcb0f4c6f2422d845a087c3fb484b8bca158c30641e39096078a73bca391ceb382454d4e738fc62ac2622c3ed07de1f543cf80fe90f30d44315823918890db609c887906d9230e3408617045e20145688d010c7a1b1421e873f09060c2c4614e6f8d0239ba738c88111e139be30b876d04b6302468186629cc71bc436f8a5e9bef05b40d04dcd8b4a0394273854f186536ee3ba87790d460e7252bc16d14ad360e5d6844f0ae2360a6dbcab70b721eea017c089005d34ce06c8dcc941f0e1c5074c8988ae3222253c387094d33061c38dba95e30e145784b19872234ca381c4f316311bf63cf879b0f3a330219bc6fd091e1c0a199c33301120cda1a4c42d069134c669c8d309a270f646894275871a09d2507c553141d32260198c88964f0e1c5934ad780822b5a6c8c7691b6d361e01f8d869947039c6c845df897e177a63ccc791945337e1c38cde9bd30e0c7314bb98d062ee26e3c42d1bed36761e88de88d0f0f7c6ce44ed886213b22a3c6870a8d35965378d6498b70d4462d4b09870e2c226a0c5551b8d00c6350803098130e146044395872a35026d2c12b1c3535361e98da498a71ba46294cd99a9633625bdc6e716f5352e3728d4c9a8f1b846a54d3d9a7a351a64ec79b193932be3148cae999327746644cc194263302701c7a11c052056025881488cb012c23242c994f200241644bb180e62ec2383c4e909d61ff43834e6d841e09c2383c8ab116e117c3834e6b8d060c741434cdf8676037c66f836a9b9b16b46e64e6990b20d62211c85b050d102e340861704b60cec1c2822f0c7a239c4788adb11e621dc42d836b129a197c1ac82870512045417b8423079a028c2054e6785620ef2732ca5b124d398e1e183ef16c536ce08685531b65398642c8bd89cbf1b345f445d78b6616fc00942c994f2004c00888cc805f1c7426e86110c1207bc2eb400580e2001401c802f05960b2416683b9016e12e40c5817288e3152c23885449cbb1e5437087bc96470dec5914e5b8ba21f0a72cc2350da238a2713c3df02d6068270dce1b1c4d2b7e56f865c9caf1e7c20987d29cab1f9c729c7e9146139461e0899906be08d41f289d49c73123c71c4e4f808e01241be4e4d869e049a725c3db046a0d7a724cd6b1225391e29d87d09c8b01bc0cc4e438fd22632720c1c90bdd389e713897286f7011c024837a9c7f03145274e3d84d210641bb46b58d7a1d8a132c34d04c90a9635f83be837f0a9435a40c5818a06fa71dc4ab09c538e624c85d49c6f38a454a4e35895e116a719ca2f06322782718ca2d0632277a717c8e91c5138b638a87d298c717646314e2b8d9a38a630b867f0c71389e1c189769c4b0e4451d4e1b8722386a711c4c9098e1f4270dce1b13e1388630b867f0cbd387670e8e1f14fa154c53d4e1f8aaa15445444e1d930226142a789829c370e1c4bb4e19904620fc59281630f1e0e920dfc1bf024d2c662ad8b189c2f178c3ce87d49c2b38544db839112dd38561c7839312ed384e70889b7070626ca708c38f070a27c2707c5ad1ae931066208a389c1b3824705ca3b0fc228da704c7eb0fda2ab2703c005001e092a702c0e501ae260265fc3dd07a228e24cfc99f197d380e3cc87a314bd380618083050431049624d8011002610e421b88fb0bca152c2a18563024937f60098dfc89fb13f405f85929bff004400480f69bfb0044004849b06aa276213ac27506d537ee3a786369ad718646b54df98e12197a6fbc7ef113611126fac63d0c7212842224df38b8237c62918521019a10f45a9836090a321443fd417f82fe06142c081649bdb17942a142eb85de0bac32f40d181a20d6a6f0c2250fed375637783e696f71a1c5bd4d0f845e1902387c70f0c5219d25decc6f142e2ef2627c687189d285e38987d103921f4a50ac7490f6103fe68789ef1bda0e1c07f49438aba1dea07fc0ff1442250c1e98a0a9287250c50549b589e61574291494381fe28843f58a19142a37544a189b51bda343c4f78a111bde285c3b7810d0aa2139c19d80df094e33546c883f707f221d441b813503ba2bf26eac943136a37546f08a171bdf15846bc4de19baa03fc5108a0b07a637b468789ef161228526eac0ff1baa288250acde114292c262a8810d0676037c5848cd49bc315ac6f04d798d4e1dd24a1c943143a1a4c6bc48d991b2178256bc25704a62b5a6bcc943143a35e46618a149af3343c4f78ded1bde35e407f8a211be2286c6f98c07143137ce06f855109ce04343b7838d1122283c0ba88c506ba202413ac275026d37c66f78ded1a1e27bc65b8b6b143137be50b894319a628726edc43d0a41250e6f68d0f13de0e3407f8a210eda096c4a1854d0aea15bc2b28a19142a285c507c10d0676371c507836a9287250c3408dee928737b407f8a211286287c6f88df5142a13cc6f980cd01ae148c4cb85c31bb537ce6f88943143e343c4f78ded071a03fc6f98a209beb37c44a18a1f1a1e27bc6f6838d01fe288406f8df39be6339450d4df398122b4c5dc4df19286287c68789ef0676096c3b68ded071a03fc5108a17021a0dac43d88e9177237ba4a1cd0f13de0cec12d876d0caa37b41c68273025603fc51089430d42375c50b8465021a00c41b58a1910f6154c5648dc716da28526bccd0f0676) (ReplayFast.packedGroup 6 0x1bc45f182e285ab21e45ab89b705aa3aac3cf871f8fbe273a16ac8791a3509ae1ef82af1486003438f832506a218ac135821905aa001c5d182d91d2a28fc43c8b571a5631047178aa09aef1fa4541471f87be00340038ba3055e18ac135887905b23a8c1708a43147e1c7a695c9b71a371fa44e54147960e04d20a1c2d9015e2d5c106823907be00340038ba3055e3a5462082d51a3638d434986750cee1adc2318013096a12ac3bb839d0af63aec0a381430345346e15783df147e38ba38fc00f0d2619d433b86b708c61c7c18487771a560e640934c4187be0abc16c8b5705c22f8c6208a3f1c5e0abc51f8bb0988308e415782d907be0b840068be31a362d5c3d283511cee310451b8bb10f3e0edc5a88ba9016a382454c85c71aed39de15782d907be0b8400680071746004c62d8c9d1d41310615782d907be0b845f18b57188239ce3cf8e2e98830d441ef82af16ae086c00682d905c21a1411c87a5076e2d4417d87e9066a27c405a8e731d2e10f425c85c7188139ce4788877181203340d185c71ca938be3f487db147538363ef8aae97c70abc006823907be1a341928a430eee1dd42bd839c96af0b64157800d000e2e8c1ef8b571c1a0b841928eab02ce1e647018b9f076a28e45a8819f0b8e1f9454d4b57801a001c5d18e931d4a0abc1ef82d91c5e0b6c10d8c47139a2ab474a8aa306a228e418e838f1d723a9c74982af07be0b6471782db041a081c1a88be3147e2d5c6714be387be0d441578ea717c60edc006800717463a4c75282d91c5e0b6c10682070436311c4e68e95015e38d45518a850d8a281c76586b716ae1c6c0098ba9157612ac0f580ab1536263465b8cc515212f8e1ef82af001a001c5d18e931d4a0b647178c47139a0b6c51c838f041a081c10d86c51d2a2f8c25a80130d6e39cc51f8ec69ce728e47398aac97c70f7c1a882af1d4e0ef41db81c105b238bc16d820d040e086c623800d000e2e8c7498ea51d2a02bc362800f034603ec73b85791d922d5c7658be30be21832765c9cd14720e3c7634ec9882a31e2763cce31d6d3a9e006800717463a4c7528a391d4e2ab2717c00707be00345d182af05b23a547498ea50d8a0d4416a8e2f139a2e740b383b5077a2d447018ec38966067a717ca3906162a8c55683df1c5d3ace3a8874306cd38be34282af06a208bc1c78e2f1d660a1c12882190c563ae2759c22f10aa215c56d88e91a0218e455486150e860864128826b129a281a717c38f045e0abc1a883ed192a1d5c5cf821907f609445038dd304d6215c7178aa89d270f7c006800717460abc16c8e9506a20b8c170821b04720c2c7498aa3155a273451c838f1d663ae65548eb91ce53af63b28617071e0a2c6ac80511a0e0ffa75cc79f147e0edc50383ed1c753ace1ef82d9055e0b8c0068007174602bc170820d040e0d4400786930cea19dc17e846309fe1d8c3d0879f0e3d3a9e3f18b9e9d270f7c3cc87bc998b15946624be387322f8a71dcbd9165a31ca706cea51cc5320e1e989f085b300340038ba307be01ec16c8c5a90f3099c43c4b9d801a311c1948b9c8c170b8416d86c5043618e228dcc831395062e3cc8b1a830f3b044e640af86a20abc006800717460f7c7538eb30ade3a4c3ae8759076e0ef475582d903823ae4057818b030e14a43bc87750a3611d42f886091c19102e3b7840a8a372ea420981eb073902be28d82af06a20f7c2b78e930eb20edc16c800d0eba3ae40578ba90826017465e40af8ade00340038ba306a23a9c7598e930eb20abc1ef83b71d560ef40e082d91d7a0b8428d80af0be23b0c2e1860a815f02bc71d4ec59ce228d25d8caaf0fbe28da28dc3df0ade3a4c1a882af0eb20edc16c851b001a3acc1de81c11d7a0b840038ba31d563a9c75d8e3b17623b0e73b8e551532382451b4e71946627c47388bb89d6f28e4556831d1d6d38ee2b78ba91c7617c42e1860c9d83272c3ed89ce9d7f11bc33a84649d7b15bc5a882fb012e02b405a851b1d77120c23d869308c9146e28d851703453ae615783511b9e08e4623828f04313a5611e8e9505c53ade4e68a071546308c5544cad83822d4417d8097015a05240a7837319593aae1a882af07be0edc1de81c105b200340038ba3064a3aac7514eb5938a0c7454c4eb389e615747494e958dc63a52758c9f11d5f0cec4934ead8fda272a16cc2af001a001c5d183df06a201ec0398013175218b44dd87a10382246c2108e0106120b643614eab855e00340038ba307be0d4411c8c47195601ec009862d137638040e080969c17382c5184ea98fc228ea753c00d000e2e8c1ef87990b9e1f04752c6f90dca004a751c2e10de2248a74ac6f700253a4e006800717460d4474980130c5a1e843b14e0d9c1a3a52750c2fb08413a7674e8e9f153e1a0c5504e9f8d021a145534e9d938e272c33f89c89ce30cec7388bde9d372b4c1b04e998fd2262a74bc6cd0c813a5654d8e539ca62a62749c4490b9a1482748c7931d1f1ef425987be996310146584e8d8b72172c67940e181c2291a5d1c3df02da1e8c5258ba29d17037c2874e898b9201d43df42338466291a485c5a31d11020e041890a990f1e6c6434e8987b61b5411a8aee93771e844dd4e878db61932577c78718862bbc3d84e8585560b6a741c7a31d0305b41dc483d8d7620f273fc5bd0f7d)) (q (ReplayFast.packedGroup 6 0x1a2c519822f0d0a0d7443a88730d2615942318b9d15da2b443be8375146235cc6768c410c72155451c899913aa1b1474583e50b2a1f0252bc4f914ad1a2e392868a98ab29a43b38765146a28bc2b28cb3146d31063a18c40988f1a1431c4c418da21a1467f482d8172058c416811898471a5c6be4b9d8d2635f2583ca89152a15945974a6d8fc62a9a534c7650ece29b43f28a97151a15845344a798fc62a8253ac7e3150529c63cc80fe94db1f9440585650ece15d4544417b82f618f2534c7e30eea1a4c531cd97154d28ae3a38e690515284e69e89eb0dd62ab24fcca0713f6173c4ca49dd87261d1c02780db02762c1c1ae49bf950a26b42e685bb14bd25fe2e785b90b96267a348c7431be919ce3518aa68caf0e6c58a454b872e1dea296cd230a91142e3fe88aa8993043425344c380ee0682070c0e106c1022e515808b098629e471187930fd229d2261c7e3011729c426484c301161a8439c44c78d2e1ce2262c22706c1124e02988110ff50a3e1898bd8812b291c3fd4093868632c2045c09304e629c404a8a690dd61a5c0454095812629c414786a101291246138837e812b09cc045c0950116130c26483310e7912261c28c22851f024c53884911a96398c362828e883f08bc1c28288851f0a3c3ef8a2a878b0e14639428f891229e471186fd078a29b41e6828e878b29e47118757098a13243468672851f0cf4521838f1455024e53889bf01260cac3518c54812726fc0498a710d46130c2648ad9051e1cf2049c9dd078a29d424984890e0228ac04a8093098e13245ce8ddf083a1f7c3eb8a78878b29c43488a6d0922124c66b897f083e27e45158a1307de0d0c1e286c5188229e43c6876d0c2e131426382350706067c436887315b624ac4898ad1129a0da427286390cae04043e5854b0a5a298a20fca1314561a4453686c5012a024c620841f072e0ddc3ad850a98831e4c711450b878a185c11a850b0c7223c443b8c4092ff1b145158617046a1e64285863911e221dc1e78c408a1708d433e8a2b0a16379c5ad8cd1079e27e45c4897f14c60cec0cf83fb1cc931066f3819f13f11a463488c6697c724741614bb18626089c1614ba3870a31725ceca2b0fbe29e43cf8e22973708bc6808b5795a62eea521c22f174234024ddc7e1146121e63cc8b9a8e4317243df471f8d4e33420c5c3e30315142e26484c70fa229e21d8c3cf06760e0c16cce59046a2e82157c7ed13fd067e19d838306b1050e3f68a9a80c301840a14187835e04d20a1cb5707be0abc0c38a3f001a0b640a18a43033e0b867178bb085ab29fc06f898684d71fac54c419f864a1bc4170418782862d5c1ef800d055e0b640cf818704d62d4416a8239173a0b8c0b38ec285ab00340c383df05b22d5c0a1819f04d626dc695832d17521c7a135c2af188e0b844db86f11a35061e0cf814316ae1e941ef800d055e0b6464a83b50f3e059c5ce826b05c21bc40c3426b864a3b020cfcb57055e0f7c006826b05aa067c64a83b50f3e059c1928bb085ab09ac139814316ae02bc1ef800d000e2e8c15782d91d2a0d4417082db0d8a1bc410d8e9d154228dc708850a833f09ac139814307be00340038ba3055e0b6474a830b033e0b8c36286f1154228dc5538a05071e146c611419f801a2d4418583ed04d6050c5ab83df000e2e8c15782d91d2a086c70888791d561e7c1d8819f0332171c06682d50fd628cc51a89f1067631aa16aca310fbe2a72135c3df001a001c5d182af05b23a545ab826b1ce63252135c3ed0fd23844762414396ae0f7c006800717460abc16c8e950026316c31689bb0f420fb40b3814305c60b84361821b06160c9417d82d504d61c8451f8e1110f21fa47624879954e281471d8aa08dbf2cb45ec426b82860abc1ef800d000e2e8c00989bb02ce09ac73b42d5855e0f7c00680071746004c4dd816705b2050c1708325173a34ac5ab414387be0b64157800d000e2e8c00989bb02ce2e740a189b705aa050c1ef800d000e2e8c62d83ed16ae0abc16c8e9500c228d47178a3f1c2239c216ac143001a001c5d180130dbe28da0a1c00d000e2e8c00986df02860f7c16c82af1376059c5ce89cb071e0b545ab8e9515421b14057835100c23a742858a3f1c190b5600680071746004c36f83df05b20abc4dd8167173a050c74a851a82871fa45ab406190f22d5c1ef800d000e2e8c15782d91d2a0b545f18061045e146c3f48a3280c32f8c1ef800d000e2e8c15782d91d2a2d5c0a1806105f31fa4550406186a20f7c157800d000e2e8c16c8e95015e2d5c13588791c260b545f1814305f21b1471a850b0cfa1a143d28e090fbe2a6455785750f3e01841db8ba919a6137402e8eba8a170f4c3d28e090fd21f7c54c8a6f12c229445418a05155e2bc43cf886d10e62fa41db8adb15a216542d4859b07da10545d486390c823acc55d80990e8618642858257193e2c945b18115151d0be616c82af07be3104171414397c60b541ef800d000e2e8c15782d91d2a28cc51b82f90616050c16d42f987be00340038ba3055e0b6474a8a3305aa2f8c51b868516ae09ac4f8833b015e21e4709862b0f4a0d440a182db05c6086471a825105f231b419a80cd016202b405a81a30966174c749c5750d26120a0a1c20702852f8e43c82d9055e00340038ba307be3aac75187a10026) (ReplayFast.packedGroup 6 0x2b0c3b5864516ee2a3a738cde315590eee1dd871306e219e2658ccb1152138ee71d8d789c8f1dac4fe4e3b8aba15ac6ffca890ede27fa658c76b1551145e10d851711ca294c4bd451796da1dcc28b4b3b8f762b0c2e78cf494a71e4c1f28b1a91cb318463a89b08a2f1e4c59d85cf12fe1b8428b862514a619441a6834f08b2239228bc75d0a2e194259dc5290c8a1eea4eec353121d022e1ba89dd153a2cec04589ce96770e5c504876d0ede2aac54986951af9022e1ba89dd153a022c4f6807107021d1c57c887315a22cec1ba8c411bfd2cee6038aa493bb0dd44ee8ab10fd628ea4eec37516760dd455b808b13da29dc52c807107021d143a389cf044e2be443a8873106e2bb44328cb1150e037c2aa8c33093e348467681df0b2a26bc3df87bb07c61b1451d80ff062607844ee8d1699630dd451d83750fda378c557408b86ea022c59dc3971961022e1ba8a3b16762adc5588e3b06ea2adc0458ab096770dd451d8b3b15621fac54e8d9705c138ee3f48dff9b2e2aba045c7eb1539018604580609bfb022c7524caf81163a8a656c08b1959175e04585d6815f022c0574c83811637fa092c08b024931660458dfc977b022c5de41fb811607ea193c08b064d002604580088023022c00849238116248a009c08b00252d460458b509833022c62c4ba981162ea2192c08b06492fae0458bea95ff022c57f4b7d81162df248dc08b1235025e04580969577022c55d4c13835e2f3259dc3751476273c53b8a5912d201c41c087430e8e3064555876b15262cec1f083e501fe26bc06b81d506b621d44398843100a2b44668867d18262a746038aa5045e290c31e86c509421eec56185950b8a16d454381810592110c0ab815b0d5222dc35087fd155e09547354c1386ea304a60cc07107020dd459d83e5135e202c3a380d706b621d457683750e8a330c2ba8a8719da2a7259dc7430e8e1ef459d86c50dde2a94557822f0d0a2b5656a835880e301c41cb8c191a9a320c1688e3b1a9a0f0474887bf1ce227c44ea876d07b228d44cc86950b7a1dd466687171c8e32ba738c3c10f7e3a441e783d113a2264c3b685bd13ce332434a8717195e391c3ba4e3b9c760f3c7114e3b93a21dbc4f04d4d8f261e7c0c74c8380e20e5c60c8d4d19061db4738869519a238ea738caa907a628d2641cc83140d38ee20883d31c45353604583c11d221efc3de86e51c7616f46a68dfc9c7738ec6698e6507a239a64f8876d146939964ca876d135138ee34583d11c4727c43b78a2e9a9b022c3de86e50f7e018439085bd199a00240088d4b19031fb44874c1987820dd451d8d2b079e0f441e189ed135e03fc3cc87bf1d1e1ef42de86e5059101c6095807107392d866698aa8947f01ec16d84b5006a068a345c9950ede268a208ca070ede2a42038c411031e01c4168cb7f14720f6c4ea418f81fe35341e18a3880e3022c2088cbf06ea34ac1e0834b0f3e104c51f806119260ee46cd891b02da059c4ec807118320b440c784ad096612a40028c8115f50b4604583c1082232fc0308375069634ac2098c930f3e0ee40b68c191b36276448d807102ce103c6478a3f07021d143a387d30faa388c16889b7147228b406f868b16c20d7443a8aed1ae639945184b618116086c1178afb14660c945b0871c8d171bdc3788a330d1628da168c08b00e20d2c64983c107a627341688e3b1ccb2aec26b81a3006e12e271dcc8f0bde15946698b970e39388e07a89b51bea15ac2f742d19cc62ab418e82d09c1b016c22684d3090537d607a84570a510b463a187470d8a1bdc2578aa3045e1a1431c88f110ee216c1ae8c2b019a01341684cbf997e26b41e989989a5730bc5584411825610441ce4cb194121db43b78aab19a62a4a5f3c08b18e20044004849b13b110463d283c106ea2f9c1e783d10786104407f8b9f17ef1efc74787bd0e4216d44cf86e513252f9e1e08a3b0f263a443df87bd17ce333437286bb13aa28fc1e480fe97cf16242de8413100f26641e580fe88231e941e08375079e0f0c07f8b9f082227b43df8e8f0f7a104c51f85890d763322208c08b06ea1e941e180ff173e0f441e08381081e34ac209841112d626bc54e809700e6201c54385550f7e037c1ba89af0e8a1d1c2ca8cb10b7a3a2c16488c517ce21dc5fb4807935e173c4034d2b878603fc1a587a5173e0f046498c950f4a0f041e783d1078603fc5cf83b7100e31c46588c1918921f4c4f64c198116322c60c800913b132c674885d1135d201e3d28b9f0f7d19ce06f8391100d152e29080370a450dd63b483750a961d9c4fe856113fe1f944f843758eca32c42a58767151a158454b8375139234ac3f086729a571d9465883751392348e1cb87769963152c1ba8767196215846ec89c2996337641ba89c50fca26da2a5c7690a961d9450183751961152e1ba87650a96272462ec3970ef1152e1ba854b0eca1da43b3837518ba2e74691454b8a9632cc4e54d238a960dd43f089c4996326cc635c6950ee9319e0608351120931764e18a8d13fa152e34a854a94d31d0c3a3852114d2148a5aac55d09e61d0c3a389b50a4229a6066843d16a90dd63b28a6906ea316e6618a3498ab0944439880505111a2e3a18747045e1a143668ad506b90dd662a8a6907261d9c3b487650f8a1d143a18747146a27c45178a2d01be)))) (q (q (q (ReplayFast.packedGroup 6 0x193c10d80df0e8e335443a88370a9a0e54362874515da127c5fa887310ca30cc32a863106ea15d44458a1306260b1c01184471136228c3b8881b0d2234242d28a6491171b14318831d0fda2994583869115361bd44f1469181be1d1c66a8875106e0e543a28aed093e2fd469c8d0b10e62194619837505860b1c01184471146206c68481d50b3a2ce409a8d131419151e0a182bf145a151c51686618aea1fac53e460b87761c4c185846d0e79151e15f8a85011615d453e87ed15061b9c2a341438256050c1ce460595521db4503419593f61db454041438eea19f415f808b00e20e043a287430e821d1c0a18a2d145228944a289b701be3354436887510e6220c479884315da2b446028a33045e18e431e86930d421b1421f88d1146a28dc4458c411a4a28e44ea879316ce1ef42ca83e507c23a2c4cc80ff0aaa073c51885e50a2e2e943e8845d00960fb460c8705074a0e8c04c866102b60bc459241438eea0afc045807107021d143a381431382037c66a886d10ea2b044418aed112a30144e386931d4e1a844e587ed138a179428b804b08de18243088595039a144c21f81950fd227320cacea70bca24d44dc89bd0e821d1c3c98ba50fa20fb42098419183203fc38e80990b920e8c1d286a9132210ac174815302b62c920c9c7ed1389050e3ba82bf011601c41c0812b0e8e1a4c0a18c050fd2181466a887315a21e9433e87430d422a8413587ef1afe17944f48517009611bc30486110d221d643cd8c3502460dcc3eb871d115a00bc18181f3032a064c3054691809617945d287d1005e3062302c6a11505145e2f285430a921d641b98ba482871dd4349867d011601c41c08c050286145c350852d8e8e33544398ad110ea2bb442180df0e8a1d0c3f78aa7155a2a8428d8a430f2618f4362843f16ce16547458555153217945d285c90fa20fb42098419135603fc38e81d5167206040e786a906360c3c0ad8d648a2f0afc73c41438eea1a4c602867d057e022c038838102561d1c18e8143145608bc28b8aa305aa29fc751879306b615545608a95112a17945d283ed06e610ac2a481cd097311bc30841438eea0c7433e82bf011601c41c0812b0e861d1c01e804d00a2013c34880df19aa21cc5608ad1112a050c2aa8551026210ac1f6852d15462aa45488507153608bc620863d148626b42f28ba51c2e27ac21e86c50eb21e6c2a18a5f08de01ec2e384b88a5b2b0444a831d08560fb44398ad1100a21d442187470f261f542968ba51be62a5c54a8a650b2a290c72c8dd30d8a1b3c4f182f50f7a0f9403689a48a5b1d0c7518dbb1c3a08bc31e8605087a3aea0a1c74700e20e0466a887315a221d441b80df0eea19f40458745186616546dd852d028637ce3a38b670d8a1fb454b8a43152914b62f28c9f0c120734237852c9b771d0c751822f0c721b145b38cb08d23013c028803d0e8e2a1452e8a7f15021e4c1178a4306b21b14368887510e61eec3de89df10862014568859507ca0f846e98691134203fc12c889f01ae073c3fd451782561d143a3822f11ca2a8c16a8a7f0f26308461981d50b2a269c1f287be857f0afc28b839713e21dbc517855d1af1145e2b782bf0a2e26da68fc76d1365145e28b82bf16ab378c51b4517857e202c0388381180a145c445c747146628d43668a428a2f04ac28b839c8d8f2a7c3b68a008a2f1dd44058c05057e2344279867d0a02022c03883810e861d1c51a8a29144a28cc51c8a43045e1e4c28b86c50d9e1b1c3688df316aa1ef443a887313aa28c42ca85cf07c2210c568899901fe18f406b81d7030a0604011815b11161a4259dc5cb199924067238ea091a328bc3b58a34857f15bc468812b057e0e5c6dd42bf980a1dd433e88d1057e022c095839d0fd6202c6f183811542146c3f78a9909e62d542f28eb30b7e16cc2a1879b002200242eb843691a31fa415fc12b057e0e5c71d87ed0ade36ea15fc56f057d20a628e86530c9608343af86250aaf004424d800913b10afe045812b073a155c73887930eea19f415f8e731bc6022c3c9851715a639da15fc12b073a155c0f08c051016234427987750cfa39c42808071070204ac3a187470d4229bc52889611396145c550851b154e21d44398b551486210c56885950b96173c2dc863d135610f425080d7030214940c28c8300461aa4348889b113e1fc448081590db2371c15f8255105123466f187ef954e1dac54745578ade1fb4280807107021d1c3ba867d1676259452a8a73139a0c746028aa3045e0d64515887510e601440278837100a2b4434882871986226c44e8aa911a21dac12a82590aae1fbc40e80cf03a6347a59dc7750cfa1c94095839d011601c41c087470f26145c43a88731582210c4028ad1112a301475584f319863acc4e28eb5152e2a5472c8a430d8a1b3c59d842b045e356453289570a021d0c515828704aa09645aa863d00a216542e78dc7134a033c0364eb38bca2e941b98c349d573014095839d0a2e21cc568808b0f261dd433e874319863a8c7528ac30d8a18e41178ea793921dac4e14ea5952e1dac5444ea395161dac54f4517811601c41c0874706b60d6406680d70a2d391e3b68e469d43280c3b78a8c9d2f28143b78a8e9b771dd46dd86951d2b28143b68aa69cef1d0c54c8aa10a3632d45614e738d2e2cbc54c8aa70b82) (ReplayFast.packedGroup 6 0x17a43ea45d78b66175a752c7170c5219ea403c80707a20f0c4cb4ea3945a0f4c5424ea18b7a17446794e97874a20b60d5882c8ca31b843284e798b96388a73bc41306960dfa134c269012d175e2df855b0bae00240088437161939ce00880149c8f16fc2b48b9094d31704279855b14d1353e2e28d4e9c770024008801311f5388e00880090026243a123c009048d115622c84551bff126c6fac011002610d26f9c0110026002447b4ded8012243a6ddc5cb1a9f1bcc5b34d398b9a37d25ccc34b173102f63c985e509e6156c2e087030a8a152c3df860d017a064407b468f8e261a3c39c4d378f3e0d2c3b14d2788a203d42944d1f87ca34da65aca370dba353a658c3d106b531e668f89c898831fa41354c31872e30c261dc5611bd92c1e60c87d50fa617b4506c715012d23463f48aae860b38241828a9a915b2aec63c488b8faa05b40b385ee8fdf29ec3b789fa86eb1adc2ea8b6684fb368c138407184fa0dd403887790aca2342387ca370e031f9c51c46918d4e273a345cab71635198653e85c913410dd603883750ef209f4348460b953a17244d7437586ea01c45c345478f7e1b942de89328a63165430544118e4a1ef43df87310dba33642c387d086eb09f42088375072201c43bc854d0eee19f43a287470aca15bc4568ea71d46037c3f5822f06ba21d44398aed15a2143c2ca8dba86eb01c43bc837515561dac2b28a92882301c4141c69d0eed09f603886930eed050e3728d2881172aac3b58a9280e31d143a3838100e2050c1cb827d01be335443a8aed011635cc14143058fd22a62045c143072e022c141c6a705061dd2045c74700e20e0413e8cd510ea2bb406f8143072e022c3a2855519da30cc2ca8304818f1e4c3798db50022031c2c943058d4e33443ba8e4708221a2c75087930f7e0f8c71187ed1d2e1c4c5b48a1718be0c9c20e8c6f060a11b46df42bf8fd62a1213ec2bf02860e5c0ca869504f9050e0958143073914b654b876d13fd0a0e2b285751bfd09f64fd876f19a229ea0a1c1430ee609f41418cd11d4d0a0e13e81430ee6222c13e814305061fac348428384fa151c0a1808b00e20e0450685310a5a1a443a28a0d0a9a1d1c038838119aa21d45768bf5087a2b0444a887315a2037c61985950ee6022c0f082831859182e3628b668507013440a856508fa3a8c6dd868105062aa4215879316ce0fb439987d28a5b3a7429645318e8e01c41c081430a8e09f45068cd510e62b443a280df0a9a30cc2ca877301161c9474e87ed1b7635f43f7427d82861dcc15f808b00e20e043a3827d136e270466a8ac1112a15d44e281e10fd61fb44e689cb07761c4c5b4846d07da1cf4185842a84fb151c0a187730a9a022c03883810e8a1d0c3a3866101be3354619887510e6165441b8aed10ca2b4469c8bf5093e09f45148a33045e110c2b28575145e28c46e688911a42077c4cc8a390f262d9c3df86c507ca0f8c31c89d501fe1a1468b860b146d09f633081430a9a1d1406f874700e20e0466a887515da127c5fa8d39158222544398ad1100a20dc436824f1866151c3b9808b0e862c1c3d285a30b361fa462083bb0e26117402585751ae230ec54a852b045e110c23687390e7a1b14185863904fa32c42ec8531020204b414282510e1e0dfc20d85ef064a12343804cb18fa21f5c3ab83710ce909f653283950e861d1c6108135085609f408583ed0fa61e7c07f83f11ac6349c6c34c418aea09aa583c1430aea1d143a3866101be0e0403881430a9a30cc2ca8cd510e62b445838875106e0e545768bf5093e34e443285470ee6022c6208a9515362a64532822f08861e4c5b387bf0aca2da43778713142e1f44362841313c62b2c2f780ff062605dc2be8d169883037c3a3838119aa21d441b854d072a1d14576849f1a722b0444a887315a22194619859503c230b46768d211b4231041dd846d0e261ce439e86c5061610ac1f68b690fa629cc551879f0f3a08bc07f8e631a2e27aa620c74315422ab4537851b13561e4c5b387bf0d8a0f941f1863913d203fc1418d16960f151c0a1808b0fda15d43f7c743152a2a6c1178685196a2d9a330c143057e28b4330807107021d1c2a382bf14fe08bc1ac8ac1112a28b40a1877301162a143c987ef15060eec5b4804b0aea0fb420c8a7d03c210ac1858bbc8fdf0afc51681430ee31fb42ba8a7c8a8f151c0a187710a9a01c41c087450e8e283406f8c330fde168c34847ef8e8e01c41c08a0d0e8a037c2a68c330b2a1dcc1ba8cd10fde36a46584a0d8ee60afc66888ac8ee3050c2a38770915b2a043b58a7a8ee31dcc3b8888b99a223423b8c7ed0d2315942ba8ea48a8f050c2a682bf00e20e043a287470a8e270406f8cd510ea2bb45fa843d0d22272c5bd8575139a22444e24691936e1fb42ba89c48a8f188c0a187730a9a01c41c087450e8e151c06f8cd510ea2bb45fa843d0c9e192c10d877111221a442ba8a308d231d1c1c08cd50a9a21d457680df0e8a22441b187e90d8a18c42a685751532299458386eb13c60c4c34847718c461dcc3a2854d0e8e01c41c08cd510ea2bb45fa843d0c961b14327821b01be127c4398865106e18c41b1877114721bd45d38d4313aa0b1c0118575088e28c44518ced03be206c03547718c461dcc3a2854d0e8e01c41c08cd510ea2bb45fa843d0c96)) (q (ReplayFast.packedGroup 6 0x96c7354e0b9c1614d236fc6df17bd382e45384608d33382c34c839b14621f8c56c8a989d970f8c76542018402244a328c6250ca1250627a89409dbb058c4208cee9c171f9434c839b15b2382a760c19f046a2a82261c16d0b7a130a75bc6250dc219325c2c0e708862e146cf4b0381ce110c6cf8b030a293a160698edc9b3f039c6cf4cb187c63b0259ac39b1669099e133867698e70c8c74246999dde28c463c8ceb1dde27fc6588a31138a0e241fd857b0fc62a646598a9718e621ec43e8abf100a1a644f18ecd134a0f445788cad15291a661c48313044e0f3c5ec8361152a0334373869899633bbc6588a9b0fbe28c2658ceef14fa28c44e28ceb13fe0fec2bd87e3153232cc54b8389067631cc43d8abf1a72278c76689a501ca32c269cc3cf15f132b658f8a98957b1a8451b40af815e0f7c3b0875909ea13dc21c83b71a720ac4004492392ce02bc1ef80f10ec21d6427a84f7087234e403b800905620edc1de8cad157a0b6c49186c50dc6086c6618eb683830edc0e083bc9de712bc37f4bad8d3a2eb2778c5bd07b22662777c7e50af61f845cb8a369ddb1ef42de8cb4822f139c275811699c30f9467041c1838205ca775c1650301046e08d85489dd30d4c0b58e6700213b762758c329943096c650423184623b72261c0ef098539e62dc8e789dcf2a640fdc69703f53b960728ace8a17142c2304ee383761082770cecd13c53b060b68ec09dbf1bd42ac4edd888618f276dc3fb07ea27ba76cc7871d9d0a6e351829a829701140a54ec78d4a3b1a767c33d1d9d2b563a6874915a93b1e26f8480967716e459d45918b2213fa070c1671d8d0346070834101a135fe30b86811afd360e1e784c495d7282c4038aea8d331a646c14ed792fe268274cc34b1d313b567018b7c9da71fb456c8aae9da32abc72c89ec9c9f1fb4547492d81de03a44874743887224b21bec1e50e8509a6727826906f93b3e6e58bba9d9b0f945a586ef0f2a1e5c3e185d11c453b2e3de87bf1d1e2a6436e85bd1c4515663cc8558969f2afc5648b4e9d930d2c1db83771cdb0bfc7364c5398a62a52763c1e50331234e2de88d283c702840f14e999d8e3a6229bc03f008614da5d8c3cf17610176022805c98cb002c0b58c65012d3b1e1bf820f076d3b161e889929d8316f40ce4e9986fe0edc17f82709d2b16940728c688d170f943454e6983a207643fd40e1845a03822eec5dd18a133a625e8ce89ccb00fc021853512a50386070835899370f4c4e64c7b8ba201e40d14c798fbe2a6a627c7dd14712ece07480ef12192e765818360970f0f441b04b7b838606f40cc4a698b961d1e00480130e8d28ae3cd879d0025234e2e88008902703bc02b81eb02911f6626f8c6e8d8f1e6c63d45418a821f62054c79d0bd21f42045c3ef01fd01c6054807101161b1c48088130736303a409c9730eda26223a3c01112111b1e054808b19a601c4363839b19351d0e0f580968d8f25cc3b789828c0b0024008801311b915661f087bc824b0024092452d8b7a352a0cac9e30dca388a045c0a916f62e1c2b38b9d1cd2022c30287e9172e3a52045c0a91c262e7463c808b170e2dec2b38e6919ca1b1c1178747189e0d64560889510e62b4443a8aed0a5601c43a287430f261dd433e86a1176618e474a86c5063a2d9c5158595003e1fb42968a69174a17240ca83ed1cca10ac07280a10a1e014c2ac881311a5313e0548b9d01162e1c5bd85671cd20f046a683d307a20f3c3028e650eea1c84208852d0fda3a525cec0a916f62e1c3498e98970f2dec2bd880b12012dee0388973073a1dbc4c185650ef11ce63c987d2816b1ce405a873a8aaf313c3738b7b08ce1a3a054c0a908d30e5c5c340a9811601c40548b9d0aae11a44bb455787322e3a234c55708d230e62b08b968aaf15842f280710e8e1e4c6be8c390ef22e944b789771c2a155c28b83ed172e11bc4c58c070c220c7464281cd06b23ace59e842a973b02a40388eb318022e72759cb7101512ef61dd8776815301c40548eb31d822ef2761c3990ef13b0675980711872261466887ed0d42262a759c071173a33ae1cc8c10973b260c3b58988815301c40548b9d177b30e44bb4b9d81522ef43468b9d18730e646074bbd99a202a634980a897671d0c3a38bb2973b01c44c287ed131502a6054807112ee0e643bb40a9811602a40388777073226145c1c7eb1319017602e809688d301c45ce40a980e21d143a387930eee1dd41c083990a9a25f44bc89851306155c61c898b0e262da41dd8a1718be1f44209841908da11a404b85ef01fe2ef42b7868f16f6026405880a90afa161c2c7830b065a26043628987190a1efc1f389711b9a0d640cd887510e6033457688651706127c2218d16987301c43bb83990fda26123b4c44708c2221444d408b81161da261bc7e914091da63b48693186d1da661c87650ed2280a61bc07119d630dc74cc5670ee930de61b87690ece27f2675c98f0ed225ca5cece991319022e0458071173a2e3c3bc8579131e1d9c4c14b9d811601c41cc898f1d661d9c5ce898281173b043bc8ec30ace33ac0454ec180e20e647604ec380e23b064c789771d731f944c2455787820f441e783c312da25c44ba80610f320d2c3df8e8f0f7a16f4372855699d715ec675408b81161d943b38a8c9d67263c3b289889d57) (ReplayFast.packedGroup 6 0xf7c2614d39871e34e2650c3891ddd1d9e3408ca08bbb1d9c2ee44c98ede1322244c22f091137a60388de899bf01c466f4aef879a2bba253c071094d33a61f28ef685bb0f8416e4baf808633a22b8c34b175d0ae62b882b89d8f017c7634e5b87be396a4a8c07112a12536038894c9cf3170473c4a138c62284a633c34b18cd398e3778e629ddb1d3c28942a582e60a92774c15107713b760ea80d9026934d669a857f1abd29263a58a4883c700f40f14ebd85221cfa68ac6ef0ab10fd668a83f50d4e2daa6fdc39b0ef134be77089a2989f1ae43174bb5872e2d72481c57518b922ce0e98c4e8ffb0cec66a43f587ea34543f18d9713951f265388b19118e03fc24388e48d5b1f8c4e544878f320f842ac88b30dca1efc2da8d2887eb34546038d151dba3ba46cb857510161e946fd8e9d14e21f2407f878d07ea0cf46a28a7910da21cc11788831a5e2b443f18bb512c229bc5538a430c2e1ab476782310c7a13a4275843f116e121c3fe890305421b623e4cd151dba29c477480df0aea202c6cb8e9d1bf61e6477087e312c229bc5288aa1154e146c4d588c703aa21d44398aed100a2b4468086c50f7615642ca89e91aea0c4c59e87c91d793ba668a8c071a2a365c76e8d150aea202c6fd8ee901fe0fd419e8a79045e1f8c5dd898b154e21b46008adb17be2812774cee114e229e47768ee9045e03941b0887315a21f8c4f48aa71ba21562776cee9044e29c4072836110e6201411383130fc6262c5538c0117b22812774c7e3135522ce2e288b297ef1ef43df8e8f0dba16d43024a71878629c41e083d1079e2fda773c7e313153b862e488789dbb3454724cd971c91370e3508dc29d9715e41cc877c982f16dc60b4e81875e066273ece031d02297a72dcee90f420042724c7df0fc62ab26fdcd1507022ffc3e54beb9bf6144a352c4650d492cde1c18a008d4b1a9459b469b8dce2fac34d4d3f8c2e1a0467f41658b0a13ac0b24d158f8a140406a4c4f83ba207a52bc5650d42120a27dc03f1cf9080e06e8202824313ec0908544949334fc60a436d807e00f4020836c8f1700643c548a38f7e1e6468a4723886610b431f8a48880f16f452b40d581aa28c4627869901aa28c451689770e46101a357c2f50cbd17f637c8ccc880f1a6406a8a3112ee28b476e8a37080e26dc63c8e5a881321e44cc440781aa3b7451b86af0d3228c43e58a2d12ee155406f8945144a28a477389991dc2282c3c6833d080e10241ae886d10ea20dc57681df1a421ffc4518ecb0b4217f409a813b009e375c51784e7168a041c7244ee7946e037c2d28c791bae231c517887515da35d2770c7991dba03541f18eed10f11abe34c80d514621f2c4bb8a2d0d5e1c8e76e8c79146e1c8c4db8e5b9bce27c46608e5a8e4728dc10d822f14662e9c34b86530c9a1dd423987229dbb03544dd4cb98dea32e275bc69f1d6d24ae2e885bd19991f2e5c48e148d5f0354516869912ee28c42aa80df144a28a43f08c79118e21b443a8883125620dc5768d211dc216542fe85a50bea04d44cc887914161e3419e8bb5074a1f2c35781ab01723b72770c69912ee31e4463887515da28dc765c0df1aea396e6eb8a2e98f30f0463c87990f2e1e544038cb51cb6333263cc3c1146e1efc5a587bd13aa3bc465a4c719076207a06ac0d511af1f9463c47c7952a12d634b86eb0c9a1d5c1fec91b065a2bea116c251009a0a52101c04f0275035606a87e514f9035634c87e5130a0e4425a83c10fc62a641fe8ecd07c2269467a8a1916321e341fa833d10da2b044418895176a0e94215815302ae3bfc1748985163221d441b80df0722255c5228a6506361fec11686a119a23874544813501aa139c6c382031d9d0ff64c287e315320f0406f839112ae291453289e311ae269467a8c7107f60ff44ff8de7138a089c5f887c710da21d43508cd1106e2bb470e8a8901aa04d41ca84e71aea2d146c3810707fe127c2ce833f113e3926724844698e3037c77f8b3d87220c4c113842b167a2fc246bca990782261406f839102ee0f8c7658a190d2e2c643c683f5067a21b443a8ac1110620dc5768895176a0e9414f8f010f4a2a644ab8a651bce32b44e2854d06260e5421581d30ffe208c46b883f02c616c4287416389d213ac0b144b58d321f944c283910fc62a647708c7113c63b345a586ef19ea1e643cb87950f8628647118b1907ea0cf44368ac1110622545da842b053a0c2c25a4c719dce2a644c28ecb19ea3c0c1f683fb07ea27fc07f834b0f321efc7478c709e073b8406f8a95046a2fc45608895072210ac1898eff9e062712765ca9902ee3b2c50c83f5067a1e344c28ee101be2a5411a8bf110da220c1d28bb5053e3c0c4e28eff1bae3872781c6a31bce3c064ff84c919a22a2277fcee101be08d45f88ac1112a21d457688370722255c53287a506260e5421581d30d421ffc66888d71512139c6ba85b1893e16042d84ecb8f323b2a770c3d1079e3b844d2423399aa08cc46342dd8dca0ac416e4c7198e2175277ec43f0a293bee2e885bd0e8d3bde2e88e858df21f0210fc01d01be08bc028821f1a6101563f9880f00a935761a08e84886310c42168a3d17ea25e2229c69d0ca619342298d5c8d331a642bd8ef69df32d4c0cf4ef794762a743f68b97155d3bd63f68a9c84cf1a5431582669ddf))) (q (q (ReplayFast.packedGroup 6 0x13543a7861f1b42329a26ac45f0cc911e63f48478896f06a40d78db888f303fc3cf83d3096e1d343a0874b0f061e14778812b1c360fb43ea87d31c2e17642f3871108f22ba424e81250852037c2a88e8688f32e943e9871308ca1c4470b8dff19e633542a884d510ea2bb45fa843d0aea1a8423c4ae987da1f542ec8ba50256386c1fb83f91dce39cc5e98a611ccd12de07f83d30f3e12dc778492981be1ff42a88147821a051a25bc3ed01fe1e7c5d283d30256386c3ea87d30bb21c4c2328929096e15342a88dff1dce3b1c018492987da2e943e9871308ca1c443ea85e71c2e109c0958e1b05e60fdc49f8cf309aa24a40188a0d864e2fca494c6c50de21ba44e88a0109c308d45f188c6896f0fb407f879f174a1f4c38989010faa176421483d30256386c06884b713ee24f449f8dff01be28342738db90132304a25bc3ed174a1f4c389890108ca1c443ea85e70bb2385c0958e1b1daa283401884e11252240476a83270d46329436287b10b5a3ae409289a301be0cec25b81ef15d23082763cec714193bc60958e1b07da28145d280df188a2a3c56785d910da093c48c4ee78016000c00688fb17a7037c48c8bd3159d3b560058003001a23ec75cc0df09ce3a1e0868db89ce702645064929925221dc3fe4a2b8f361e740048a2b1ce53a064008d74838b15840e244238d0235fc115842311e139ee25e8c5114c128363ea87d30bce2832595c58f1655399e5208953164939263cf8e831b361f4c1db84ff1892085c3b14e2798921f4a6c9c6bf1b2537fe5d289fc9bf7278c5d289e09bb725a44ab89530f3e2e9234dca1f132e376c46389d3043608d434d8a1a9bb717246704dcb89c2289a3d0c7a11ccd01ee0d0819d00f601cc76a4dc39c4e01ec72d4c0d867a372c5fc4b8781ca2e1a59bc00b0006242253ac36706d2097c12e8c0c851f08ac14748d781462cf41868afc82f315bc6bc40d181a205e46f18b3682f305e4068c8d701a2365c53a85750b8236b43ac87950f2e362e2a58521089237fa6b5c22f17e1235e72488d6998f15bc6024737873a2ca2068c7370ade1dd406886a1166d321618c89ca8e6f03440bcc7c514f1034660385751af21f8c2ba8e49101601c41fa80d107220f046cb8e9d0a36272c5418aa1154e170430b8df109ca1d640bc8ac301fe1b141f18d01135623c406b8736924f2a2454a89ff1d9a249c4f1887b046a2afc0cf4a7594ea01c41fa4bc38a3a2f0a61cc22f17752cde3f18b3697ef27ec6f38a82966f1f9454c48b191620d8259acb4b16431fb44d54add80e63a046554a7980e20352536c7eb13fd121e2438522924703d40d147df8ad60ffa356c6f10e7d121e290854b01da10d222cc0711ad6291c6e543fb8c4a3a1a0f1c45901e614a20d2c039086905e63c68de481a31f140688c8502f22cd40bc80d1034a1f146428b1f0f8a32145978a6c834b034466381790f8a1a6464281a514e22b9c7098b1f0d5a18c43f18a0507f60f1443d8abf17ed069606881790f8a32143ef87e3163e2ab20bcc7c501a2321424381791bf6271a0bcc48701a21f146428179153e32cc53c417981a2331c24387c50d321f7c5518ae714020cec59b8e7b0b8229c42f98c850fc60f1453c887b157e213c49180ff0f1a0e941d181790dde2b0c3ca879719522ffc590860482f30f1443e880510f62afc12d833b14ce279463a831315ba0a7c1b08285034a05e40f14bf78676170469c8acf1a7a033477849238f322fdc56183e10dba31d466b8361019a2502243c0d10f8a32146fd80d1198e121c49141438b8225045e88ca916de050c56149238fc61f1434c8d9719862a9a243c7df01a2331c3e28699190a185c57387e31246272c4e689b314e217042438c3915861efc37686ef0dba34a41f380f1128130e62e087950f2e32a45828d29164305046c544878b82121c3cc88e51586067c36286ed0dba21cc6948ad109ea376c31f49239c26185c3e28699190a08bc3408eb91dce370c1e88a71031e0b444d68c3901e2248c5904dc38d0208bc30b8edb140e370c2e080ff1be21e342728de49b87281c2e087991b853b9e5568a0514e23b6e5788a5b07893ae61fd8edb140a281c3cc8a710b82370e5618df10dda1b7427a8cf2998f1f1406880710d320fd46e18a74990b15e434c40d181a225bc77f87750d463b9a1ffc6a30ee9034677f87df131a3ae43ba867d01a22c7c77340d180e20fd44c085c114e203444c48cb31dcd03464c38273190a331c1c7897d12f224bc30b8df10eb21eec3628d01173623c44ba889710ee219c0c583e106c225b44b880d10626336c16383ff02fb05f42154eff80e20fd44c0856b1d713bde07680f512113bc66548ac2998f1efc3e18759198e12bc29046c18b9a16ec72d40438086010433141ab835602e427d462f8d82085c31745918b2a35d2064c0c90b213bbe004801313b13b6626e84809da703941e88ace97d710fc3678bea9d9f0f8c1f089928e0f139c3834005891a001274ac0711db110463c984108f1700f43c5476d8fca3b4a3b3c76d0ecd1d162a78e948bbb153c2ee47078e8a1c1a683c0711a0d087e01e821e800b021c00240c78dc2031a59ec3cf167937960388ece9ad70e446f2478b81361e2a219c4331ad531961ef8c6497370e3c5cd4b2780e22c9a507c76f141d2d8e0388b628987) (ReplayFast.packedGroup 6 0x7842aa834e8a232a6c6be88330a0e171c4d6434f80520e4406f801704ca2c6443a88371bae2ab43ac813502021fb454d82018bca30d200bc42508522fbc0148be3140e0d341a7890d002e0d2c51083f10722037c1f685110672335443a8837030e2bb44368a5514e62594038813517a6139c6098aad18620c741ca87ed0ffe361c54d8d570402308a618c029139a1fb44818a9a98272f4c273839117de0ce466a8875106e0fb4014851101be04d45f18a07069a0d3c4868017069628841f8818715da21b452a8a7312ca01c46f387d3139a1c4c1ca8aa90ffe361c6ab861f122515062b28cc508f61c742a08e9897df10941f680290a22037c1c880710a022f8c5038bd309ce10a421387d517de17645568e091b722a6c080890306fe27341288c231ad6304a611c873100a374c609cc0715452fbe295839100e21f543e985d90e2636e40808379072e298a5e9c02907da2f4a288c5550aa2144226cc3b902ce0edc15580971d06398c19284d9000a2fba5f1c39107da00a45da8bd38a222ede5488dd71c112ed63fe886d049e2b6c19d8cba971b28641f789fe96bb1bb42e88b6694c71f54531837e835337640d4871c960f1f4c3df858915d33a3c3de86b70ed10c0e35f83030e39237e502871111be33ca3b4c49b0ed119c6747867094c7368c1388213801e084c3b1858d09fd28ae70b8e3b11bf1bb42e28b66919f13a428748c38faa1f4c3de85e90d6e351c6a586fe8ed3004477746ad8d0a08ac14346718f7a1adc6794619935a171c54d451195222e9454d44078bd2101a23cc5a503010d261db87d50fa63a3c3df85e90d7e004c5f342658f261e7c51040298052099417080d100520d24504855109ce38943f58a9d01be1e946958bb5139e10a46038aa51ad608bc2ba84db0d4221d44588aed009a312c5fa434981a200a40388e2501be139c2a881b30fd61e946958a7712d20fdc19d87fd021a30cc43688750b36093c41b8919026a17840ee88de84cb00a40688a9301a200a43f58a9d1c4a1e94695826505c209b62b080df01a204ac6118aa51862273c6b584db00621a84231887311862aaa132c0d100521fac54e812b0fd22abc1328273073a2d72132c9cf0d4635f2014c501025611e401482650eae1e043cf879d0f3601c41c887eb01be299452289571432388c60e83f107e6127443a883715da1fa454c826b1bce387454489c509ce35d41ca8c0d0b362c9430c8c5284d7375c54c426580520fb413584e70aa201c41c887eb01be0f4c5328957036609943c383f116320cf4606886d10ea30cc1278aed0b3616a45a287e915321f543e985d90e262edc54b81070c3a0d246b181dd1b4109963f480290fd6286423c80df072201c4135855109ce14ac1f68a990faa1f4c2ec871304ca10a46dc81011cee39b452781c30b1e17ba132c34b02560e5c1328b99020203146998a4f077226941ef8c4884d700a423c83ed04da2c644398ad10fd21fac544895904d61f4c38987110faa2c1c6f38a970bd2271471186a105ce37ec6bf826884db1fa401484790fd62a244ac83d307220fb413587d30e261c443ea8b07152e17a47118de7138a1a841738dfb044e231c4398ad104da35fc2a68b1f152909b61e9839100521fac1f68479151209ac6f389c501a2256458387d30e221f542f48e230d420b9c6fd8227118e21d441b80990e262a5c4ab8a6501be0d8c213826d05ea108e0c38bcc85cf136419686ac84db108c134cce51529048e1c8822717622474463402988f20fb4038839101be1fa421480290eb61e043cf8c9301fe0fc41f98b19067a21b443a824f106e2bb4091852b09ce15446ba8c0d1b42127c09a859b02020dfc4468551026a041c3a68b8d0866298c13682690fae1c4c6038aa084d317642f38c51012e02645d7412380521fa423c87a507da1404095802f1b2e2a3a017c7590bca15846be8c3b10661f5c61a8d970cd200bc0918a2b08de171c0f98610805311e41f684290fd20f4c06f839100e214045d287d50fa617642f3866509ce15446dc810100520b9c1f880ff06962e6473b8c93072e025c2888e6d04e2293c10982688a231c4c33586710a2222c4603851a8a2301342ba8ed880530fb423c83d30fd219941c887d50bb201c406f84290aa2139c6dc81070256140421781b30e9a2e941b180d10ed239ec46788c910ee2b244638cd5163200a4288476987da11e41e987e90cca0e443ea85d900e2037c214855109ce36e4083810103661d342f380d114ae1e1c58c833d181a21b443a8c331b42093c576859b0b5210cc6288511171a1da252bc36307da03fc5e6834b1cee02646498da3012d19965d28a8f1bce1992446c4bf1cf520ce2f285611afa30ec2378608885f01c42178cf7086100a619f840d00520004446474d8aa214ac73288331a1506ce0d984b68d7b1afc35e8741949e09a60648d36835302241cb8e3d1c9a09a20c3c1a9030d19965d287d30e261194095803089ab3a0c004447988f20fbc53687e91b2e281223cc4250fd211e453683f907ee03fc3cf812b1c360fb4280826b0fd610a43ea87d312b21c1438887150e260cec3fe8a9710da2b6c1278cbb151217a42f68e23012e136404c84d50a9a2c7c3508e0d184a283402f8e3514ad13564ab8a650ffe22ac3fe8875106e21b4479833b01be01c409a8365020a)) (q (ReplayFast.packedGroup 6 0x27dc09585010aa20fb403a87d50bb2139c21780df00e212dc3a681a90d6e084c4ca8dcd02320ce44e883e1160d084e750887883530e7c4fb80750f7a15641f189d102322652092c429024905963ea87390696059458380c5038e0f845278127001e3122092c12b0a0202942a880d107da005c03a87d50bb2139c217839101be01c425b874d0a5636e40808107024a059407f83c307e22c6419e886d10ea21cc6198da11842093c41b8aed10ca2b442ca804d0a5e39ec5a2849f0f7e2d9c21e86c502fe06a423489c513c6087c1ca86ef0dea2ebc71b8a9883531ce435b86c50256385c2f38cd90e4a06a4109872b0dea34a4302839517362eba109ccc9095615d475d417f87860aec1f381770f1605fc16282c7054208d46cc417f81460c4c57e41658faa1ce41a58b991cee2c1c1cb821307c2298c624866d0e810496052839101be139c038855101a20fb400b80750faa17646dc810d096e1ce409589ff1c2e29c446f816519e617146a7872b16ce28044e886c5046a0c6446388b1024a21b443982f3049e2194568852f058e396404d8bae82cb1ce435b87bb0c06111a092c5c51a9e2d9c50086c509c1046606f840d179a22244438063046620ec43a884302fd0296214811901fe2c64439886510ea238c41b833d07e60fc41e1812506c603441f6801700ea1f542ec839102ca15546168673014a16542d285a10f7e2d9c36287ed1a1a09a454789e114c211a46d4878b1386318418982c684d30fb439c86b70d8a03fc19e83c30bd2335c6a382690012004400986ff16d2379c47b8a43117909a61348cd8814b357430084bb014a13ea134c3f307e20f0c15d83e716ba17445378b6719ae08d4213826882cb03fc58c887315a2201443a883710da23cc1e183630e721c1406880750faa0e44038816512a6298454486651c2e179c1ba854d0ef21dd41cb867d0d3a1a4c4e18a8b151a0c742f6437592aa298406f813502760dd40268e3b0d7a2784395c5c50df22d9a35ec2bb144238ec35b87bd0f7617241f3416581fe2c64439880510da23cc39c870501a201d41c88071174a255c53281650a9a1de43ba83970cfa1a746eb8cd3138a3ad454a8a99152e17b630b8c2b00a2209a0b2c0d100ea1ce45d287d50bd205944ac8a650bda03fc58c887310ca21d4421883707860d8c06f8391026a04ec6eb8a9906ea388c35e8dfb07ca1be44d287bb0b2a35740c2809b09f51af653280ff07860aec1a7831904d20f9a1bac6b70e321eec04b85950132357427d426982ee12742e8878b17562d9a0b2ce910f7a1adc7114119824a005c068807501be0e441f6850102560d2c0b28b0707820f8c13481191c3a2a244d184690b4a2d3c41a87ed0ce62a3c0808b6914c5046628080d107da0e4406f801700ea04940b2826906962c1c1f187d50e7217a408c849d06ea1da2203c7ed13d1046620387ed07da005c09284070d7a1554068807506962c1c1f183c102ca0d8c3ea85d901be0e444d585a51aba2d3c41a88e1030e19cc09d86010232029441888b509991af62aa80d100ea1f542f685e906962c1c1f083e307821ce406f839116d2379c38a87110ed21bb43dd8595169e20d433981011cee364c1388a4f001e2f3a203c0d107da005c03a87d50bda14041c880df024a0594134834b160e0f841e08ddb1bf6375c54c834f118e21cc56884070a9a1dd434e8cd3152a396454b440787da005c068807506962c1c1e08391069e231c439880510ea20dc18c83e3134a29941cf80df030e3b740808b991cee295c1cb825105e62714143872b02450d3e11a8227152a377c4e2426986962c1c1f083e30faa1ce409585f3174a385c2f38dfb0d7a1da413485c516de15345b38b91095607cc0558eba84d31ce45d2834f0faa179c70b8b07078204ac0d48769138617145b7822716ce22c42558575009a3aea092c425002e03441f68075024a03fc1f789fd174a09a45c643498fda2812092c01701a20fb403a8165024a27f45d289ff04d31fb46eb8a0482cb07540f0816519ea2a2420383e31d221ef463f8e2282cb2e94697412587221ff443a883706760fe41fb80170a22034403a80df07da04ac6108135009a0d94092883302ca393c54441658722005c068807507ee0fe441980df0676308403887fd10da2b6c5ed887511c62bb4421839f07da1f542ec834907c609a43f68a6f02ca26aa134c3ed0e721c1454c8cd30ffa21d441b80df026a0d9443688f300e22a5c710826886931f542f48e9106921ef4461835306a231fc3f68dec9067037c19d8c2100e21ff44368adb17b621d44718aed10860e7c1f687d50bb21ce43888dd714c22a245e983e3134605962d28ced08f21804419816497a73a443df85891c7520ce0528c70824b21cc568886d11e61ce438287d500e22e9470b85e7069e2a3c41983e113c2288409286c70d6e2a343dd8e210c062a2c3bc87750d3e0e72510c5c51a9e2dbc5b38a8b095639647498a8c90673a443de8c7f02491446095854d088f1de43ba86a707390d3e3888a2a802f037c0388029002e1d6c3c0879d0f36099452f83f107e60fbc58c833d093a281c4368875106e2bb41a78a9109ce2d1448984290aa2139c0148a5514e6259406f839107da368409a810106f20e5c4e68395103e361c44e861b088d0d3e00b879d00521e6c52f87590a22) (ReplayFast.packedGroup 6 0x259c4638b191ad6086c07f84b5154504b654d8cc1176d00be06f8017005e365c5568903139a0c74096854d0aa21dd4548869d06ea2a8c0e68eb31ad504b66cb8aad01be240c4e6831d00e229545398965002e301c5b88aa31d3a2aa430b8d6b045e3464436887510e62b0421f8443049e23cc41b8aed100a2b4444a8395050e30ac31c8d250856095412c87271a6a074c09687070a66209a017c0170256281c2648213152100a60d9802f0fd6269462087eb12b2037c6f389c50052224c55f88c7163235ac10d834f01fe2a5425a89e280531fac6f389c50d421dd42a6877712ae291406f8071002e0344162871304da11746b8846d09ce1cf4347830b0d8a10ac0e98029152a35ac117886d10ea21cc1278aed100a2b446288d75168a34742bf85e10f52110c319845911b500a634787130c4600a436d86751c460dc43ce87d2858b1fac6f389c50a021a843ba854d01be01c454b85651512139c1bc81d303ba103454a86171ad608bc74a886d01fe093c162440d8fd62a2427380df081a231c43a8aed1aea1ea455f87eb1512037c463887515da2d1421e8d750b36139c54b87750a9a379c0388501119220d421180ff058b104c162442381be231c43a8aed093e21b444187eb14ca005c19e8e950746185430e864b1abe1bac14f89e2858b1e7c1a582c4881b2564038821b069e278c25a8af301fe18541bb43798fd625645328a4501be005c2158b3d05e6278c41a8abf118e2c646b5821b0f8e03fa1bbc787181900be5b881b31b2e037c280812b12061fa44d58963154e272c6038aa11ad621d44398aed15a234043d68d75151e0dd40f78c19005e2e921bac5611afa179425c826885e70c3c18d807101be1d342a884e7027604d4101827f0216361c3fd833f0c3e30cc3d48458858b1f546318a6284db1a345de4269971e158428b41c583de30620d9c1c5036608ce00b8a6d0ffa1324436812315b625341288c41043f32cc34687130cf219d429d8cce836704ac6cb81b3171e1584635839c84272e3c6f7839c838b005c09581bf14da1fac54b87fd099221b40918adb078a1c7c4e241bf8aea111a0d9cc37002e13243f48a8e82ff13245014119939a281c09581c508ba301c551811916c10496478864082471fac544411997be363467340a588260dda014c6e9098d005e21280d1002e38940bf80d903aa05dc052855109ce03440148017156229dc4b481bf0d8a01c449481b31412049408c839f07e22c6419e83e710ea21cc6e68c331b42308437a86ef106e2bb45688a9d0b3a16ac5528aaf1dba041c2198903139e087c6234119824a034400b80a502fe07544948a0901b2139c2a88071036606fc36280291562288c1f089ed084e04644e783970eda240c54e4119814a0754494855101a2005c52c8a7712d2048c10982f30b3a357408c4125802e03440bf80d9014a15442738029156201d41f687bf0b2a3a2c61988c506720cf44228a231dd204920dfc17f01b2075406880a50aa2139c0148017156201d41f687bb0b2a24a47458b4f18662824462883506720cf443b8edd1446231c080855906f227b41cb8227139d05fe06880171c4a005c06889af037e1b14052855109ce00a45588a5914ee25a41f6807101be06cc11983e307ca288c4f683f116320cf443a8873106e2bb44328bf5093e10a46108da1026a041c0bf423380ea1efc74785950b7a30cc1648339067a20f451141bf814a154427380d10052005c55880750f7a1eec1f185951446037c0d4c33d186504960ea80d90301029605280d1002e049454940a581a20fb400b8029156201d40528a930352389454e8b8f04da0e5c55789cf037e1efc3dd823313da089c463887315a2301c6698aa51cb22aaa119c6c501a2005c4e7802915620f8437a8a23154a2e6c6698aaa8427037c068801714b229dc4b482271a26048c4638d9d05e621d40288837084506fe00b80d107da00a45588075014a2a4c0d48e25153a09b45578b8f072e273c18e8d7d0cfa037c53b89690b2a182c0ea8c0719a62a945558d6b10ea21cc4218aed100a2b440c28c2b1ab2374c72c8beb01360bd403641a987820f3c1e187bf1d1e1ef44f68a23192a1b941a58be6814b034400b8a93014a2a74092c7ed1bae2aba052c0d1002e01fe0958d7d171e0e741398690802f0fb40688501025601c41c880df002e01d439c87d50e0a1764052852b09ce15443a684b7085e04940f08cf1020e01fc0b2846901fe0f0c1f88b19067a21b443a8873186636846108dcd049e2bb443285950b42165c2978e7b168a1efc5b386c502fe06a402887ed1a1a26c20d4c5510ffe361c5928baf1aae187c0df407f814a0e4406883ed002e01d43ea85d900e2037c0928cf1020e04340f0812b0a021544273842f096e1d3439c89f703520f0403f80ff07e22c6419e887510e630cc6d08c211b9a2bb443285950b4226545a28b6707ca1b140bf89d083531efc2c4867080ff02941c880d107da005c03a87d50bb201c406f812519e2041c08681e10e7206a403f82330d6e084c4ca8dcd0e8a0ce446287ed160e21dc50283e10f72231c6d489d1046a2802119c39101a201d43ea85d900e2037c678810d03c217cc09585010aa2139c217874d0f7a1eec2ac83e30b2a16242ea89d1169e35d424e88e1118a1fb43008877046622ec26641a9873e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b4082812284f30cec5a78c211606224c43d842b014629d2134cda90baa1b9c5b784a91d7a194a096c121025a281a090cb7104f215343bc8551005203640ea801708620e5c6cb8c07072a09e42a6843101a21de41cb8d97180e1dd433e802901b207540bb801704d217941ba845d009611bc090860905de141c03a8ba5166217142da8419082630641b78b510e0a2ba47778cfd01fe029c1f386bf05be086c22c8b19067a21cc59c8ad1063a1cb44e38e29139111665538aa100e22c6430b8d0485df179413c854d0eea1de421883971b2e09a423786090b2a1174603867d00521fa403880d903aa005c0688a5112c22a9c4e58aa10a36185c6b58be910da21cc56087a70d9223cc56888950cba18f4118842b05de1c342818459120d10c6288827996e206cc01480d903aa005c0688501025609e429584e71b2e0d3c603849f00ea059407f84a508620c74223443189ce14ac06c81d5002e24d44de89b9138e3a9c4e487c903520cf430b8430894b2a9c4e58aa1035214c45cd449f893e00a42838b6a893f301c1a78d9704f200a43f484250a363712223ceb3163110c62ce85ab10da21d45608913106e22543c78edd085622bc085831f0622207a212c0d91c1d09e601480d903aa005c6cb834f180e09e41cac9c3151e2a2c6b5831d1d6509e60d98d97069e301c06885750ef21dd401480d904d2179422e846f0c12165413c87e90a0e01d45d2841306e603fc61a84e5035109e674e80d903aa005c553851b13962a840388b4f1b3a185c44988f50cc609e4215434f920606ca186c4df17e5081604b8c190e361f4a0e2c185094a1ec2098c6431c6a001c627410589ce04346994029872200a408281c50262269467a8b21002e15541b180df01a201d46f38991167a264c5a586ef1d9e1eec4cb859516320cf45a78c3310da20d43a584e909ce220c74b86728263071408280d1005201d43d2842f040a03fc3f6813113c60f9467487bd0f7e09ae2de81948263005c58c8ac1112a1fb44ab8a65148a21cc402887515da21b444180df069e0c6421581d303ba10942a681310eea317433e828b1389081601480d100ea041421781c50f4a03fc102846904d60f943de852d0f7d09ae0958501163221d45768e1f086221b41278071111a39945608895106e220c19e80df002e09ac0f08673185a348421580a3072a139c083810b093e3864186830f13610e564f08b3d138509ae0958501163221d45768431106e21b444180df002e278c4e28395167a074c2124205963221d4576883710da220c19e836301be1e9400b8501025614ac13582051a1610c42ca8c33182a13a41d2882d0ce604d45328a991d9a278c0e981dd084910be1f1841306962c1a102c0d100ea1efc1f2820484d71554135420581be005c6eb89e91532078459e871f1395071608280df01a200a403a8501025607141028725085e165422389a302ca139c2a881a9132d111e068802900ea005c5d28b8f08260e5c4cb899116320dd418e8ac1039a36ba217c0d100ea140409587bf16ce10bc0b283e70df21b944cf85e31c2e2cc420c8b710e3905962098164885f09a45d285e50ac2327c0258427983202cc3044205838a365c4d541c58be6041406f807101a200a403a87a5002e14040958e891dc20f9410280ff16320cf443688751106093c57681c5084e139c2a88d75093e10c4217442796322b0444a8873100a21d4576886d110617cc06f80290f4a005c4a98a6114822784719842b03a60774212854d02621de43ba83970cfa301c4e188e50515109619e842707460e9414f8823107e23540b185b11865081601480d11d120f9477085c90be6041406f807100ea1e9400b820510da21d4439888315da2b4407f833d038a10945288a6f151e139c2a884471ae9109603a81c51dc203fc19e824f110617245b386c51d120f942f980df00e21e946f38da9084a239427385511aea1c8c24f842f911a10ba0e2c5c904d22e9464f804b0389111e24f842f884e244c1d183a50d6216043fc44278f1e1e4452444258b922d9c36e8b5d12aa38ec5158c190bc607bc571420581a2231c58c8a1f0d3636a44724105820a06cc00b812b0fda27fc102816989922a22082c017025604144ca84c9040a268a082c0d1005201d400b8169020a17442de840d084610943888d6d1c821f4a082c0170052034403a816901be01c4280812b0f7e21e41f280ff06f22c64436887515822b6c441824f106e2bb444a8d61081a387c211888d086236a449381e1185a19cc690842b0146041427384c90216328c46b89d0820b005c4fe89e115160424082830d1c32168477e440d825608120b4c5c91dc20b142068422815321e45b38b5d0dba316405484f90bd2164c38a87d502d21072212ccf3099238ea211ca0509922a3a162c5c916ce3b845ae86dd058a31640f385e31c2e107438a8b30881b2e942f28c9f03762cc4184841c86f30cec19e89ee858b17245b38ee116ba1b7462c85e316162cc213fc7d306e2338a102c5650e3e32f20d9c12b037d00be6a38cd70dba2a82014c029135a00bc54d812d140e38242aa81e101be01c452a8a7312ca005c6f389cd167a27ac6eb8a9109ce06cc4368875158220dc57688950ce604ec1ca82031a42127c215810b04fe09e418787fb1b0e357c5238621040a1acc48941b381be) (ReplayFast.packedGroup 6 0x39646358a02839f005c4fd821f0d3e281458e82ae818f06ac0bb812b04be173c0c580ff07de031c0e789c7073a08cc594886d13862b6c75741cf86860fbc38f81cf03c2378c7278eaf071621ec18c8abf1d81073e38f812b039e0774757887b157e08cc0df8a9483bb2a245458a8f0ad60ec46358a8c839f1e4c1628926818f1e4c3dd812b1b76087c3708c5903ba0784063839d13962ca418c838b1385031e0f080711b761e4c3dd86e118b213d410f834307de1a7c3ba854d0aba393c0868eaf0716016c43d887f0616033455f884f106e21345e581390c8619240268b11052a08441aa80c70bb214cc3a581cf033d077627a821f0f261eec0ee869f0c8a20e44e241dd8afa0fbc3ba8b1d0aba2a645448319021a3abc1c5887b03a6077455f884f12ae29141a183ef1bd2067c06d80cf0446329c3fa829f0741097e00b81ab1382097c134827914fe08cc4368adb1d5e1fb453d8dd7150509e600b827905231fb454142799bba1a7c3c98d5316ba1b9c2de89331d6e1c44148873a84d31e4c1f683ef01fe0f8c43c8e8f0f7a16f463f893284bf005c09581bf14f908ce11a819e843f1e4c6a941ab83561fac00b8a850fda39c2101c55b1b09073e15e83a28357005c0d98a9b14fa1fa40bfcde3153105a65418b051531051e4ef89e90fbe278a096c9fb13fe1f7c502411994f6042e0a38ace805308dc6f0401781a2005c01483cf13da0f444d78d2b00ea0f043908b4b18162a7200bc391002d03661e78ec48193025c55d832915b9029e0d080a7033903166a58cd90dba27a200bc0d1002e01d401483c107a20f3c53880c513262cd44d240c5805229c41e780d100ea0f043de87bf1d2216f40ca80d100ea00a41e087bf0b7a0f3c3de80c50fda352a062ccc90dba101a02dc10d164d005e01483c1002e1404095810b031e2dfc1e8879f01b2259c4d680df025a0464548855102d20d2c209891b1d060ee46478687018a032452f805b1cee3a6469b84d3089a199c337847c82d304ac50381bf021a2a6c0f08b268233259c3cf8029078204641a58413081e246c7418c8f0d0e297c02d84d3089a150208cca0706760462096c34f1ce9048611f807718e62aec16d82e505621bec25585c7144e183c2f380968233005c08c8e74821700a41e0818f16fe0f443cf80d912ce26b4085834b0826323c34384d91cf9042e0958a0703662a6c0f0817f01be005c35187750a9a2c9c086871f152103661e9802880b3016411f803a80ff1c143b3402981a200a4712802901a203645578ef50052034406c807f1526139c2a880df0242273c0858ab100ea15d46028b71154a2aac6b5887510e62bb45688e8b16ea3402090c0d10052005c03f8a930992240c504407f8052034406c8aaf14ee25a400b852b00e2037c03f89cf063a35f433e8c0716e22a945558d6b0c2e21b44398ac111e6201456888951856340421580510e4e074c413407f80fe0e5c5c7407f8052034403f410b8052034446840d98052034400b8d97153a07842aa80d91bae273c54984e701be1fac59e8ab113da01d437785590f7605a451140d99bce0362082c58d0be1036601480d1002e28242648dd7152502563f48aa680ab025c5d48e2c80530e44068802903aa1404095812100aa041404a8c411cea01d4234816501fe036419e87ed1b9a2a3a06cc0171d6a111a04ac121020a387c02a802901b2075400b80d10256379c04a89591512271409684e7167a09b465989e308da06ac637868f15360c9437885ad142e06a437e4095825614040908055020a379c70f8363005203640ea801701a216943f58071169e357444988c9106a10ac4468edd0276028c04a807502ca03fc0d48b1909ce21d44e18843061e073c27d4095802e075406c85a5169e224c21588350276028c76e8071119222347328a91139a29546e6810b04060c3c04a412d8256048402a81051bce387c01480d903aa005c0688a4514ca2a5c54489c509ce2cf44f181ab153616b40968b4f169106ae28080750dde05943dd80ff02d316540d4412d83aa109440082f282471a341368cb3043e1c4c3bb853b06e21f5a082c05506c600a46eb812d024633942d285550a5603640b485a50aaa03640ea801708561fb45a78a6f1396146c41a831b061e231c0828edc82d32d3c449412d9bae048401480d903aa005c09689c51d6a10ac4498ce5157e35ac54a412d80aa048e1cb8b58820b06ac43a884308f1015609080d1005205dc00b812b00aa1034119812d02d201d408287ed08450416346871319962da450b8c5f0fa20e742f783270b0e1f6439d87bf1752375202ac1210052005c02a840d120204140b48123069105a60b489fe80ab005c0958dd71202041402a817f873a0a02082c17f1519015609082731c3e00a406c81d5002e041409189f3127a27f44ff8a011b9a1d1419f8341118a225c43b88090856231c09d80a3046e0152091ce1f01b2005c0b485a50246097c06c81d5002e29845208278820b048428080d10d462b640148105025a01d470f80d903aa05dc00b86311b521b9c13485950b12048c49f89fd13fe2d3c6e6889306f210ac5d4830b0619048e70f80d9002e05a4091825f9d0236ca091c01703aa0db406c8a61169e1ff419d84a7112621ec43a8c2106ce0424215884315da097412f80a3030a006469841059c3e)) (q (ReplayFast.packedGroup 6 0x37f2112c1dd1471088e07b8213828a1dd20dcccbf100e1e640dc421193e225dc58e8a311b6607fe38f8a2e83bb2c7472a41cf8362073c3bc8ab70ad626ea0e9c035047223fc05f80c101da32fc4038799077a0b343e085b90b9624820e7c7bf0a3e1de20e0cbff0f261a620dccb11038106ce24684990dfd06c651c8b051ca906ae3cc87be83270c5c356414b8ad6170456187590a41051e023814a828728cc4ea822b136d04e61f78d66825f10641b882190d760ada096c31319090486048841b0372124208cc41301b72ac40688a38819f100c0d88950818f08bc14540838982020c38640bd96560efa02dc79f1c4e293a02cc7c5002e04ac0408059017a2704345899103aa378c4e580c707c203fc06b805b03261f1434589370f2617042b5872b1586050c3728c830bc6385c2138d6e80b7005c4e0812b13660e743bc8b2907de153402d89c2818f1e4c74887bd0f7e1b942dc8d28817b016404080c7028e020402c80cf018e1f14345812b0e3e036c40381bf0fda27fc05e8d7881b71f14345879307c215646d68e910f7e1b9467a85b91d1a25fc73c8e3b07a2036a067c0590102031c0a387c5018e1a2c3c980c9100e1c7c0678a0513562a3c0d581d501b7035c2a9810a819f1e4c3e286ef0d460cac5b38db70e76172c3888c5881930f842ac87bf0b72352a063c017018e1dc46bc40c7802e1e4c06289a115062fdc5a583c11bae097a062c3e519d2151c3de4059818a27340968058818b01640628397160a2b6473a8397160a2b6462040c583660c146f18058817b15ac00b89a50446031a03ec5bb1bed00ee1ef80770076322415882da80b3005c5428119018a033400b8a85138228f44a78081057604ac4fd812114f61fbc0868ea31c0a036c067833b1342016407f878707de3abc43d887f157e213c426819f07460e940ff807d03a604bc05e87f480fb0fbc757887b157e067c19d8787109e0e8c0ff87f710be1fcc43483a507161fa417482a70642121403e87f480b3005c5428ea307be005c53d81391d5e21ec3f58abf14fa067c10d8059082a105c0648085166501663cf80590fa904e61ef80610f3e0fb46228d9b122e01dc02c813316f617ba099c5891bed0166030879f07be366c48b823f00ee31cc70b85e700b22cca090c017018a2a144e08081025638144d087eb0fd229f454185610d460cac2af84db182d016603b823f06522bec02c8cab095e2522062c017150a031408cc01713820d8c3f48bf681b305cc52740c5802e2a1475189fb018a29ec06c81e10aa6046206cc081002e270454289fb1d46031453d810d1bd203fc3cf8acf10da2b6c75783ed10ea20dc53e8e17188a1f4c2f380d9023204cc2a6804d0fd22a0c38986a481b31e7c00b81cd03aa26841ef80611b36245c001823f00ee31cc59983291956372c57d81210dee2522062c01702561fac1098a7c817b16142c185328103031406c8081017a073c4c889b107aa07744e680d70272271c472836110e62b446f189cb0fda1b4471489c5139215ac40541398f2604e46dd85c10b7234a437087bd15960f9c39c87d50d7e17bc0e18a4e83bb073c68d8de30189073e06280d9028f0e5c6e740bd818a03640958b29072e051c4e680bd138a378c756414781b203145948397025b378c68d40c5802e03644e08dd9018a277c1b1812b1bbe051c3c98165025a03fa062c01701b227041cb8363171e03145fb4147802e2a1404080d91382376454089a113be0f541b18ddf14fe035c11a836110e62b447158bf681b3020409580d9136626444d881d507aa051c4e1839d044a1de20a3c017138204ac39b40d98102051c0e7821101b207744e880d704f215ac15742798eea31ac34f8a031402396411a8e9a83bb1c7c0ea81dd13c2035c085854d1af107760ee8d790447075411241dd8e4a1fb454481dd0d3e2c72108c71f03aa005c09589df13f629ec1ea80d7021606fc70e41cf828e020400b87ed039d051e04080170446084406c89df13a227a40a383ff0aba09e44f04211802e0af410889fa857b0f5438f825f03560f545b686a3151e09e606b833b183e36ca134cdbb0f261f14373821f1b6e20a20d5c25f0d4e2c740d58a9884bf075400b8a8314f60ffc112c33b01ae04342a68dbc8447005c4d08de31355073e4d08993132a26942b58b1d18d61a7c4d483b1134d06ae00b8de31b2e29f20b4c10116c5031e53e855d1511020600b8081018e1e4c21780ff171611a44e089b10b9e0cf409c89c711ca0d644398ad11bc6272c72c8cc3139104e63c987bb002e27043e28da91b761b844e58d2909ea064c2b58b1d0c8a1482096ca7f17ee2a0411a8b571cb1031e06389cd1a36005c6f189c0818f02041cb8ad91c120204063839715b22c1400b8a9b0fd205a2063c081072e005c5428ad9002e35da062c7ed14f902060bb801703561e4c06389df13a226c449c89d70b9e062c5c5833b0f7603fc36283ef025a279438f89e1021a3abc6f4887b10fe033406d80cf157e213c4748837033e08943fb886b039e278c0f087ed0aa60e2c062813901460c842be808105d21fd41d041cf963a2f4421e8bdc825b005c4ef87a50d3e284c58e87ed13c5031e00b81ab0f4a05dc1e780c713f626cc4fc818b01fe073c5008235177621cc568812d0fda08466f18a04825b27ec4ff812d0ad6) (ReplayFast.packedGroup 6 0x2d742c98ccc828b22fc4628adb10ee05145058bf91a8a31e451c41458f3e1f541f684131d61050e34b820c827b1a8c5af40378d32083201acc7905a100b601a8a31006e00b451b85750d42363a02dcb5306bd00d651b80350d42065a01ac05b147231e40388035006e04f431885f3019a28dc4bb87cb028605dc07a8145145a035413e8cb50dde15542de89d5172a21e411a836110da093c054821704da1c4c091845d0fa228bc2ec8c50815328e463c8a3713e202a45da8a2e832f084c3bb414581ea03543de81970f75050e51b8de301f104f651b8a33174e1a5c329405b946e016c6f18a2c80b728dc06681430d4227543d285f3006e00d4168805b028a28cc48586d5046a282c12f8e4b06c20cec3e5813d13e1097e2d1887515822bb449287b10e962d6c6b98976828b168c3298ddd1bbe1b141c0839b13e225dc5678da715821d2c64c405b8be6140413e8a37019a050c35089d50b4600dc01a89b7044e016c51983fb0ca6193c58f8bd50d8a1ba43ab875d028a2bbc00480f9073a282c0b681c680b717cc280827d146e03340a186a113aa001c4858a0b0f3e097c133813d082603e4445805a84bf26dc01b802d019a27c41498c0901de21d44cc8aed04bd050e3d28037005a00d451b8261028627c413c86a112ee27c451982bb05262cfc14a8251141e07fa149c97713e226dc6128cb7051b1594517427d94f228ea13cca37006a00dc1308a33005a03340778999197e1a8412f88c510ee2bc477289b707020a6a12fc745145e15ec5ad847f136e11742318e6f1469050e51b8035006e098451985010f4a17cc0168007019a097c4db822f04ce28bc273854f1122231443b8c4314160d2c0a183990d3204f43cf80a50d1a09f20a1c0cd01f21f2c1b0814314f234aa0a1c9471a9a104c0a183fc827b0e6434c877d027a2e62133cdd7146d098634b8c2884bf0e5c14d424d8c4e2bca0dec79f076e0c0c3e941058c1206f4082423b852e0a64195824c8447088c3da8e16847316e45344225867a08d41e483588447178c59842179416275451a8a33067a39444398ad11cb228dc5b386c51a02379c4db41c78696293c2098d370772085c1ef805a82d7293c7368e7682871e7c3e98713146a1c5438887050faa38544db8731042208941e08143077e39b416789d5056a003c10b816b0b1a1d8a0b5c2270d8a25dc66686e9096628cc6808ae111e227c443b8e7706c2231c0e3822282870f0436287251c2a25dc3cf89b700e2251c2c781c3196a333402a86e905ce12cc519814313aa0fac3408d010c2e2b840c6816b11ce23c44f888f310ee197c4638251145a39dc4da8126844b1e7c3e9873104221b143898a350e2a1c4438287d50e4a38544bb89b7128e0ee41db858f038632d466680550dd20b9c2598a3302860b444ea82b51a022b8400788f113e221dc74c8361118e088e09380cd136a28b2108c34b041b0e743bb40d580e22adc3c980d4841318945d642078b9e2fea0e7c0d1150e005c4c741c181be035c51685cf133106e61d48301056503ae07581b1998e28ca075c0eb037200d431882491c0e0b4c16b81b1040e1f140e78699038228e41048b43146d082e2b98774840f06e4075863104920b5c01a824b041a082c51d823b036208945aa41b181d600d4318824b0416083410381b904920b5c70383c1019a086c33e8211147608ec51c82231c2a03dc1b08b55032221cc3668ad11c5206c451a877304f1088e0dc80eb0c62092416b803504960834105821b1c0e084451d823b147219f410382cb136e0f0406680f10ae60fa411c879f1462088c58289f1028230245aa827910e61b3451a8ad11a0108ee55b8db50a321eea11cc999147603ac01a86310496082c1068207037209241658e07136e0f04066821b14720fa42d3879f044627c46048e5f16a908463e281cf0d32070451c8209157907062b585c10f7607043ca8797028221bc66642098e4a1f1417041cf8f8a03dc1f28a3904120b82075cb89039e03ac11d8a33047227540dc83c1019a086c1b0887315a21a5410842239cee104c5eb41cf839e2c7451841cf8efe0e5c4f8833b00e206e407582390cae25dc06683c10436003c103820b039e0d844398ad110ea20dc4368adb13aa08ec51981fd04e625145148b551cb228d41338463145e04347578553026e04d41b582f5030e02844288260842328d472c8b54839f0e044a18b1507022c8c70d40eb806a23fc07587cb006a23fc0dc83c10436073c06681b90782086c1b08875106e03b44cc80eb12ee030414682930ef215742b58a2f19f608420e7c0cd06c221d441b80ed133203ac4bb87750eee15742b58397039d08465188db313e1082651c87dd03a7365c51841b983722d520e7ca3113e236cc51741b9998e00d40dc88ff049a03b40e989988373086c0e78a3303720e04066823913aa0e5c4f88bfd10e62b4472c8c5a83a7073c0dc8293070200d4066821b03a608e41b088ff10ea03ac41b8397042106e651981cf070200d4066821b136e09241258e0703720d84436887311e6201410480f70732088c4f88693067628d452187670e522f62104c87315a2086c12f8a39044a38ac68841b98416083410481b900c2097c0c74279928e1b345f485951c5e39543098ce30e361c5c3068d6f0bce333426b809684bf173c58d87c30f2e))) (q (q (ReplayFast.packedGroup 6 0x1a4c67186770e0a118c3978a2f0bfe17e408341f38ea209cc70a8977044e2f941ae8037141606fe0e081aa826f09cc70a8977044e21b457b8af906ba28e41e081c11729041e299852f020e142a09ac1071c1500ce01984b108b5007608680df067601c445f88c515b621dc4048eaf06d60d7409b8135030e0bd413a801d01422bf20cbc071067a1e344894191844e0c5c1af891d058d05c63508b4c813f18e4692872f0c36027c09fcd69055104ce3cd86b50fa504b62f28ba516ee1e6c2eb410586f20d6205fc451089237d2010c79b1b0100062b48ab70b82365c05f87031282148c294876109ee113c2288449032e000456187bf0d8a081435b87d10fa6179c01081290ad217042948451089e148c27b8105001a15a42e08529089e148c3b08b930eea06fc0968477029209247008afe825b21c40df41058e86005444788ff11ba10dc48280491d4a0ec447b40219596104c20c802102ee03fc456838106e20034025894712b615dc02c8ea5173623da010cacb06f610644564001956e2b0c2b485c1017e14a4228852309ee23346cb8aaf156e11243b081970d52113c21e86c50dca28ec4f681fd154a29644b480710bee04b411a83cf0632396431d88e711e223cc43b886705862bd4112810506820084000886105521c2c1788e20825f1bcc0e54105879e1eda05fc569156e365c0b880bf14762abc06685c115861efc1e0810503961b9437089ed154a08d40978a0916e23004555898f1cb22b4c5f8412f876204b64058aaa820b17042b48b6f1722133c2908b77020902fe2e0856915861efc10280bf01e22c041f3812d03962dbc5c884cf16ee07c409f847b0906012c232866917521f4a096c6e1025a05043bc412d8d6e1aec35c884b0c26183426e8b2b149e31f45d4893f128e258c49d804912b63afc1d88ea512bd02fe2b48ac3040a17043df83c10d8a02fc65a8977180e04cc51940bf819a2b0c36285c10f7e0f042b48205160a0e041088775180e2dc40df867d0d4e092409681f30316064407a80ed0c26391c23a81cb0a421ae435b87610e7204bc77b88bd06c623941b08873100a219456882870586094414e80bf11ba074e0e9834d043107ce0df8569158608142e081f30f7d02fe68080be842325c402c8c0716e231d44f289e706c22b4c68041f3959607ca102c5c10e561b940e54121824227520f9cac30b8215a43ea87d30bce1adc0e58b6f1722133c0f98089015633f4241866908f5074e3ae862d1b1505c62e0856909ea2acc2a58499091a365c55b8ac30f7e1b1437f83e10d16074c2f18d6f122a13f407b81e902e1074e5528a2314762c74661869117362aaa0e5c49b002600240088435087214820dac67d0ee9065e4a0876882bb1b5c16384a30c8102fe1898017046a2a046f18aa71d3e1b440c98d5904422ec4163864105e2128c13184451142214a021c313002e08944398ad1100a21b44798ac1079208d419e80710c2e1a045218e590c7a010c06384ef1ab20a1c250842d00a2096412a8dc7088a226c44e889f110a2264386865d097a117c40e88b31b0e177c1f9815d036900de1e0835906c20cf406b8a0b07c6266201ac9d51a86089c143402d806a26dc0168381146e02fc1cc897716aa28b401b81d282df3b7c4ea41458e26395a05fc035005a28dc6e0839c806b00b41c08a3707361a8c1cb89770eea27c41338d970ade28bc5188a2d01be33040ba803518f22ff41958a39043602fc1168a0e805b28dc56c8145146a26dc51b86a1169a1f2c0164145999628da0a1c69704d22c7a099c9d5046a1dd43bc8381018621cc5688e291a21048637285fc806b00d46604037946e1a843ba80370aca2afc5648a2f025617cc2808d41042628e2054c8b9099a180201bc5f3005a28d413988c9015200dc0168a35119202a44f882730eea28dc61f845d15720a32054c5010be628dc13e87131cae282c0548d4510ea2bb40908793024628e46a08a2e824328dc280827d0e26037c03887750a9a251c50b87d1040a17640918a2f09ce14bc5a287d909be117421e80ad08f9047e2b785751c7100b651b802d045e28cc0cb875f0436089c4ea826107f60934375865504e61dd44a385750ade15ec2298473089609f40a1873f199a0cb41928c190242047c2f5816f039500b632a82730059030e1ac8361067a035c0e08409141500b63ba802d146e251c2b7857b0aea1594516827d12ee28c451780df042e0f0463c818f197e00d46a68a390422030c6a08087065a01cc26f81450bde04cc3e7873c842f28b44bb80df145e28c413e8a371982231c4f8887515da35046ba8745147216544cc80d502ca2e546a98ce1042d065e10d822715e6275207dc3df018607ac46082e700e6174c0b6819881872ea402a87d503860ee2060c0710c2e1a0456f8d00817f155406f810d1af63502054cc79031d00b651b86a10eea28dc350802d019a15342b7857b0aea15945168977145e03ec07c87cb04fa003c06180c1017e065c2ec80a9117e23141278877123227c41098a3917f2282c3cf81c6842709f43e58977145a31e406a81651a8a282a054c27d145a01c42738a31146e35047458a390b2a1ddc67080d51b6a2d9c10f887913aa02a45d38c4f14160eec112845d041b21b41278c50832f09f451684e7146228dc6b681451a823a2c51c859501aa) (ReplayFast.packedGroup 6 0xc192404980062df2023c003012d011625985bd1a9100361ec84c48017000c00b8917001a24340958439086a002c2e780f70ade1492006c017122e00342b580b8801b000c00b8917025610e42458435092a125c29281cb01ee170c05c400b8006122c24a849711fe005c48b856f0395000e0228049001a000c005804703f901160058003001a011c04588ff0ade22f407e8153010a012c02282b3180a378c46e82bd002a138c30b822f08f6328421e817a8117011c07e808500960114006800300160234484857b180a116c045408f8fda0052046c00d0016000c04688fb010a011c07e804b008a023c22d85650117022c5a3408f8016000c006808d19ca23ea046c00d0016000c042808f011a2ccc023890f0aaa054c45e838d1296139c6608cb70676037c1e088dd003a05d434e88911d160d7448685950436089c65c888e811711ec35084e2808f15d400680030016022c13988ff028e011c43889088117000c006800b00960114602810f002a022c13182b3168d043e26d82228117000c006800b11fe034446688bd180a23740a9838901fa023c0428725063a0cd4182890d021e126c1a3888f049608bc19d82dd01161b7a182c31d02a61b34244410f8caa043a181c6550c5d051632a83028033051400c416b8caa05aa0dec655037904c632a813084ff09fc00c412382460062179c80b00310bc632a8ec885df332c00c42e98fb20062173c6c700310b96347801885bf3a9400c42d78aae0062167c3bb00310b365df80188597338c00c42c58caa3a7a15ec6551d390ade32a88148567330c00c42af9b7e0062154ca1700310a9e64e8018853732cc00c429999a6006214bcc6f00310a5661e801885272cbc00c427d88c6006213cc66b003109d638d801884e31c5c00c426d8c560062134c6690031099e344801884c71a4c00c42618caa09c212fc67b0031093633b801884771c4c00c422d8c520062114c65508c907de3468018829b2c5c00c40fd829a03f425584af009601142ba847a829b03f425584af02a6012c022800d0006002c487814d08f611f42b785650d4e1a7448b8955045a24da0a6c93101fa12ac257804b008a15ec23d40fd801a000c005822912c603f448787ed11fd051e006800300160344466815306c6369402c40fd83ee24dc0068003001603f447f80d1119a2c14438838100b22cda07ec575128e011e006800b0006245c0228047002e24c41cd814d028e07b407e41fd91fe32044b141f7801a002c00188ff0452258c0a9827306c6023c046808503ee04ac00b8b33073a1fb4582895883ef24c4114824d001a000c00588ff0452258c247808d010a0114023825f04761eec2e881fd0b9607dc63b423b8452258c006800b000608ec47f425f801a000c00580d1119a1e4c11d424d92c60034001800b11fe15e4640423b8fd2259a116ccb712b5012600680030016012447f80d112d508a60068003001623fc6f184d10446245c2bd8017166d01260a98049008a0034001800b04e61a8c47f838300b224c41cd8bd50475088e02580450d421202108c33b07a2039461941fd8b6a171424d41bf8b36233a0a9c93f001a000c0058153122e06fc48788ff0fda005c4b181f3126106fe00680030016054c48b893f001a300459b8017128d054e0a9800d0006002c0df895903fa23fa0dfc00d0006002c47f87ed1bc6258a0a9c94702a6259c49f804b0fd61fa44ac89631bce00c20a9c967127e0034001800b180202e63f5890e8033006451a40958f3e1f4c3ea809518920edc1da835316550256007835116560ee200cc1bf00320254554401984222a5c05c87990032279c1f080d115563a445a5810f02a615620fec0d10001043e24c82228173287408780b900330aec0fe8211152e15e43bc839b0031043e0fe8211152e0e045ff40b981a22aac1088a9713ce06fc05c86e50df2043a05cc211152e0344555879315862a040df8aa713ce0f0c19e81fd025601c45358a4d12ba2ffc600839b16ce1cac50189c90b2a16d42e483ef063a37cc4d486a901ca3b946f4886d10ea2b0456d888315da22541b38bed0856094c0e881d91cd2207c417885d022e0a9c28983a307421e4405c8b2508822b5a0feca3504522aa404a8a351312005c0fe42299312084454b8a35002e03440008a80842306fc1088aa6843f0f9458942178fc22ada109c2bb073e0f8445142118fda28d2102c33d079a0d620dfc1bf146907f66f18a8083e70e640b841bf8d42378c540801716f226220c9c129102506362308baf114e095c1a241538dca37ca097c1530749043e1118df2819f01dc4914007800e003c0c680f680d714846ad865109ea04ba00cc9c90702279c5358a4d12ba04ac1cc8a3514063704189833b044e0f3c5538c07153e3a7469c86d110da21cc55f8adb100a21945688c2b0326087416182c71a4a057404d801905e2014c407880d102e21743f9881d00d60aa40ab810f03a20fe40678824826f2e2402c40c38da21a141398e1512ee089c09b8cff11e221dc5f28a0b037e0cec3f08701147627c43cc80c307b210bc4cc41bf84e638543688685026e33fc478822712ee21dc5f28a0b0e020d7401b81be826f1d4438081f3026e3aa20f9c24f0c2e28d430d874f0c2a1b44342831704e638544bb8071128a28940f98873100a21240c9822904a2)) (q (ReplayFast.packedGroup 6 0x378c00140a794860aca036c399029d000e0368e53047606744d280a702161a640b88a1907be1e7c00180190732104c178400380062a5411d8a7d00da28c41e9812b014e2714532895713fe087406acaf110e620144368adb045e185c34081a71df1000e0ce89a50476042c0b88a1900c224b434c879f00da1e9434b80030ebe03541228af282e328c403680a7138a0e7c1e6821d02e20e644ff8b8d1db6061a0ceca7d058a067403683dd03e627fc77280e50b5a21d45768319036a029c4e2887515da0c6458f8a95045e21cc568880510da2b6c6e480a7138a08bc0958a6512ae110c16e824a84a723b418d419d814e27141c78a30827b0ca41918046814f04f45184049814e01240ce41bd8696104c0de413d860a261409e8c4100d9043615886e305c5042e086810b04cd02961a580a484770b1453e410d821a0c920c6ce5500d904364c28de3058229f2085c9e306420c9403683db021a27145d18873100a0e1408583ed06c628c434c8b8d0f3e08ec1478187952a15ec58f410d96b6042e4c2810b064e18c44c28387067601b41ed8a6512ae27141138ba310ea20dc5768cc714fa037c6728a891c3a04342738b09030e337c651805105ea094c698410b930a0e1c19d806d152a2bdc4398ad1064e27146bf82b3152a0cec4c2838700da2bdc4398ad107b60c9c4e28d7f10ea20dc436824f15b629f414d80df070e0cec0388a4512ae15342b2818715120434273853502162c245c280a103190c9e1828a30864b394c036432186420e0c518432186420cec0368a310fd22a6419389c517be07dc3ba857b06490c9e18286a316be2612192c9851d5e0a645444321867601b44f183db10f62afc57a8af9152a271451883051bd6261211dc23b0fa50c6e5f4835e863315342b38c6915110c5e0ad8180861b23e442d8ca0860b034454e813784e604da175c23b0fa10a0e22e865c84d70cf41e58358816b1f4c3e8873b016a072404282fb01161072104c3d90f6d069e22182dc827f1b845b340d586a22772036c06d14fa2a6c0388a3107ea005c06a8a9d130a069c4f18209134a03945ad83d1138a0e3c1358a950dea3b7c09f8b6701fe165460e886d15b60a0c1cc87790a9a06a460784e715110a0e4ff8b8d078909ae1c78017130a08bc5c3886d10e62b6c4028ad1049608bc4c2895714ca185c340823105ba099e2bd8ec313fd08264f183e519d22e5413587bc834f01b453e8a31002e261454d80d504122a540d38b5b1389069e11a83cf00e20fd454e838f04ce08cc0d389fe84cf0e3c00b898510e633ac4028017130a27fc147824b8af60bca10ec57b0535082653e8017130a04fc6f589c505060e644ff81950af632b20d3cb871776269421780fe832b089c1e78ba302ff2164650413f8af60a4a04fc44b0d3a192a036c06d01a228c2040c6e1041101b654d8081027e03fc54e8a53134a0f2c04f898501ae0aec0ca833d12ae29942b7817f1bc60acc3ba8c050cfa1a9c54a89c5148608bc1ad86c50d9e21d44398ac116ce210c40288950b2a28c467a8eb51cd60614215828b1ab2096404d806c81032a7454d809f032a04fc07f898513c628c404082b3198e010c54a41958496261209fca9d032a278c0c589a5013e261451887cb02fe04fc040419587c215645ca86e51cf104fe1c880d7001a21cc568856f0566301472c8a94813f2a742b9887115ce28c470989c513fe0cec0ca89e30626089c1e782eb073e062c4d2809f153232b414d8a951cc22bd204fc22706761dd433e895714ca04fc1f683f907ee1ce4382809f152a099c12d8e6b10ae2afc69c409f879e089c1898af50da221cc4328ad110922ec404f82c6827f0f3c11383130676255c53282ed05262a5457a86d110da21cc5608adb100a21945688895129a254410e8bb119b634942158257034e04fa175c3cf044e27fc19d8b8d05d60acc176c25b17be2cb473542eb953232b4175829a832b2a745728a53134a05fc1cd89c5073227fc518857307a2395454d82b3032a30145c682eb9db62a520cac2bb0426172c2dc81950ab10b164c282c1802e28c2125c39317122712051c27307020e6c51b898b01a2016455740838c62146c4e58a6f12c20b1412589cb058a185c1c286310a3629bc4b0808317fa21b44398adb100a2b4411882dc8107272c0518af110da020c43940a381ce272c12d82c50c2e0e1419d86310a3601c4537896105d62014568884717b2107c16e8d010c7a14143b382c1014621ec35584a11056014c3d5880f114a1b62175c3c101ce272c1628617067618c428d807114de258443e82dd10aa215c4748d010a0a1b1448987810f561ef455642dd84b60e1419d807106d60f140d78bd9083e0bb405184928107272c56d83c511e61d9c17b825b070a0cec038836b035e0b1430b86310a3629bc4b08a51100a2b445ec841f1a0218f428280a30d56128448987890105092e12d8617070a0cec03880df19be2ff47378c6d021a0424436887308be23cc40288ab05d6107c02887fe81f70aec19b4003800603ea05fc003017d088e001837c834b000c0d241fd8006136202ac00300a901ee001807a82f7000c50641538006121a057c003015d051e00189d8821f000c52540fd800610d207bc003087502e60018494812f000c24b408d800610e2045c003183102160018ba88097) (ReplayFast.packedGroup 6 0x6d42a1423d83de011a0ffc6a7025a1df20abc15702b60fea0efc41b058a1f520e6c1b50ee906463508161825a1dd20aec28f0fa9026e117838f15aa0cdc19e886d10e6220c402886515a2031c16182c71a1e057400f829f07ee026c1f9839502c20e920bfca2d01a22a1c75183cf07a235344ef80c5134105be0bf819e80931e8c0b6804882c705d45fe40fd888a227c1bb40e78fda04b206ac0350fda034e0968c0480cb1fb40d38774806b00d46638a2c806b035437a89d5005a0e04032803512ee0e6c1cc824b136e27c4341825b1a86089c6ca4035806a339451780d50dea27541ec80650de61b84666838101a626dc0068875180a2bb43a2812c81a70e041cb89f1066a05d418c80d2806b019406a86e10dea1b141c0809f133224ac43c87bf01fe0f0419e835b006a26dc1cb839b13e225dc069c86d049e1c7c517891902ea0cfc2ec812d039a0c9201ac381067a0d6c4398865100a21d4576883713aa00b45128d43044e064416182a3006a27c41cc897719ca30140968a2f0a9a077c2738d751a12206c1e6403584e600b41c08363073a092c341825b0069019606a86f30dc233342be86f513aa1b140168a25128a0e0404f80d301ca039c06f899912ee24ac43c839b07321efc07f89b713e20f045f28d43044e21b44398adb10ca0b0c16382a105461fdc1fd8065077603ae1e2824a81ab301404f80eb0f76165451680d5136e0e042a680fd12562664072816310ea2bb428784e70519058e4cc800d02de2baa084c64b0c9a10f410d8b9d0a2903f62a6809f0f7a0f043dd8595145a33942bd811f145e25dc1f184e701be06a407f40eb813e30143b980ea81ab027c34f8397073627c44bb80d5180a03ae3dd8bc31675035604f8a2d01be1eec3de859507820cd443a8aed1aea07fa04fc7a50eae1e043cc87950f2e2adc07580fd04360dc406880ff013e090434f836d145a28944ea864b0eee0cf424e83c9087a12b41c0839707361dd43e1835913e225dc2a683e710da21d420284a701be05dc4418aed02120e8c1d28bf50a2a0a8c274816307fa21041e6409f81fa035411e837101fa1e5c3ca87570d3a027c32580110349035607e87970f2a091c04fc3710eae027a018c03101a90b7601882dc803b00c400e43ff80622f021fec0310ff10fee0188ac487ef00c43c543f5806210ca1f4c0311cd10f6e0188706879b00c467743c7806213b21dec0311b0d0eee0188400875300c459243a1806234b21cac0311a2d0e3601887f0871700c44574387806222da1bec031103d0dee018881c86ef00c4401437580622f321b8c7970f2a1bcc008800900262adc3188cd70fc623fa07ec7970f2a1d5c1b886f30022004c00480fd0d3a193a1b8c75718050dae76189f081d703ac3ca879708aa0daa1b6c0d1199903ae3ca879708aa2adc3ac87570d3e192c32787b30a4e0344075436b8d3a1e5c3ca87570c96193c37986f5048f004c123435f92e2005c4ea435584c61dea1a7c32501660c8a1a6c2010f7d02567248094803b0e1c00e40018002102a021c38f00850bb61c482ec84230e0c108434987120f1a0a7c07106ed050e0a1814e868b0e0c769433f870e24a2119c3cf04650cde1c78c38866b0e1c3fe432b840219820fcc5f303f10ca62f985d283eb17cc0fa43278be617ba001c61100050c9630680028647182400143218c26000a0f8c1f10005079e0f3800283d307a4001431b8b6e000a18cc5b500050c362d98002860b156c00142f18ac6000a171c60700050b2626e8002858b179c00142c18bc6000a147c5e50005099e2df8002848b171c001423b8b8a000a114c4cf000508762e1800283db07b400141ef83de000a103c5c90005080e2b680028403170400141f38af2000a0dac5610005069e2b48002831b12cc6d84031800200c44be8a29002e0acc52e412d8aea000a018c24b000300c40008381182103065ff8002806300044be8393171226f2000c001137a2d6c01840018062000426080c1025a000c76589f714520f4c6038a6702972bc46818766825b04b40004031800200c4001812d8fd628a2060c4c1097a1a8434e8a6f14ce1b3406040318aea25f40008a29002e034452e8a770eea2c1409b839d025a08a401887e914dd04b658284f304060804235837302590006000854d14e6130425e807102962d6c4de87750cfa1a8434e8a6f14ce185c060822f031a1b1436888f911ea276c43b88e90ab218f4508833d04d60d744ce8509040e29720a5c0010a9a29cc4be81a70eea130425e80710cfa1a9c350869d137a29bc5338617018208bc0c686c50da223e447a89db10ee23a42ac863d142210f419e814b06ba037c52e41a7800229cc26084bd00e2000c2aa855314ba298438f8cd119ca375c4de867d14ce29bc30b80c1045e063436286d111f2276c43b82070ab226741358a108003000452e81a7137a2d6c4be80171451069e03884bf034e39ec46588471452130400b897d0af630143bc8a6707321d9c4fb41a7898215946eb8a6f1452005c4be877919ca0e6453389f7045e0c343b3400194e600040018de314de1fb4514400180020344514419d93d2378c4ef418d897a130432e418793d22c7c4f241719c622a0a057c061015e054a0a7cb1f1b521a5c2e585b90a3a2f14164410b81ea1d6470185cd08ae149a001c18d1532)))) (q (q (q (ReplayFast.packedGroup 6 0x6d64c581a98fda00a2052c0a51cae0f34183820f04c105a61e0802907ca25b41c7833d1b9903e6014839715b2262c3f68976817b33846d48c5700d500a64bb80d1131e2adc05e806b025a00a43dd86e50df21d1c16080538faa1f44192834f061206ea014c97701a204b43ba867d0ef207344ba833d078606d44c387cb00e22adc0b4898b125e25e42ca8207040203e44b689810d52381460e886d10ea21cc4218aed100a2b445f581a90052144c22182a30d4e185c4b78913063a031c6e98a430f2209541ff81571022060c0c0809d00a500a63a7850309d613a4014805a835325dc068898f0f960f0c0d484e509ce260c38f828f02ba11c41b9839c839b02f4035897701a2263c1f08559172a1b9407c41b5817a01ac4bb80d1156e08f476f86f512da25d43dd829f0f9638142ca8981183a21d45768c050a9a06d45c0850e817b25dc0688ab7131e07344c08201034e0a7c3ba80bd1b7604fc32281e30e8d02f64c382a312ee07344c0829502d2262c05e8397076225ca05ec97701a207344c081a70eea19f455b829f0d8a0a541a683c1040205a44b7822b0c2e0e044bb80d1156e263c4c5839d17360b646f880ff067213dc0c584131cae1f540a280bc839b25dc0688ab7131e05a44c5812d054630143ba8779130e1a9c1c086d112de0d1c69f822b12e623c443b8337170e03fc217896c83732b4c112416982d2263c068897682d31a840b480f917920b8c3ba416996ce1bb436e8747058205a4096832282d31bb436e874705821e4c39987d081f30c6407c41518dde022c19686a109be1cfa07cc23b0e8d039e18583130e7e032e375806a813f25b407c897713020f643bb80e701ca165476f806b07021dd42a6809f07aa10941398ddf12e608441a284e509ce21d40dc898310862bb40e6851503b610f423c87ed02a2028c37380b50212194c624875f04860efc48483ed02d2032a212c7770eea027c1ce856502c9039e04f87bb1aa625dc379898b0e8e039c1ce84131d560592073c69f01ce1dd21ecc775027e39741f1811e86b70c64302431b8636102216acaaf05030344016427b954a03445194163849625da0a6c25b02c60d8c139814c806b00d43bb427792da0f646e6416384e60d8c12d81630d0a091c01682b304960d6a123c2470501058e13b827b0cfa096c1598a7f054633441258a8b130e0b540b14423802e261a20ec26d01ed10462bd856f081f260c00b8a7a881b0cf41e58dcc881701644b74409881208ec30c440994be081c4cf440784022ddc1478b0d08ce0c8a202c61f04aa37e21ddc7d707761f4a201c7eb034d1006160830d069e022c3ea42a78dca09c415387d106020b1420e43fb809632ba1fcc6c50da20fde2ac806a86ef10541db435f8e2a1cf417d87d285ef26ac6e68a8285bf185c21f83da852b069c3bc428d9da22a92144c2f70d5d0676388819d1ad9028e4e580a30eed08f604f82071a3d079e0f3823c842b069c294420b9c262b9c70a41c9843a0c820e1c58f03860c9a09dc3f906d1009e2228027003e04ea087ccb101de043a0dcc62706a21d8a0cec7d303920c9a012c34d0f861d643ca8ef30a41006e00d80250511061e04f87be805300a41bb406b830e01ac09589d506be1fb40ce418780d604ac1af819d030e0b7c4ea4187830e18c44ea80d100d604ac1af89df042a26c455b834d03720a7a0c3c06b02560d7c4ef81a70ef227940c3820b01aa27aa105c9d500d604ac1af89df034e1fa40c3406b80d6277c4b88b5b136224e414a840113a20fdc03a89d504160a342a68775180a1a8412589e513d2350c1fe420b93aa0fdc4f6820b052a1e942ca83fb080a2d9a146c97113aa0a541fb89ed04160a344f085670eea100c2088406880725c42b3877500d6277c4ea840113a2082c5ad89b112720f043f689e9030e00c40fb428d92e210044e88b5b1362275414a806b13be0fdc03a89ed04161e9429584e70422264c201828d16ce06e4202c7ed14250a361088ecf13a60f044c98389127217442de8cc9001e00c4146813913ca086c43d850d0ca1100e5ca8e910f7a16f466486b70e721f440e483a2880333ac4b843fb852a01ac4ef807513da25c45ad89b10b2a1efc0dc8b66841725c40f9820b12e20a5403589df16b626c449c83f700ea0e944e889d51a860fec4f2824b07fb00c4587848887f725c40f98c0487ef03444ea429593aa0a5416fc7e913d50a564b8857b04172e5c4f4406b92e2082c03586a113d101ae4b8829513d627540688ab70fda01aa0f1c5b9178d01ae105857316b626c41008335053e0d340dc81e30c8a191c035888e852b1fa44ea421581a204dc4f641b98372092c1af82b313bd06e64f286c507823404478887703723b3c4e98b9b13a906e64f28af113a231d44ea838f170e0d844ef80d715ce25c2007c7b90f2a12641738271054e1f440e481b9042a003c14a820f05be14fc1d1820109fd0f3671f8b9887771e74193438b871623621d2c1f31d850e8e2c3832683d307c40f48046872b13dc046437185760f9a1b6c1f10592000a074c79f07be03a46cd8085082a105c0f58c6486b7262c00b8a82867f185c55041bb8376011a19ac20304022c02071c0e308863bb411842c3887e0fea151c12d05e50a860388c1a853f08043dd428d8272296c5dd414d829a091e125839c8483) (ReplayFast.packedGroup 6 0x13dc093817302d5039e4cc801913561fa406a89ac8197266400c8b20818f266400c89ab017b1fa44d640ad9342005c4cc40a981160e72050c9af01a2266204ac23f041e267a045c08b073625b44cc813701a226ba045c019135626643f6899901a226bc09b80c112d9009e01380fd113a16642ed80a880330064392802d1b82378c0e7407f8632102202fc6d3087e16a450a863e80bb2bc4560889510e620144368adb07122534215814d04ae031c050837c8097045409d403384ba09544d9401983221c9401687c51bc61a8400c84df09a2370402e839f015a1e4c6eb87770eea00cc0ce840f0702153423683ed0116002c174876f06860e741e1813713021034273896d02463bec11e8da916ce02f416f86c50e66012c08287d1008e21b443985d91b462b6c1278ad10a5e0abc1b3865b0cb218e202ecdc10032134426f8725005a03fc37e80850067321c3e987d500161c542f580468033378c02f80330d42378c0c88725005a1e4c3bb8bc90eea0d7c1c0854d0af6011c15482b700ba0c8c0fd82d7053603fc39f8b67078206a411e840b073a022c00c858903c2005c0058ed716de063406b847d05be01341ab405d80661a843c9835f008e1dd42bd854d0eee0e04392802d1bae10445e48de30322012c39f8b6704720e5c09b82e913023bec19d827680971e4c154876b07021c9401686c50dce1bb416f800b0c2e15f42f587d507da106c20b82e901fe0d241a18059066625e44c084e7046a08cc5c28de510da21cc3c78adb15a20da44a6863f0226097416140338d42378c0c88725005a021c5cb857b0aca067402e807f05be02b43bb83810096025436286ed0016032c14b82b70c2e11f421e8033016e07d409183e301fe08d40dc863e81971c940168191172e15940ce857b015a0254376800b0d42021c025877707021e4c6f1807f05be0174044830b065e1cd420583bb0fa20fb41d1858f0b1a1efc1e080cb01ce09b41088247149e006407f81e11d660cda073c7931b6a0b2c13f8d8881971b143bb857b056e0d2423e82e902620dbc6da40958d42021c056804b0eee01740c88b970aca06742bd8de30e4a00b4172817b16ce0adc23e84ad0129012e02581fb0e7d02b66f1805f972e15ec392802d00be0642052c98d002e2a1203fc05d03222e5c2b2819d0af6021c3508de30e4a00b45ea807f05ca05ec39f82b7009611f4225809580161e74392802d03220e7402f87bd02ca2d9c2de837080bf017c5c1407f972e1c9401681910af61b9c5c18de30e4a00b40c8805f802e0afa02ecb970e4a00b42b28411032206742bd854d0d42378c026805f015a0a5c39e873f0d8a01fc5ea86e901961b9c1c0800b00ba039c1ce879d07021dac16d8227012a03fc5f2886d10e62b041278805112a0a141458659014a17643ea83ed0bf610aa052cc51057d02563ce834b082602543ea81510b1e16340e3407f80be15942bd80871bc60644392802d05be0f343e683270f9e163c2c6807f070201741ce8b9b01fe0d2c69b8303077d01fe056805f1bc61c9401687cb00ba34045cd88e701fe23cc052807f05d10f363508725005a1ddc02f838100ba0e741bfcb9b01fe1e7c626405d810e022402e805f0815006e340801a869f08740f38320867f00a44c64333925e0e6c49a419d89321e6c0ce432d8fce00b2180c2f3198e0cfa009c0a31395002e009800a85d327c44fd801712e50b7e1968a7e81bb110c16f407f8d42137c174807f0e79004622180dd158d002e00880090016242217dc30105f602ba196c42314650a9e14a877903e6073a024c049065901ae153806a85770fec0354025857600920d9c2bb0365003e15d800e851b0aec14640e981d201aa198ce8500d50cb66e1806a86473454035410d821a01aa10fc21f00d505c615d8170827b04f40354315991a01aa109c21300d5033e067806a83fb07f4035403b807601aa183c6c100d50326064806a818b0314035407b80f601aa177c7a100d5025615d809485d733a403542e3898601aa16dc2bb16fd0b5e5a5806a85a7396c03542d185760b42167ca3f00d50186030806a800b001403542b585760cca025c04b00d50ac6645806a855b230403542ab85762f7214dcb7300d501ce039806a84930ab40354243856201aa11fc6e500d501de03b806a847b0f94035423985760cc2108c2bb0569083e37c806a841b0aec12441fb8dde01aa0fbc6f500d507361f0806a837708fc03541a985a601aa0b4c3df00d5054615d83ea8287014418a41238f2e39fa084ca37002e262c6f5857b180a092c550857b01063b0c50240a384e61a9c05140f9855601aa057c2db00d5027e035821d015d006e12d8767045e23e443b888110b6302400d82dc8033027c07c896f12ee03444c78ab70212262c15982ef02460a6c0fb82cf00320bac4c0898305ae153422e89750bb201c44c3820d066d04260d48976816b1b4404d409f92ee06ec04f8de301a22adc4c78dd702c9027e04f898701f225bc0688ab7131e06ec014897517361b143de87bb016a0f9c2de8efb1bae067205ac0d1131e054439c8711047226040b48dd71305027e0688ab7131e06ec07c896f03f61a5c58f86e717aa050c6d483c10a9a02d41c089810b2a1c4438a8efb12da027c702897507ce04240b481510ebe189c4c187d504c214f41bf41bb92ee)) (q (ReplayFast.packedGroup 6 0xcac43c80fe824703e41bb40bb8176260453f857b02fe00645418b5b05e63b0c4e089fb045e05ba088c1110751045654280191aed031600c8290817729fc0688065147a253c0958019026e1f2c541840b02fe0c74342822f0fd21fb45428793018a003c0ea80d7021e21b44398ac1100a2b4444a8d591856374c692842b00a20bd41f682a302ba185c680825514f618f436783bd078e371c07e834102b202ea087c3d101ae2fc2077c28f00c902e606b800c816b0c741e18685016902de27a8203061a148a057c1a3001d024e1c28af114b6024a04bc5bd001d023e015800e804310640104079834e0722029c30d05821e7402940578402080c0e540459c86005600c898a80130d4c1a88009008a006406d801511fe1fa404b80b902ee243420483e3172901161a98351001223fc00c808e805705dc18d400981de011406d8123021e0d4c1a5875b00ae01e403780db0faa03bc0f9815d05820b140948047029200840158009048a066a037c01900dd01e602b80db01de0114091810f00320eac0b3816d008e0084004807903460914037ce090e1d015e3ad80db01de011409187d5021e0064057835306961d84043805700de045409d83ab02da070c05b81a282771d6c1a58353010e03bc02280db0246045403780570faa043c00c80af0ec2066c1d18589016f303c1cd82b5016e12a415c8328824702141d38122821f036c02280ef0eb60f8c0878c7b00121ef463f808502470eb472240af815e0594070c23f07ed02be0b4807701de03840228199076601541a580af008e0d4c0d1858b05760eb43ad81230e1e045608a80da82470344032807700aa011c07781a30332162c15d875b1c1204560f9815d032502be0b4807701de01140d181990b160ecc1d6875b015e002416782fd0fa6036a057c0890229015609e81bb015d0116091813b02a60f8c0f581ed03ca1d6c09f80550fda21e402287bc82cb1d6c17182eb001101563ad805482a704ec091892b10f104ee0f6813b02a30cb451c413b83ca07b40f5813a827f0344032413b8eb61f94704805500c904c651983d31545048e11181eb022b04540328085004104563e280da820b03e46548529076e069417d4049860e012206dc065050202f605e80650fc203560f982f28197247c11d83191aa204843de40bd817a03fc06d80cb03e603540328105040e003c1e5870901a20452082c06501aa036c06580bd01fe04140f9870901a2247c1e081158ef20e641cd89f1029626da082c33d03e60f242fb82d8817b036c06581f300ca02f406a80d107f2041408a88f110ee04c443c8122826303540f980bd040e048e00780e50bee082208ac2351c51041610983f70632048206dc0650fb6036a078c1ed001d035603280d1003228dc06a81f301971f8403240bd819615cc05e80d5980a09ea05ec0cb00ca02f40688c5a817b0194068812b017a032c06a8ae713e1035630b838506760a043848d91007e006e1c2801a819701940688a2c817b02f45ad89c0817b01940688871136d00e60c78039197d01d6078800e80cb019403a83831475027e1ca815280eb02f403a4039843a01840b4809f02a60e5407a8077019e14a40f3803905f500ee07a803a80eb01d454381a70eea032c66380d51549032e51d81a70eea2ac455b829f00322abc03280cb0d3e0a4c0fb8195139d032e0d38775154a032c34840e7847e002a065cab1156e0d341e0829f0d8a019419d80a680eb032c4c780bd03e601d46028aa480eb02f4065898f00322abc032896901ce2ac403a8b5b0546273c51d831d07f9039e00c82e081ab006455786cd185e019419d86911486098a065c0171475007e00f841e81530064009406580ca00640098acd015102b610e800e815301944e78a09072e07fa032ca09003201941708ab080cb006455780bd015a2adc51d82a70732073c03281a7069a0a7c05481cd0d8a2a945118b9b04c502f600c8acd155d02b651d838f00320b5417087ed15620a9c1cc898f039e069c0548aa505660a3402188f1144621dc0c58d8301ae003a054c019155e03543bc40a187ba16b40728252812b08ec198408b81fe08bc135407f8f1e27d2035c7490f220b0c31e400f801e1de42bd856f015a25b2007c999003226ac3f68999003226ac05e80a103e6266406889af073226540458991003226ac3d2879300fe02543dd83190812003c06582e6801f02a400c89ab0116264405089990732265406889af0f2602543dd83190f4a102400781cd00fe07cc065806a801f065400740cb82de30144bd4095815202844cc80d1135e1e4c0f987b9012a0b043ea87d1064a031e18481e8812b02a406383710129031e050899901a226bc3c980a90f721b140f98775003226ac0458991063a0e644ca80c7133e1bcc25589a7064212240f881e9010a09d43e940c78f721b14050899901a226bc00c89ab0116264418e8399132a04fc4d3848904c502a6050899901a226bc0f987750f261e941cc89950702022c4c8801913562e543de83190812397411f89a7068e098a03fc99901a226bc3c987a507820f3c5ca87bd047e01fa050c96d0142266400b89a1019602a41e08cbf1a9a0d32054c96d0152266400b89a101420e0406581a70eea19f4045899101ce269c4bd80c70f260cac14f84010d8a0acc203861706fe2e6c6f882c5132e) (ReplayFast.packedGroup 6 0x3440328b670fda03440328007004e00bc00c81b2805f0e44068806500b2001c0138017013600bc02182b2804707841c880d100ca0164003802706261e4c00b809b0256001400780b90fda2b0444a842b07da331c011839f06e21efc3de8e8f0fa616e435b800a80470e440688065000e009c02c8313002e026c00c83ed017221cc568880510da23cc028803b01ae089c032807115420acc39c856f060234043408bd90e0a0a2436b86cb0cbe35640a1863d06ea095407e8dc7035e05541a08cdc800f013c3f5804f000e0e44068806500b209cc00b809b02560a541ce802b0046003c05f821d034e1dd4032802103ce11d419040238256005c04d80d100ca0e4402c82730056008c029402b8f3a00aa029c007002e02fc04d402382ee04ac1c880d100ca0164139801701360a541ce80190fd21264354879b0042077c0238099004603fc209834b1cae04cc35f84f701b1008e0ea80d7072203440328059000a0cf43c38c1d10da21d4560888310862254492802300a601546b2859f062d01562d781c480a70fcc0974023861e0fc42154007802e026c038800700460cf43c387e900a621b402a80190a4a1394180891280ab005c201809a80a71fac01180070722005c04d8bf901ae003c10e821480a300644b0402381fe001c1c880d100ca01641398017013604ac3f580650f3e069c14a85290a4a014c1ce821d04ce1d8427b841303be395c152800a800f1fac0688017013600641c8806500b209cc09581a7052a1dd41ce802301fe1e7c2098e5703be057467c8e771b4609e413081bd000e05aa011c0d100ca005c04d81a70eea19f400c87e9007603341c8805904e6001460e887510e6210c5688cc705460c04550851b1a02053c31e86d30d9213942908595043a003c0ea8181030a056c01180fc809f0e44068806500b209cc00b809b025600144b28a5500322ab418e804f15461fb41178685034e0a541ce805500c203345f8887510e620145688dd30516356469280510566185c714825904aa18f436784451b8e03f444d834109e20dec081815f104101861c880d100ca0164117831d002e026c09580050a52266c292821d03be1d8427b84f3001e049c06b81d517e221cc5608805112a374c613842a80ab034400c8aad0722019402c804f15461fb400b809b034e1a14029843d02560e44068806500b209cc00b809b052a0e740d38775045e001415980bf08ea185c010863d11e221dc5f880d7001e079c03c404f802e331c04d404985820192013c017013604ac3c98009801203446db80d100ca00242dc802701fe07345ca40278d8a009c1c880d100ca01641398009000a0cf405380d100ca34f43f6802b834e0a54200839c804f00a43f6801480130024005820f0b961eea004c02b0012003c002823f01a2019414f81db0fda1eec2ca80150722016400c8055151e00542a98273001e035c01d80ff067a1aa4280811f0566331c18080490a360af402d808b14860d5c43a84a1009e014441b88e3004d0156139801501ae00ec07f833d0d521e942ae87750cfa0acc66383010092146c02d808b148621d425088430db2060447e815b071901260408aa080770064528402b839a00ac070800a8057172c19840098012087a002c005027d002617580e6800b002400283d1001e0f4c1e183cf078209943de823f041e002c2de8b94801300141e183cf078203fc3cc8009047e1ef2004c13f079e0f0c1e8800f000a03fc074800900c200ac46980f7011a36d2015c00507822e52002c3d300322ab40c783d1001e001400483cf00c22ecc1e0802b055a01ec0b3804701a202f45cf812280570f4c00c83d10076003c704802a8077063c1e8800f000a00241e983cf062a00ec08c8a0680770f3c1e8800f031e01841e9848f09320b4c486807704860f04002800905de059c02a8c9b00fa00ec04482bb155a0c541f683630676108413782ed009101f60c783c1043608bc0868130809308b413882ca80770f4400783cf031e00140048315010a036a002c3d1001e0f3c0c7806107a60f04052850101da01244868077021600144df82430076024404381670ae20ed40cc80851dc500ee1e7818f07a6029428083d1000a26fc121800f043a0f0403080ed0092243403b807d00aa0aec7044005879e0f44007818f00c20f4c1e080a501da01244868077019e06840db80f5015602cc058800500aa0412002c06101da0124486810b00ee01f412183b3075e297c0758005007504161e8800f079e063c03083d3078202940768049121a033c07a8077034206dc03e82bb021e2ab207ac061014a03b4024890d00ee068406781b7008e03d46d58104821f0f4c1e8800f079e063c03080a501da0f04024890d019e1fb40f740f5814a07e40d3404986a60122076c0f501da2432075c1fd062a135204ec183013a0602020c0eb07de0102084c7ed002503ae00c809b002e1fb400980eb1315010607f8019079e026c0688065002e0fb43f68e091316010404d80170032262c009833b05ee04245478aa10ace00c4179404180121e7c1f18b06807f00fc02082a1127903161f78366817705a4007409b81360314069409b80322a0c3f680bb00322a0c0948a7f1cb223c443b83b113f608d40bf867f0da205c451e812d022a0e9462e89811382043c04d4129818a0a8a04dc00f0136))) (q (q (ReplayFast.packedGroup 6 0x3a3c11f835a812f28cc003898703e603040688ab704020a7c11f820f0c0a02dc024809382820c92046c00f1466034455b809281133afc12f40878102022404340658102023403240938f7a1efc747823f012e1812043c0bb01560ee203dc2f1013e046a03cc01901f5019607c83b680b702e402cc0b30f7d011656088eb192d00e604380a4805b03bc032402589e60c140778544802308bc5d08d0e801b004400682b3005d007603a80ad0a51004600e80111465007600e8a39001a00bc01680250d4e0772012c02d003a28e43ed802d003a28e436689b71a0223c443b822f0cfe0094006802f003207743f3877900720e045788a43040a0d844f8836b067223b450580cd010a25dc2ca8081014a035c294814508ea0edc1df80b1064100d627980c4803b003401781b1006a26dc006802f003a0aca01bc0b90f7d00d60068179005d0096006856f005d007630b802d0cfe00340178273045e082c00e85731d8627c419d8347006a011409087e1156e1ef41e0814b0e4e290a00ec00d005e25dc012856f00390096006802f04e6082c1178617005a19fc00c81a70402011472c802511e221dc01b4045801a00bc10081a7006a032c09083c10f761d646f8401d92ee00340178273041608bc30b802d0cfe030c3f08ab7006a04843dd8045003900d6006802f0b7213d448f83c11be1007601687e1156e00340178273041608bc03886170cfe28944a287bb07ee1ef42ca80b91676282c04583c103ae1aa419e886d10ea21cc02d8a4311e6210c40286cf0e5a1c9c32f81811a76006e12a815680230034663802e801b00b40068a33019e0034519869d00690036006897704960044016870100b200344bb801d136e006c478887715e233ac4f8401b80b200344bb801d136e00b44a28d0107f2282c2bd8ec313e2096c00d8edb01261c141f68ab701490166008801d136e00b41e0805900f234045dc86c51472085c3de407980b200344bb857b003a26dc016868500f10046006897703e600744db802d0d0a004451c8059177201e647388f115b621dc42d8ec3128a27c4708833b1b3e01f202cc00d02c500460068977003a26dc01680c1074a0e044f882a3067608bc342834704b6032c1e0800f0296290c072872918d9003600e89b7045e00b43428071144a251409580df072601ec36286cd0d9e28e41fc800d14160cf41ae886d10ea23cc5768011025a0a8c3bc8617073a08c402c8ab701a61eec2c88a2e80b323cc0cb805900f1034e0778ab7014e01941b9870505061522008c01d136e08bc06f839300f600b43668a3907f2282c19e835d10ea2bb4436824f001a1b443628685144a25142aa8d211a3200441ff86351152034c06c87271a0d036606f840d1aea003c06d40d38532118451785dd081a2adc00787bc80f700744db839301be08bc016868500e228940698a39001a3404623864104420a8c14c87510e9e110c2aa8a2f06ba21b443a824f15da01ec2fa8d74801b0e4c06f88f111de21dc576835d006e0cf450581ab0b2a2f842aa80cb001a02f2069c01d136e0e4c06f822f005a1f9c09680d901c228bc069835d10e62b44680835481a700b419e833b1416034c4f840e1803a26dc016839301be08bc3428a25128a154468c8443087e039a06cc01d136e00b41c980df045e28944a280d9088610fc0708a2f01cf039c1ae83610ea2311c4778aed0f5e35d2073c55101be08bc342807110da21d4439824f15da2b440df8d01188e0e8409a83f481c3036421e801d136e00b43f3812d0726037c117868501c23404623826304fa18543a8847f049a0d740268c5481c304ac00e839d136e00b411787e70f4a0e4c06f88f110ee0d840c780d38fb6034a06cc01d136e00b4342822f0726037c68788f111de21dc576835d06c21d4c3d7851281a703bc0428081014d007606c815101b21a9c0698a3316b6348c6688977171227c451780df02ea2ff4660801d046a0f046ba80db8b2a247a06cc6a702c1034e016869f006a033e51c87e701a503160778240817f05dc1b8400f847a003a05ec207001d01ce039800e8173173c00740b387c6003a058c189001d02ae0b3800e80cb1f4403240a78faa0192052c7d300c9028e3eb8064813f0b14032409984e20192048c71900c9023620a80648113105c032408788320192042c41300c9020e3cd806481031e7c032407d845e0b7203dc537020d01e63a783da804b061c0124031802e00c201bc007006d00e6168803880ef00140b7401d8aa20072030c3430189012e3b7804a80b31d9420240558146020a029c1f306d9013e1c48138808b001c0e04043800a067a020c019014500be04d8a2c80570e6c06040218032008470480d2804f0e0c19d807117b60102011c0070089008600380191aaa06d2005c0190211001e09580170722026c068806500b209cc003879300460a7c0108dbb0dc200ac0054021800e008c00c80d100ca005c04d8793053e009c0d9839100b209cc10686c5069a080418982270256069c14a8775073a19f40108873100a21941438bb104a20a7420381d3005e0dc471f8e76805f349c04f402182560e44068806500b209cc0118007002e026c14a839d034e1dd400c8793053e009c0d982011b0602e4066800f0a522dbc005802108ea0d3a011c0170136331c01180170136001c0c580ff0b9e) (ReplayFast.packedGroup 6 0x2b0442188950fda11e40c2842b0076014400a806700c601a412581ad00da21cc568880510da23cc03883d504560c4c30b868100620a2414384ef00360dd2001c00d011a00240018ab700021fb400a800f017201d402d87bb01fe1b1419b887315a215cc2948775087a0aaa007c08d0002003400487ed002a33ac00c8a05004e296c119400980060044017800d156e0024007838f000600bc55b8001011a1fb4064808b10da2b6c00c8ab7019203fc5738a05009e0aca007cab7001e00da008c00d000202343f680150af63b0c00c824b00aa2812003c7ed00010016003800c800701bc000c0290056023400089b7000600640098007007a25ba001c001136e02a4003896f03e6000c01782950fd2273455b8201053e08fc1078d290092024c4a04003800226dc003896f03e600140468071015224d44dc801d01ca00e44e68ab7074a384c4d98775159e0cec33e886d10ea21cc43b88f315da2b4400180ff1bd200440ec81d101aa185c55a83e9105e045c3aa807f0f220ea42d58bea8023001c4b783a5136603940028acf10da2b6c0388ab7000603fc0308ac1112a21cc5688875108623cc0f987750cfa0cec054893513722d94396831f0622098c30b8e29006618dc11b843f01ba206403f85950b3a01341d4804b1385000e0e6821307ee025418c823f1a5100060068023001a0e3c00b8003000200340468019000a01645568ab7053e00441d286c5062602cc5024017801a0c7404686850e4a000c000801d000a08bc00f8025156e0d3419a829f0d8a01144318011017e06cc5d8820d053a005c06680f318ce0824439880515a20a1c72c8251083a08640a34017800a0c7455b829f0d8a08bc342804510c6004416388950402080c294843d16de343c02b88f10d6e21dc052836107da05f2008cab7053e1b141018017047e083c07f8057067a078c21e8010804b2b9c503401f811a08bc03b4017810207341a64001801a0e3c001800d011a1fa4101812b003208bc5738775140a19f4021886d15b623cc0008a8f01de00d4012845d0202339c4a88269007d0006117804310e620144368adb00a20acc03e825b003e0002001c00d005e005c001802d002900fe1f680a2805b005c3f4833e800700341c7802f001a017402f800d003a0234038801900da01644368adb11e600b401f8002805b0bc4077811d19221514166845d0eb2185c055865c800703bc029808d05e2019455b802d014e0c240f48047000601ec237877480bf00bc04680190fd201ac058405d801a00bc046801d00be0172036c22f170d0176006801d011a006402c83a500320174502806b80aa0a8a02ec06d045e2e1c4398805063a0a1c568886d049e2b6c03585950b3a16ac02e8ab7054637443dd405d845e349418e803f09ce00140388a55140e0e84018833b0096229c02e838b08c20d9429c406b845e2e1c4398805063a0a1c5688d2510da2b6c01f84e710ea2bb442180e5000a038c5f58513085a01cc15186171a0200cc12c83f901fe0de46f281570f2201ac04e8111104101ce01f8065800a0194503406d800a254c1d289fd00cb00c4151405f805e00643f48a8f016203942d684e7045e2e1c43a8aed0a260f5c4398ad11582249402f884310da2b6c43b87e9007601c419d804b00ca02845778b41029a1e143c1894d05420e1c214811310823baa032c6350f4e1d52026cab701de00b419280c7014d007600e8e15074a384a01cc7e90151007600e8029801a008e01180070051008e011800c803b02340068039003a02a401ec1f3074a1dd44d983b104c500760068097000a023400c803901e2016401e802f015a01d4101801d195210f4026829f00b61b1407f833d002101361158aad009a1b440924059857a0a8a01ec313011a08ac00280f103e6019402c80ff044a21cc4028ad110920a2c143803d04a201b415183a500622812036c6d1010901960f98065062603c40468a55155a03ec02680b50da20c8419288f1122203fc11482c9013e012472c80850102297c023822d01320bfc3614065811a08ac00280f1017a023c03c8aad01061b44022886317620a7402688f11cb208b404c86c2809b0c4c115800510ee216c11983610516281c066804d00d900e604b8039016e273201cc0970032003401c809b005d00e604680c10d0a08bc18e80f100ca21cc402828704a20a2c01e884915a221b456d81f3010a1b140398321064a08a4164809f0092011c01c800f0f8500e652f80830122092405280390d860fb450383c5045901ce00280bd00e600c41d28a0680e7023c1168072810b1a1411786391a0218540398321064a132c077872f0e0a0222039c08f01320b2a032c22f1776019405d80fe80cb08bc002836115e22eec1ac80cd01fe0ce40328087008e01cc05780bd011e021450340c1955a02de55b80bd001e1efa059c489054502c61d28a04812f003400c809b005e0e9404b40ab8e0a00b204bc097186d026e0f980f1015a007419084750ee9025e04687e900aa092a042c08505610236519808d1546006417c408d811a28cc00c87ed1541016605e8ab700b102365198007130e0e94500808d0056318400c89c7154201de03b82a2811b28cc00c8aa10fda28cc0468007130e00ac1d289c71402025c04d834510da2b6c0558a1b009e0a8a055ca3301a22adc0e683f70426)) (q (ReplayFast.packedGroup 1 0x2c0004003800a0034004800300020e3c046800f005e1fb400a822b062600645738a05046621cc4028bd90495003e1ea81db062601b407285a510ea) (ReplayFast.packedGroup 0 0x1a008400080d1001900060008041000e0032000c003136e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313457 : (runProg 6 (evenMask 217) (s2313457,get4 s2313457 0) p2313457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h26 h58 h64 h90 h96 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313457 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z827 1),Z4044,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1564,Z2457⟩,⟨⟨(R u7 Z314 7),Z3579,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z986,Z4135,Z986,Z986⟩,(R u100 Z1869 100),Z2651⟩,⟨⟨Z493,Z3813,Z493,Z493⟩,(R u71 Z1169 71),Z2117,Z2804⟩,⟨⟨Z675,Z3951,Z675,Z675⟩,Z1394,(R u37 Z2285 37),Z3105⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z868,Z4063,Z868,Z868⟩,(R Z1604 u96 96),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z339 7),Z3639,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1028,Z4154,Z1028,Z1028⟩,(R u37 Z1911 37),(R u124 (R u100 Z2690 100) 124)⟩,⟨⟨Z535,Z3868,Z535,Z535⟩,Z1205,(R Z2164 u122 122),Z2857⟩,⟨⟨Z703,Z3971,Z703,Z703⟩,Z1468,Z2340,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3449,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z4087,Z903,Z903⟩,Z1730,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z421 65),Z3708,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1091,(R u37 (R u7 Z1974 7) 37),(R u101 Z2745 101)⟩,⟨⟨Z584,Z3907,Z584,Z584⟩,(R u57 (R u26 Z1245 26) 57),Z2214,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z745 71),Z3990,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1500,Z2367,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z188,Z3524,Z188,Z188⟩,⟨Z940,Z4116,Z940,Z940⟩,(R Z1788 u36 36),Z2617⟩,⟨⟨(R u26 Z457 26),Z3759,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1126,Z2057,Z2784⟩,⟨⟨Z615,Z3931,Z615,Z615⟩,(R (R u26 Z1314 26) u58 58),(R u124 Z2255 124),(R u121 Z2944 121)⟩,⟨⟨Z777,Z4009,Z777,Z777⟩,Z1535,Z2406,(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4049,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1569,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z321 71),Z3609,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z994,Z4140,Z994,Z994⟩,(R u101 Z1889 101),(R u124 Z2675 124)⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,(R u71 Z1175 71),Z2132,Z2811⟩,⟨⟨Z681,Z3955,Z681,Z681⟩,Z1399,(R u101 Z2310 101),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3401,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z876,(R Z4068 u96 96),Z876,Z876⟩,(R u64 Z1616 64),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z363 71),Z3645,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1049 u5 5),Z4160,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1933 101),Z2700⟩,⟨⟨Z545,Z3879,Z545,Z545⟩,Z1220,(R Z2169 u122 122),Z2863⟩,⟨⟨(R u7 Z713 7),Z3975,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1475,Z2346,(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3463,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z912 u90 90),Z4091,(R Z912 u90 90),(R Z912 u90 90)⟩,(R u100 Z1749 100),Z2586⟩,⟨⟨(R u65 Z431 65),Z3718,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1103,(R u101 (R u71 Z2000 71) 101),Z2758⟩,⟨⟨Z594,Z3914,Z594,Z594⟩,(R u57 Z1253 57),(R Z2221 u123 123),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z751 71),Z3994,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u26 Z1505 26),Z2371,(R u64 Z3220 64)⟩⟩,⟨⟨⟨Z267,Z3546,Z267,Z267⟩,⟨Z948,Z4121,Z948,Z948⟩,(R u100 Z1846 100),Z2626⟩,⟨⟨Z467,Z3776,Z467,Z467⟩,(R u7 Z1132 7),(R u57 Z2070 57),Z2791⟩,⟨⟨Z629,Z3937,Z629,Z629⟩,Z1364,(R u100 Z2260 100),(R u57 Z3012 57)⟩,⟨⟨Z791,Z4013,Z791,Z791⟩,(R (R Z1549 u90 90) u96 96),Z2420,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4054,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1591,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3614,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1007,Z4145,Z1007,Z1007⟩,(R u101 Z1895 101),Z2680⟩,⟨⟨Z506,Z3832,Z506,Z506⟩,Z1191,(R Z2141 u58 58),Z2834⟩,⟨⟨Z690,Z3960,Z690,Z690⟩,(R u26 Z1406 26),(R u101 Z2320 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z880,(R Z4072 u96 96),Z880,Z880⟩,(R u37 (R u1 Z1677 1) 37),Z2541⟩,⟨⟨(R u71 Z368 71),Z3665,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1058,Z4167,Z1058,Z1058⟩,(R u101 Z1938 101),(R u37 Z2719 37)⟩,⟨⟨Z564,Z3896,Z564,Z564⟩,(R Z1229 u96 96),Z2192,Z2886⟩,⟨⟨(R u7 Z723 7),Z3980,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1489,Z2353,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z158,Z3501,Z158,Z158⟩,⟨Z917,Z4095,Z917,Z917⟩,(R u100 Z1753 100),(R Z2592 u122 122)⟩,⟨⟨(R u26 Z446 26),Z3726,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1112,(R u100 Z2049 100),Z2766⟩,⟨⟨Z599,Z3922,Z599,Z599⟩,(R u121 Z1279 121),Z2227,(R u57 Z2927 57)⟩,⟨⟨Z761,Z4000,Z761,Z761⟩,(R u26 Z1512 26),Z2375,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z285,Z3566,Z285,Z285⟩,⟨Z966,Z4125,Z966,Z966⟩,(R u100 Z1852 100),Z2639⟩,⟨⟨Z479,Z3783,Z479,Z479⟩,(R u7 Z1141 7),(R u57 Z2083 57),Z2795⟩,⟨⟨(R Z646 u69 69),Z3941,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1372,(R u100 Z2264 100),(R Z3024 u60 60)⟩,⟨⟨Z802,(R Z4035 u96 96),Z802,Z802⟩,Z1555,Z2434,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z4058,Z859,Z859⟩,Z1597,(R u57 Z2493 57)⟩,⟨⟨Z334,Z3620,Z334,Z334⟩,⟨Z1021,Z4149,Z1021,Z1021⟩,(R u101 Z1901 101),(R u100 Z2685 100)⟩,⟨⟨Z519,Z3850,Z519,Z519⟩,Z1197,Z2150,Z2847⟩,⟨⟨Z699,(R Z3965 u96 96),Z699,Z699⟩,(R u124 Z1430 124),Z2333,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z891,(R Z4077 u96 96),Z891,Z891⟩,(R u101 (R u65 Z1703 65) 101),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z398 1),Z3690,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1075 u69 69),Z1957,(R u101 Z2732 101)⟩,⟨⟨Z571,Z3901,Z571,Z571⟩,Z1235,Z2196,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z736 71),Z3985,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1496,Z2361,Z3204⟩⟩,⟨⟨⟨Z179,Z3512,Z179,Z179⟩,⟨Z924,Z4101,Z924,Z924⟩,Z1758,Z2604⟩,⟨⟨Z453,Z3752,Z453,Z453⟩,Z1121,Z2053,Z2777⟩,⟨⟨Z606,Z3926,Z606,Z606⟩,(R (R u26 Z1310 26) u58 58),(R (R Z2248 u36 36) u60 60),(R u121 Z2940 121)⟩,⟨⟨Z772,Z4004,Z772,Z772⟩,(R u26 Z1517 26),Z2382,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z291,Z3572,Z291,Z291⟩,⟨Z976,Z4131,Z976,Z976⟩,(R u100 Z1865 100),(R Z2645 u123 123)⟩,⟨⟨(R Z489 u90 90),Z3792,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1161 71),(R u121 Z2102 121),Z2799⟩,⟨⟨Z653,Z3946,Z653,Z653⟩,(R Z1390 u123 123),(R u124 Z2268 124),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z809 u96 96),Z4040,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1559,(R u64 Z2443 64),Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z830 1),Z4045,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1565,Z2462⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3589,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z989,Z4136,Z989,Z989⟩,(R u100 Z1870 100),Z2654⟩,⟨⟨Z494,Z3816,Z494,Z494⟩,(R u71 Z1171 71),Z2119,Z2805⟩,⟨⟨Z677,Z3952,Z677,Z677⟩,(R u26 Z1395 26),(R u37 Z2291 37),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3386,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z869 26),Z4064,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1608,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z340 7),Z3641,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,Z4156,Z1032,Z1032⟩,(R u37 Z1912 37),(R u124 Z2691 124)⟩,⟨⟨Z538,Z3875,Z538,Z538⟩,Z1209,(R Z2166 u122 122),Z2858⟩,⟨⟨Z704,Z3972,Z704,Z704⟩,Z1469,Z2341,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3456,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z906,Z4088,Z906,Z906⟩,Z1732,Z2573⟩,⟨⟨(R u65 Z422 65),Z3713,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1098,(R u101 (R u71 Z1988 71) 101),Z2748⟩,⟨⟨Z586,Z3908,Z586,Z586⟩,(R u57 Z1248 57),(R Z2217 u123 123),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z746 71),Z3991,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u26 Z1501 26),Z2368,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z261,Z3530,Z261,Z261⟩,⟨Z943,Z4117,Z943,Z943⟩,(R u100 Z1799 100),Z2618⟩,⟨⟨Z458,Z3762,Z458,Z458⟩,Z1127,Z2061,Z2786⟩,⟨⟨(R Z621 u5 5),Z3932,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,Z2256,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z780,Z4010,Z780,Z780⟩,Z1536,Z2411,(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4050 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1577,Z2483⟩,⟨⟨(R u71 Z322 71),Z3610,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z996,Z4141,Z996,Z996⟩,(R u101 Z1890 101),(R u100 Z2676 100)⟩,⟨⟨Z500,Z3824,Z500,Z500⟩,Z1182,Z2135,Z2813⟩,⟨⟨Z682,Z3956,Z682,Z682⟩,Z1400,(R u101 Z2311 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,(R Z4069 u96 96),Z877,Z877⟩,Z1627,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z365 71),Z3651,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,Z4161,Z1051,Z1051⟩,(R u101 Z1934 101),(R u37 Z2703 37)⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,Z1221,Z2170,(R u64 Z2870 64)⟩,⟨⟨(R u7 Z716 7),Z3976,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1479,Z2347,Z3167⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z914 u90 90),Z4092,(R Z914 u90 90),(R Z914 u90 90)⟩,(R u100 Z1750 100),(R Z2588 u122 122)⟩,⟨⟨Z436,Z3721,Z436,Z436⟩,Z1107,Z2011,Z2760⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,(R u121 Z1274 121),(R Z2222 u123 123),(R u57 Z2924 57)⟩,⟨⟨Z754,Z3995,Z754,Z754⟩,(R u26 Z1506 26),Z2372,Z3237⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3547,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z958,Z4122,Z958,Z958⟩,(R u100 Z1847 100),Z2627⟩,⟨⟨Z470,Z3778,Z470,Z470⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z2792⟩,⟨⟨Z631,Z3938,Z631,Z631⟩,Z1365,(R u124 Z2261 124),(R u57 Z3013 57)⟩,⟨⟨Z795,Z4015,Z795,Z795⟩,(R (R Z1552 u90 90) u96 96),Z2424,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4055,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1592,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z331 71),Z3615,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1011,Z4146,Z1011,Z1011⟩,(R u101 Z1896 101),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z509,Z3833,Z509,Z509⟩,Z1193,(R Z2142 u58 58),Z2837⟩,⟨⟨Z693,Z3961,Z693,Z693⟩,(R u26 Z1408 26),Z2325,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z881 26),(R Z4073 u96 96),(R u26 Z881 26),(R u26 Z881 26)⟩,(R u37 (R u1 Z1678 1) 37),Z2544⟩,⟨⟨(R u71 Z369 71),Z3666,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1070 u69 69),(R u101 Z1939 101),(R u37 Z2720 37)⟩,⟨⟨Z567,Z3898,Z567,Z567⟩,(R Z1230 u96 96),Z2193,Z2888⟩,⟨⟨(R u7 Z725 7),Z3982,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1490,Z2356,Z3192⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3505,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z919,Z4096,Z919,Z919⟩,(R u100 Z1754 100),(R Z2593 u122 122)⟩,⟨⟨(R u26 Z450 26),Z3732,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1113,(R u100 Z2050 100),Z2770⟩,⟨⟨Z602,Z3923,Z602,Z602⟩,(R u121 Z1280 121),Z2230,(R u57 Z2928 57)⟩,⟨⟨Z764,Z4001,Z764,Z764⟩,(R u26 Z1513 26),Z2376,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨Z287,Z3568,Z287,Z287⟩,⟨Z970,Z4128,Z970,Z970⟩,(R u100 Z1855 100),(R Z2641 u123 123)⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,(R u7 Z1143 7),(R u121 Z2093 121),Z2796⟩,⟨⟨(R Z647 u69 69),Z3943,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1373,(R u124 Z2265 124),(R u124 Z3098 124)⟩,⟨⟨(R Z805 u96 96),Z4036,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1556,Z2435,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4059,Z864,Z864⟩,Z1598,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z335 7),Z3632,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,(R u101 (R Z1904 u69 69) 101),Z2686⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,Z1199,Z2152,Z2850⟩,⟨⟨Z700,Z3967,Z700,Z700⟩,(R u124 Z1440 124),Z2335,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z87,Z3443,Z87,Z87⟩,⟨Z894,(R Z4078 u96 96),Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),Z2564⟩,⟨⟨Z410,Z3691,Z410,Z410⟩,Z1076,(R u37 (R u7 Z1962 7) 37),(R u101 Z2736 101)⟩,⟨⟨Z572,Z3902,Z572,Z572⟩,(R u57 (R u26 Z1239 26) 57),Z2201,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z739 71),Z3986,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1497,Z2362,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3515,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z926,Z4102,Z926,Z926⟩,Z1763,Z2610⟩,⟨⟨(R u26 Z454 26),Z3753,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1123,(R u100 Z2054 100),Z2780⟩,⟨⟨Z609,Z3928,Z609,Z609⟩,(R (R u26 Z1311 26) u58 58),Z2250,(R u121 Z2941 121)⟩,⟨⟨Z774,Z4006,Z774,Z774⟩,(R u26 Z1518 26),Z2383,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z293,Z3574,Z293,Z293⟩,⟨Z979,Z4132,Z979,Z979⟩,(R u100 Z1866 100),(R Z2646 u123 123)⟩,⟨⟨(R Z490 u90 90),Z3801,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1163 71),(R u121 Z2106 121),Z2800⟩,⟨⟨Z654,Z3947,Z654,Z654⟩,(R Z1391 u123 123),(R u124 (R u100 Z2269 100) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R Z810 u96 96),Z4041,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1560,(R u64 Z2445 64),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z833,Z4046,Z833,Z833⟩,Z1566,Z2463⟩,⟨⟨(R u71 Z319 71),Z3591,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z991,Z4138,Z991,Z991⟩,(R u37 Z1885 37),Z2660⟩,⟨⟨Z496,Z3818,Z496,Z496⟩,(R u71 Z1172 71),Z2126,Z2806⟩,⟨⟨Z678,Z3953,Z678,Z678⟩,(R u26 Z1396 26),(R u37 Z2294 37),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z873 26),(R Z4065 u96 96),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u64 Z1610 64),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z341 7),Z3642,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1041,Z4157,Z1041,Z1041⟩,(R u37 Z1915 37),(R u100 Z2692 100)⟩,⟨⟨Z540,Z3876,Z540,Z540⟩,Z1212,(R Z2167 u122 122),Z2859⟩,⟨⟨(R u7 Z707 7),Z3973,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1470,Z2342,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3458,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4089,Z909,Z909⟩,(R Z1734 u36 36),Z2579⟩,⟨⟨(R u65 Z424 65),Z3715,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1100,(R u101 (R u71 Z1997 71) 101),Z2753⟩,⟨⟨Z588,(R Z3909 u96 96),Z588,Z588⟩,(R u57 Z1250 57),(R Z2219 u123 123),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z748 71),Z3992,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1502,Z2369,Z3211⟩⟩,⟨⟨⟨Z263,Z3531,Z263,Z263⟩,⟨Z945,Z4118,Z945,Z945⟩,Z1817,Z2620⟩,⟨⟨(R u26 Z459 26),Z3763,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1128,Z2064,Z2788⟩,⟨⟨(R Z625 u5 5),Z3935,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1358,(R u124 (R u100 Z2257 100) 124),(R u57 Z3010 57)⟩,⟨⟨Z785,Z4011,Z785,Z785⟩,Z1546,Z2414,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4051,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1579,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z327 71),Z3611,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1000,Z4142,Z1000,Z1000⟩,(R u101 Z1891 101),(R u124 Z2678 124)⟩,⟨⟨Z503,Z3829,Z503,Z503⟩,Z1184,(R Z2138 u58 58),Z2830⟩,⟨⟨Z684,Z3958,Z684,Z684⟩,Z1402,(R u101 Z2313 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z878 26),(R Z4070 u96 96),(R u26 Z878 26),(R u26 Z878 26)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z366 71),Z3661,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1053,Z4163,Z1053,Z1053⟩,(R u101 Z1936 101),(R u37 Z2710 37)⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,Z1224,Z2183,(R u64 Z2874 64)⟩,⟨⟨(R u7 Z719 7),Z3978,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1485,Z2348,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z141,Z3477,Z141,Z141⟩,⟨(R Z915 u90 90),Z4093,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u100 Z1751 100),(R Z2589 u122 122)⟩,⟨⟨Z440,Z3722,Z440,Z440⟩,Z1109,(R Z2034 u36 36),Z2764⟩,⟨⟨Z597,Z3920,Z597,Z597⟩,(R u121 Z1276 121),Z2223,(R u57 Z2925 57)⟩,⟨⟨Z758,Z3997,Z758,Z758⟩,(R u26 Z1507 26),Z2373,Z3251⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3563,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z961,Z4123,Z961,Z961⟩,(R u100 Z1849 100),Z2633⟩,⟨⟨Z473,Z3780,Z473,Z473⟩,(R u7 Z1137 7),(R u57 Z2076 57),Z2793⟩,⟨⟨Z635,Z3939,Z635,Z635⟩,Z1366,Z2262,(R u57 Z3014 57)⟩,⟨⟨Z797,Z4016,Z797,Z797⟩,Z1553,Z2427,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),Z4056,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1594,Z2488⟩,⟨⟨(R u71 Z332 71),Z3616,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1019,Z4147,Z1019,Z1019⟩,(R u101 Z1898 101),(R u124 Z2682 124)⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,Z1194,(R Z2143 u58 58),Z2841⟩,⟨⟨Z694,Z3963,Z694,Z694⟩,Z1411,Z2329,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z882 26),(R Z4074 u96 96),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u101 (R u65 Z1692 65) 101),Z2547⟩,⟨⟨(R u71 Z370 71),Z3668,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),(R u101 Z1940 101),Z2722⟩,⟨⟨Z569,Z3899,Z569,Z569⟩,(R Z1233 u96 96),Z2194,Z2889⟩,⟨⟨Z728,Z3983,Z728,Z728⟩,Z1494,Z2358,Z3193⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3508,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z921,Z4099,Z921,Z921⟩,Z1755,Z2594⟩,⟨⟨Z451,Z3746,Z451,Z451⟩,Z1115,Z2051,Z2771⟩,⟨⟨Z603,Z3924,Z603,Z603⟩,(R Z1282 u90 90),Z2236,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z770,(R Z4002 u96 96),Z770,Z770⟩,Z1514,Z2377,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨Z289,Z3569,Z289,Z289⟩,⟨Z973,Z4129,Z973,Z973⟩,(R u100 Z1856 100),(R Z2642 u123 123)⟩,⟨⟨Z484,Z3786,Z484,Z484⟩,(R u7 Z1146 7),(R u121 Z2096 121),Z2797⟩,⟨⟨(R Z651 u69 69),Z3944,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1375,(R u124 (R u100 Z2266 100) 124),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z807 u96 96),Z4037,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1557,(R u64 Z2438 64),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z865,Z4060,Z865,Z865⟩,(R Z1600 u96 96),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z336 7),Z3633,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,Z4152,Z1023,Z1023⟩,Z1905,(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨Z529,Z3861,Z529,Z529⟩,Z1200,Z2154,Z2855⟩,⟨⟨Z701,Z3969,Z701,Z701⟩,(R (R Z1441 u90 90) u96 96),Z2336,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z4085,Z897,Z897⟩,Z1712,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3692,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1077,(R u37 (R u7 Z1971 7) 37),(R u101 Z2738 101)⟩,⟨⟨Z576,Z3905,Z576,Z576⟩,(R u57 (R u26 Z1242 26) 57),Z2203,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z740 71),Z3988,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1498,Z2365,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3519,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z932,Z4114,Z932,Z932⟩,Z1765,Z2615⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,Z1124,(R u100 Z2055 100),Z2781⟩,⟨⟨Z611,Z3929,Z611,Z611⟩,(R (R u26 Z1312 26) u58 58),(R u124 Z2252 124),(R u121 Z2942 121)⟩,⟨⟨Z775,Z4007,Z775,Z775⟩,(R u26 Z1519 26),Z2388,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3577,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z980,Z4133,Z980,Z980⟩,(R u100 Z1867 100),Z2647⟩,⟨⟨(R Z491 u90 90),Z3810,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1165 71),(R u121 Z2109 121),Z2801⟩,⟨⟨Z663,Z3949,Z663,Z663⟩,(R Z1392 u123 123),Z2276,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z811,Z4042,Z811,Z811⟩,Z1562,(R u64 Z2451 64),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4048,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1568,Z2472⟩,⟨⟨(R u71 Z320 71),Z3608,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z992,Z4139,Z992,Z992⟩,(R u37 (R Z1888 u5 5) 37),Z2674⟩,⟨⟨Z497,Z3821,Z497,Z497⟩,(R u71 Z1174 71),Z2128,Z2807⟩,⟨⟨Z679,Z3954,Z679,Z679⟩,(R u26 Z1397 26),(R u101 Z2304 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z875 26),(R Z4066 u96 96),(R u26 Z875 26),(R u26 Z875 26)⟩,(R u64 Z1615 64),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z362 71),Z3644,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1046 u5 5),Z4158,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1932 101),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z541,Z3877,Z541,Z541⟩,Z1215,(R Z2168 u122 122),(R u64 Z2861 64)⟩,⟨⟨(R u7 Z710 7),Z3974,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1474,Z2345,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3462,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z911 u90 90),Z4090,(R Z911 u90 90),(R Z911 u90 90)⟩,(R Z1735 u36 36),Z2580⟩,⟨⟨(R u65 Z430 65),Z3716,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1102,(R u101 (R u71 Z1999 71) 101),Z2754⟩,⟨⟨Z589,(R Z3910 u96 96),Z589,Z589⟩,(R u57 Z1251 57),(R Z2220 u123 123),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z749 71),Z3993,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1503,Z2370,(R u64 Z3215 64)⟩⟩,⟨⟨⟨Z264,Z3534,Z264,Z264⟩,⟨Z947,Z4120,Z947,Z947⟩,(R u100 Z1845 100),Z2624⟩,⟨⟨(R u26 Z460 26),Z3775,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1129,(R u57 Z2067 57),Z2790⟩,⟨⟨Z628,Z3936,Z628,Z628⟩,Z1363,(R u124 Z2259 124),(R u57 Z3011 57)⟩,⟨⟨Z788,Z4012,Z788,Z788⟩,(R (R Z1547 u90 90) u96 96),Z2418,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4052,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1590,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z328 71),Z3613,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1001,Z4143,Z1001,Z1001⟩,(R u101 Z1892 101),(R u100 Z2679 100)⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,Z1187,(R Z2140 u58 58),Z2833⟩,⟨⟨Z685,Z3959,Z685,Z685⟩,(R u26 Z1405 26),(R u101 Z2317 101),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3425,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z879 26),(R Z4071 u96 96),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u37 (R u1 Z1672 1) 37),Z2537⟩,⟨⟨(R u71 Z367 71),Z3663,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1054,Z4164,Z1054,Z1054⟩,(R u101 Z1937 101),(R u37 Z2716 37)⟩,⟨⟨Z559,Z3895,Z559,Z559⟩,Z1227,Z2191,Z2882⟩,⟨⟨(R u7 Z722 7),Z3979,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1487,Z2349,(R u64 Z3174 64)⟩⟩,⟨⟨⟨Z155,Z3483,Z155,Z155⟩,⟨(R Z916 u90 90),Z4094,(R Z916 u90 90),(R Z916 u90 90)⟩,(R u100 Z1752 100),(R Z2591 u122 122)⟩,⟨⟨(R u26 Z443 26),Z3724,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1111,(R u100 Z2048 100),Z2765⟩,⟨⟨Z598,Z3921,Z598,Z598⟩,(R u121 Z1277 121),Z2224,(R u57 Z2926 57)⟩,⟨⟨Z759,Z3998,Z759,Z759⟩,(R u26 Z1511 26),Z2374,Z3257⟩⟩,⟨⟨⟨Z284,Z3564,Z284,Z284⟩,⟨Z964,Z4124,Z964,Z964⟩,(R u100 Z1850 100),Z2636⟩,⟨⟨Z477,Z3782,Z477,Z477⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z2794⟩,⟨⟨Z638,Z3940,Z638,Z638⟩,Z1368,(R u124 (R u100 Z2263 100) 124),(R u57 Z3015 57)⟩,⟨⟨Z799,Z4034,Z799,Z799⟩,Z1554,Z2430,Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨(R u65 Z856 65),Z4057,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1595,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3619,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1020,Z4148,Z1020,Z1020⟩,(R u101 Z1899 101),(R u124 Z2684 124)⟩,⟨⟨Z515,Z3841,Z515,Z515⟩,Z1195,Z2148,Z2843⟩,⟨⟨Z697,Z3964,Z697,Z697⟩,(R u124 Z1429 124),Z2330,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z884 26),(R Z4075 u96 96),(R u26 Z884 26),(R u26 Z884 26)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2562 u58 58)⟩,⟨⟨Z386,Z3670,Z386,Z386⟩,(R Z1073 u69 69),(R u101 Z1941 101),(R u101 Z2729 101)⟩,⟨⟨Z570,Z3900,Z570,Z570⟩,(R Z1234 u96 96),Z2195,Z2897⟩,⟨⟨(R u71 Z733 71),(R Z3984 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1495,Z2359,Z3194⟩⟩,⟨⟨⟨Z178,Z3509,Z178,Z178⟩,⟨Z922,Z4100,Z922,Z922⟩,Z1756,Z2601⟩,⟨⟨(R u26 Z452 26),Z3749,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1120,Z2052,Z2772⟩,⟨⟨Z605,Z3925,Z605,Z605⟩,(R u26 Z1309 26),(R (R Z2244 u36 36) u60 60),(R u121 Z2939 121)⟩,⟨⟨Z771,Z4003,Z771,Z771⟩,Z1516,Z2380,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z290,Z3570,Z290,Z290⟩,⟨Z974,Z4130,Z974,Z974⟩,(R u100 Z1860 100),(R Z2644 u123 123)⟩,⟨⟨(R Z487 u90 90),Z3789,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1149 7),(R u121 Z2100 121),Z2798⟩,⟨⟨Z652,(R Z3945 u96 96),Z652,Z652⟩,(R Z1389 u123 123),(R u100 Z2267 100),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z808 u96 96),Z4039,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1558,Z2439,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z866 26),Z4061,(R u26 Z866 26),(R u26 Z866 26)⟩,(R Z1603 u96 96),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z338 7),Z3635,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1025,Z4153,Z1025,Z1025⟩,(R u37 Z1910 37),(R u124 Z2688 124)⟩,⟨⟨Z531,Z3866,Z531,Z531⟩,Z1202,Z2156,Z2856⟩,⟨⟨Z702,Z3970,Z702,Z702⟩,Z1447,Z2339,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z4086,Z902,Z902⟩,Z1729,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z418 65),Z3707,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1086,(R u37 (R u7 Z1973 7) 37),(R u101 Z2742 101)⟩,⟨⟨Z583,Z3906,Z583,Z583⟩,(R u57 (R u26 Z1244 26) 57),Z2207,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z742 71),Z3989,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1499,Z2366,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3521,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z935,Z4115,Z935,Z935⟩,(R Z1787 u36 36),Z2616⟩,⟨⟨(R u26 Z456 26),Z3757,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1125,(R u100 Z2056 100),Z2783⟩,⟨⟨Z612,Z3930,Z612,Z612⟩,(R (R u26 Z1313 26) u58 58),(R u100 Z2254 100),(R u121 Z2943 121)⟩,⟨⟨Z776,Z4008,Z776,Z776⟩,Z1534,Z2395,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3578,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z982,Z4134,Z982,Z982⟩,(R u100 Z1868 100),Z2648⟩,⟨⟨(R Z492 u90 90),Z3811,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1167 71),Z2112,Z2802⟩,⟨⟨Z673,Z3950,Z673,Z673⟩,(R Z1393 u123 123),(R u37 Z2278 37),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u1 Z817 1),Z4043,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1563,(R u64 Z2452 64),Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313457 ok2313457)
