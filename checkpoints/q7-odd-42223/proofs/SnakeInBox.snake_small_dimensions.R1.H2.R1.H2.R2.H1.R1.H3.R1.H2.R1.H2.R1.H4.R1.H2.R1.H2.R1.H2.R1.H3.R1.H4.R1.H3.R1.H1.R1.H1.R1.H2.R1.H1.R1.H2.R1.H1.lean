import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480438 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 7181475939)) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (lf 11208532105) (lf 48933166964805) (lf 8255299691)) (node (node (lf 46732801122309) (lf 10469507100) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 15101206673) (lf 1007667)) (node (node (lf 32437673631771) (lf 126456320278586) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925158) (lf 119311441764553) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (lf 12013838499) (lf 1144019321196232862) (lf 13134568226422340206628)) (node (node (lf 1302663) (lf 12080701492) (lf 1302663) (lf 1302663)) (lf 1044936280432214152) (lf 119310502109321) (lf 68726792233005)) (node (node (lf 117108525670533) (lf 11543248940) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 46734814781461) (lf 974903)) (node (node (lf 981886983952621714) (lf 13423370312) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665754) (lf 6376087579) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3244383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10773348923200854310916) (lf 55530505183301) (lf 56631493189671)) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (lf 26941055131685) (lf 1794243) (lf 139104127393965)) (node (node (lf 100615582834835) (lf 13087703092) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 103367511432038939215151174) (lf 8255135803)) (node (node (lf 846764701413228684) (lf 17047249022) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738222026805) (lf 105181121531399715726917660) (lf 3424537))) (node (node (node (lf 110510650499205) (lf 3539303) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 125907840311429) (lf 57731273498697)) (node (node (lf 7748434236364146507923) (lf 10201071640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6936768500368374268044) (lf 778319) (lf 16040927441)) (node (node (lf 10330573015638421454856) (lf 116560447045686) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 846777897163571348) (lf 53332287348809) (lf 140204243271902)) (node (node (lf 10671579287) (lf 15435874383) (lf 10671579287) (lf 10671579287)) (lf 68723570745373) (lf 9371954918371161129118) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 88521223381137) (lf 139653010145376) (lf 88521223381137) (lf 88521223381137)) (lf 34638576148527) (lf 7181459491)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 15637815463) (lf 99135754527527676485877828) (lf 15906726059)) (node (node (lf 99516071190675) (lf 10469629980) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 6107603027) (lf 13651140118577370775602)) (node (node (lf 87421711769747) (lf 1597504) (lf 87421711769747) (lf 87421711769747)) (lf 9076653868811560468630) (lf 119311441666201) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (lf 15235080355) (lf 4362575905) (lf 130307497681093)) (node (node (lf 1695919) (lf 12483354682) (lf 1695919) (lf 1695919)) (lf 58827831877675) (lf 8560262142083443769480) (lf 16980484331)) (node (node (lf 7822230218758660702340) (lf 11543371820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959873587) (lf 12544182333624451366932) (lf 17114783975)) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559979) (lf 122060489244826) (lf 3162383))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (lf 99517413499043) (lf 55531042086981) (lf 131407143526599)) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (lf 59926672416805) (lf 7315529805) (lf 16040943847)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136125460) (lf 122610110881943) (lf 8389369917)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 105785658228184424664121374) (lf 3244315))) (node (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (lf 10847144907794593103878) (lf 8412634141899923931268) (lf 128108608659657)) (node (node (lf 46730922074131) (lf 10201194520) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488437388) (lf 1827023) (lf 15906709681)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 48934106505241) (lf 1148553160883421374)) (node (node (lf 14966579351) (lf 17046683727) (lf 14966579351) (lf 14966579351)) (lf 103916399599773) (lf 106389051217826615441096736) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (node (lf 725166411895472272) (lf 138553901154406) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911309487) (lf 15772475619)) (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (lf 11879620745) (lf 99135754527527676485861384) (lf 1071986469458690218)) (node (node (lf 117110136283283) (lf 123155772080156) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 14430150867) (lf 1859795)) (node (node (lf 120407060603027) (lf 14227767360) (lf 120407060603027) (lf 120407060603027)) (lf 12416622745) (lf 123709622395033) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (lf 29140078338083) (lf 680003) (lf 1062977070778040516)) (node (node (lf 2214731785) (lf 13422362631) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 876623) (lf 16980484325)) (node (node (lf 47830433718291) (lf 123156845821996) (lf 47830433718291) (lf 47830433718291)) (lf 12282405043) (lf 118761551708356) (lf 16577781943)) (node (node (lf 103914654638235) (lf 15033983072) (lf 103914654638235) (lf 103914654638235)) (lf 105015911211163) (lf 51133398294557) (lf 3293455))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (lf 15369347237) (lf 117111747322053) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (lf 90673421238059478307651620) (lf 14027432133) (lf 16040911023)) (node (node (lf 6715326495144419672198) (lf 126455917625396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916265447603) (lf 9076798002144061571222) (lf 16980476092)) (node (node (lf 4228112407) (lf 138551887888456) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 123710025195679) (lf 3490079))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 12282355879) (lf 56630687899719) (lf 15638257865)) (node (node (lf 15944596496389) (lf 125354526933016) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 123709085556937) (lf 130857723101360)) (node (node (lf 119307280490633) (lf 13087752250) (lf 119307280490633) (lf 119307280490633)) (lf 11437512784544503578646) (lf 53332287332377) (lf 1040481)) (node (node (lf 35736342749213) (lf 125358553464916) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971885) (lf 123709958062288) (lf 3473719)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 2617548835) (lf 140200551866527) (lf 1876069)) (node (node (lf 9961593105864873607174) (lf 10469212167) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044936280432230564) (lf 114912455614601) (lf 68726792478765)) (node (node (lf 99516071190661) (lf 139648446742556) (lf 99516071190661) (lf 99516071190661)) (lf 1450157) (lf 14430134419) (lf 2023543)) (node (node (lf 120409073868947) (lf 15435874368) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 1008925627905540248) (lf 3522821))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 1728707) (lf 1062977070777794724)) (node (node (lf 9731940489) (lf 1695879) (lf 9731940489) (lf 9731940489)) (lf 1053937981860438178) (lf 1794253) (lf 16980484269)) (node (node (lf 47832446984211) (lf 139649520484396) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 118761551593620) (lf 206716105719896)) (node (node (lf 103914654638229) (lf 15436636262) (lf 103914654638229) (lf 103914654638229)) (lf 855787295844155546) (lf 53332555702301) (lf 3277077))) (node (node (node (lf 9739988966106397196292) (lf 3539301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 99517413499013) (lf 117111478853765) (lf 9076870068535266164902)) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 15906480269) (lf 9372022478413690945710)) (node (node (lf 13745439023113) (lf 13087719478) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447573) (lf 1777753) (lf 2089087)) (node (node (lf 10805829787) (lf 14362001487) (lf 10805829787) (lf 10805829787)) (lf 68723839311901) (lf 140202699612375) (lf 3211559))) (node (node (node (lf 9887797112474236461060) (lf 3252619) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 7896134315035445444742) (lf 1908937)) (node (node (lf 46730922074117) (lf 94568469331996) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 14027432081) (lf 974931)) (node (node (lf 7969822186296669536392) (lf 116560715481146) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841239) (lf 6510288969) (lf 1024065)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429913260) (lf 1013431976446263456) (lf 3391803))))) (node (node (node (node (node (lf 286727) (lf 3522881) (lf 286727) (lf 286727)) (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244527) (lf 6778806307)) (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (lf 15637733541) (lf 40136939708425) (lf 7449960491)) (node (node (lf 83418980732527781374738436) (lf 10469531676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 32437539397651) (lf 138550948364346) (lf 32437539397651) (lf 32437539397651)) (lf 9076653869361651925142) (lf 119311441764505) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (lf 15235063971) (lf 1144019320927797406) (lf 13134550210374361710628)) (node (node (lf 1433735) (lf 12214255623) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 8560262142083443769540) (lf 13429720636300764741676)) (node (node (lf 117110136348821) (lf 11543273516) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 51132995510293) (lf 7986798679)) (node (node (lf 1286173) (lf 647235) (lf 1286173) (lf 1286173)) (lf 94905178124558541550600218) (lf 14967070931) (lf 3227913))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (lf 11611185315) (lf 55531042054213) (lf 108203214782563847118798918)) (node (node (lf 11879456905) (lf 15033171975) (lf 11879456905) (lf 11879456905)) (lf 59926672416811) (lf 1925315) (lf 9298226494919463764140)) (node (node (lf 118207768879251) (lf 109963242962996) (lf 118207768879251) (lf 118207768879251)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 846763051944411276) (lf 13422420040) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738222026797) (lf 1826911) (lf 3490073))) (node (node (node (lf 10268778629) (lf 3178861) (lf 10268778629) (lf 10268778629)) (lf 56628540137507) (lf 125908377182341) (lf 7047274569)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 909391) (lf 16040927409)) (node (node (lf 10330573015638421438472) (lf 117659958689846) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 828761849185206420) (lf 6510288983) (lf 140204243271870)) (node (node (lf 12819095707) (lf 15436734566) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 9371950412022486253726) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148511) (lf 15504023779)) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 12416508041) (lf 99135164195684672269221896) (lf 16040943843)) (node (node (lf 117108257235091) (lf 13892812828) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 5704933395) (lf 2023651)) (node (node (lf 102815008792731) (lf 13422362688) (lf 102815008792731) (lf 102815008792731)) (lf 12416639157) (lf 123709622493385) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (lf 15235113123) (lf 11806208975238779502624) (lf 125909316706469)) (node (node (lf 927837191354318982) (lf 524295) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218878664867) (lf 8560262142083443753096) (lf 15906726061)) (node (node (lf 7822230220957683957892) (lf 13892943916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405347) (lf 12544200349672429617172) (lf 17114783959)) (node (node (lf 85837127663781805736280076) (lf 14362001475) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105016045559963) (lf 53332555817045) (lf 3211535))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (lf 125906229436579) (lf 55531042021381) (lf 135805726941383)) (node (node (lf 14027202705) (lf 15435874311) (lf 14027202705) (lf 14027202705)) (lf 59927477723173) (lf 6241755205) (lf 17114718443)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 1387137825643986964) (lf 119311441649815) (lf 68726792364093)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 105785658223678075989245982) (lf 3277083))) (node (node (node (lf 13490069641) (lf 3285391) (lf 13490069641) (lf 13490069641)) (lf 11745419427) (lf 8412670170696942895236) (lf 15638257893)) (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 1958095) (lf 15906513073)) (node (node (lf 101715631349911) (lf 138550679928886) (lf 101715631349911) (lf 101715631349911)) (lf 30239992635415) (lf 5973401625) (lf 1040509)) (node (node (lf 14966841503) (lf 17047347326) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 123710025179345) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 1008894837821505680) (lf 139653412798566) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309471) (lf 15504007331)) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (lf 15637880997) (lf 114912455614661) (lf 1941613)) (node (node (lf 86321931657349) (lf 125354795368476) (lf 86321931657349) (lf 86321931657349)) (lf 11879702701) (lf 14698586323) (lf 1859763)) (node (node (lf 120409073885339) (lf 14362001472) (lf 120409073885339) (lf 120409073885339)) (lf 101717040857240) (lf 1008925627905638600) (lf 3416479))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (lf 55528357404707) (lf 811075) (lf 1062977070778040484)) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 12175328519692063703106) (lf 15906676941)) (node (node (lf 30238650343447) (lf 125355869110316) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 118761551708308) (lf 16577650871)) (node (node (lf 86322065875085) (lf 15301640259) (lf 86322065875085) (lf 86322065875085)) (lf 102816351084699) (lf 53332555767885) (lf 3326223))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 12148056197) (lf 125907840344261) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307651596) (lf 15906513101) (lf 17114718383)) (node (node (lf 7895918115861830975622) (lf 138550545711156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996995749) (lf 9076770979996205891734) (lf 2072764)) (node (node (lf 6375596055) (lf 139651399532616) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 140202833862871) (lf 3457315))) (node (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (lf 15503581351) (lf 98531217785703672605851654) (lf 15638241481)) (node (node (lf 29139004497941) (lf 126454038577176) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 14027432137) (lf 130857454665904)) (node (node (lf 6789122479188201341064) (lf 109963645616186) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437512780695877238806) (lf 5973385289) (lf 1040449)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 1013431976446263456) (lf 3506487)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644129827) (lf 140200551833775) (lf 57731139264581)) (node (node (lf 1187975) (lf 10470088732) (lf 1187975) (lf 1187975)) (lf 1044931881714614408) (lf 119310502125705) (lf 68726792429645)) (node (node (lf 117108257235077) (lf 98967589650476) (lf 117108257235077) (lf 117108257235077)) (lf 11879686289) (lf 14698569875) (lf 1040503)) (node (node (lf 837756402579759250) (lf 16912449600) (lf 837756402579759250) (lf 837756402579759250)) (lf 67624193450011) (lf 1794139) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 1859779) (lf 1892455)) (node (node (lf 10805715085) (lf 14227767303) (lf 10805715085) (lf 10805715085)) (lf 1053944579064430763) (lf 1925325) (lf 15906480301)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 12282388643) (lf 1761367) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 16912449603) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 846779546229620890) (lf 68725718556749) (lf 3211543))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 125906229502117) (lf 125907571875973) (lf 9076870067985174806694)) (node (node (lf 14161191059) (lf 98966247473176) (lf 14161191059) (lf 14161191059)) (lf 103915728511141) (lf 1062963875027648652) (lf 16040960233)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (lf 101716973625493) (lf 48934106603593) (lf 8523833439)) (node (node (lf 10805829783) (lf 15033172047) (lf 10805829783) (lf 10805829783)) (lf 33538661785629) (lf 140202699612319) (lf 3309863))) (node (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 8486430125394151096454) (lf 1925227)) (node (node (lf 46732801155093) (lf 98966515908636) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 15101206729) (lf 974899)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100617327796375) (lf 6510288921) (lf 8389402689)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 1135011022429847708) (lf 123709555343520) (lf 3277119))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211759) (lf 7181492323)) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (lf 12416589991) (lf 57729259986953) (lf 16040960235)) (node (node (lf 83418980840616371454885892) (lf 13087506460) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 1728595) (lf 811059)) (node (node (lf 50031738724379) (lf 139650460008506) (lf 50031738724379) (lf 50031738724379)) (lf 9076626847213796245654) (lf 123709622509769) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 4362592317) (lf 13134568224772871192612)) (node (node (lf 1433759) (lf 12214919222) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 117110136283269) (lf 13087637548) (lf 117110136283269) (lf 117110136283269)) (lf 3557187619) (lf 12544200349672429731908) (lf 7986798647)) (node (node (lf 51129237020685) (lf 1597519) (lf 51129237020685) (lf 51129237020685)) (lf 94905178115550791936065562) (lf 14967070875) (lf 3178765))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 12148056227) (lf 46734143692805) (lf 108203214782563847118798886)) (node (node (lf 14026940553) (lf 15033491552) (lf 14026940553) (lf 14026940553)) (lf 59926403964965) (lf 1925339) (lf 1957999)) (node (node (lf 100615985504407) (lf 12080242740) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 103367511405016791359471638) (lf 8389615725)) (node (node (lf 846764701413179532) (lf 13893173320) (lf 846764701413179532) (lf 846764701413179532)) (lf 35738222026781) (lf 52232909938719) (lf 3522841))) (node (node (node (lf 13490004101) (lf 3244397) (lf 13490004101) (lf 13490004101)) (lf 56628540203047) (lf 8412670172896167502018) (lf 7047258185)) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (lf 8707655931444491223180) (lf 1712335) (lf 16040730801)) (node (node (lf 88520954929301) (lf 123157516910646) (lf 88520954929301) (lf 88520954929301)) (lf 846776247694688404) (lf 53332287348761) (lf 140204243140798)) (node (node (lf 14966579355) (lf 16912449615) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 1843297) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 69823216705591) (lf 15772459235)) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (lf 15637880999) (lf 99135754527523827993837576) (lf 16040943787)) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622125) (lf 6107619411) (lf 2023635)) (node (node (lf 120407194837147) (lf 647232) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 123709622493337) (lf 3293443))) (node (node (node (lf 78582687194285503361908741) (lf 3490133) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8338730055520019054755) (lf 565315) (lf 128108474179749)) (node (node (lf 1187857) (lf 1105984) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 647245) (lf 130307900350637)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 119311307530437) (lf 17114783927)) (node (node (lf 85837127663781805736230924) (lf 14362894422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399648923) (lf 53332555816989) (lf 3244303))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (lf 12148121765) (lf 97926090784102505085681668) (lf 131407143297191)) (node (node (lf 7674638256168252833928) (lf 15436144742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926403915789) (lf 7315497029) (lf 16040943791)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 9076798002144061571270) (lf 14020088513050138345532)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 123710025195735) (lf 3391773))) (node (node (node (lf 13490135177) (lf 3309935) (lf 13490135177) (lf 13490135177)) (lf 12282290339) (lf 8412670172895966150788) (lf 15638257865)) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 1712209) (lf 130857723298000)) (node (node (lf 119307280507017) (lf 139650191573046) (lf 119307280507017) (lf 119307280507017)) (lf 11437260579116744491030) (lf 53332287332425) (lf 8523849825)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 123710025179297) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 1008894837821472912) (lf 139654889193596) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 140200551866551) (lf 15772442787)) (node (node (lf 647199) (lf 10200743943) (lf 647199) (lf 647199)) (lf 15637717129) (lf 119310502125765) (lf 68726792478821)) (node (node (lf 99516339658901) (lf 126454307012636) (lf 99516339658901) (lf 99516339658901)) (lf 1450159) (lf 14295916691) (lf 1728691)) (node (node (lf 120407194820755) (lf 15033172032) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 1008925627905638552) (lf 3449251))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (lf 55528894275619) (lf 1614019) (lf 1044961022799544484)) (node (node (lf 5435957257) (lf 647175) (lf 5435957257) (lf 5435957257)) (lf 129204361715875) (lf 1695949) (lf 15906676909)) (node (node (lf 47830836387863) (lf 126455380754476) (lf 47830836387863) (lf 47830836387863)) (lf 12148170915) (lf 972894631594852500) (lf 974953)) (node (node (lf 103914386186389) (lf 15302418532) (lf 103914386186389) (lf 103914386186389)) (lf 855787295844221098) (lf 68725987057749) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (lf 15369412773) (lf 112713432342661) (lf 8781695141208057757862)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 90673421238057828838834188) (lf 15906480325) (lf 140203773485287)) (node (node (lf 7896026205551422750854) (lf 139650057355316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996995733) (lf 9076798002144061472918) (lf 16980476092)) (node (node (lf 6375858207) (lf 14227767375) (lf 6375858207) (lf 6375858207)) (lf 35738221912093) (lf 123710025162911) (lf 3178789))) (node (node (node (lf 24740957888517) (lf 3391859) (lf 24740957888517) (lf 24740957888517)) (lf 15503646887) (lf 98531217821735768159698950) (lf 1908965)) (node (node (lf 46731190542357) (lf 138548666662936) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 15101206733) (lf 129757943038128)) (node (node (lf 7969714099905612644488) (lf 12482895930) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437512784544503480342) (lf 48933972287513) (lf 8523620417)) (node (node (lf 18143888220177) (lf 138552693194836) (lf 18143888220177) (lf 18143888220177)) (lf 139100905906333) (lf 123709958062240) (lf 3522871)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (lf 87650737709102135901454371) (lf 140200551833759) (lf 59930162520101)) (node (node (lf 1302673) (lf 11543085063) (lf 1302673) (lf 1302673)) (lf 1044936279761125512) (lf 119311039013061) (lf 68726792429613)) (node (node (lf 117110136316053) (lf 100067101294636) (lf 117110136316053) (lf 117110136316053)) (lf 1450129) (lf 8043744303020015894674) (lf 974951)) (node (node (lf 981871590655615122) (lf 17046683712) (lf 981871590655615122) (lf 981871590655615122)) (lf 94902964506261946789871642) (lf 6376104027) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 1613893) (lf 57731273482311)) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (lf 1053944579064422562) (lf 1794255) (lf 139104127590605)) (node (node (lf 84023517438318590189256710) (lf 102266661453876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 52232641470487) (lf 8523833403)) (node (node (lf 720662262378037388) (lf 16913031292) (lf 720662262378037388) (lf 720662262378037388)) (lf 855786745484361882) (lf 51132995575837) (lf 3375385))) (node (node (node (lf 84122371432581) (lf 3408231) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 125908377247941) (lf 1908841)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 130304812884133) (lf 663631) (lf 16040960209)) (node (node (lf 10330573015638421454868) (lf 12214460470) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103915996881045) (lf 5973401685) (lf 140204310388927)) (node (node (lf 12819112095) (lf 15301640271) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 140202699579551) (lf 3457325))) (node (node (node (lf 86321394720901) (lf 3408249) (lf 86321394720901) (lf 86321394720901)) (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 7449976939)) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (lf 16040468655) (lf 123709085524113) (lf 1007715)) (node (node (lf 7969822190145161560200) (lf 123157785346106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 5973286937) (lf 794689)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 1135011022027194524) (lf 1859683) (lf 3375425))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 138553498501216) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 6913024035)) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (lf 11879637129) (lf 57729259970569) (lf 15906726115)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 5839167571) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 548928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651826838) (lf 123709622509721) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (lf 12013854883) (lf 4362592289) (lf 13134568226422339960868)) (node (node (lf 1695903) (lf 12482723847) (lf 1695903) (lf 1695903)) (lf 32438613270563) (lf 8560262138234951729288) (lf 15906726117)) (node (node (lf 6641530511650192507012) (lf 109962706092076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 12544200349672429731860) (lf 7986667575)) (node (node (lf 85835946946058649289785356) (lf 14227767363) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105016045559987) (lf 14698569883) (lf 3244301))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (lf 15369281699) (lf 55530236715013) (lf 108203214755541699262988326)) (node (node (lf 11879587985) (lf 15301640199) (lf 11879587985) (lf 11879587985)) (lf 26941055082509) (lf 1053962173398220994) (lf 13503584176538449985582)) (node (node (lf 118208171548823) (lf 13893009460) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136125476) (lf 103367511432038939215052822) (lf 8389500989)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 105784551419033653416149022) (lf 3195163))) (node (node (node (lf 10268844169) (lf 3162479) (lf 10268844169) (lf 10268844169)) (lf 10846928735012479320070) (lf 7822338331541218279556) (lf 15638257893)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 8707709974640019669132) (lf 1695943) (lf 15906709713)) (node (node (lf 84122774184073) (lf 125356540198966) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 5973401673) (lf 140203706269886)) (node (node (lf 12819095703) (lf 16913129596) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 53332690051105) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 139653278580836) (lf 123705863905425) (lf 123705863905425)) (lf 96114251527134608856825886) (lf 15369789603)) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (lf 12416589989) (lf 99135754527527676485877768) (lf 15772442795)) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605713) (lf 5839151123) (lf 2023603)) (node (node (lf 102814874558611) (lf 1695808) (lf 102814874558611) (lf 102814874558611)) (lf 12416639129) (lf 119311307448473) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 581699) (lf 130307497435301)) (node (node (lf 1140957193) (lf 1597575) (lf 1140957193) (lf 1140957193)) (lf 102815948431523) (lf 745551) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 117659287601196) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 119311307415701) (lf 16577781975)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 105015911276699) (lf 68725718605909) (lf 3260687))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (lf 11611185285) (lf 97926681079912863791333380) (lf 135805189808295)) (node (node (lf 1204243) (lf 16912449543) (lf 1204243) (lf 1204243)) (lf 90671650296583557193433100) (lf 7315628109) (lf 17114718439)) (node (node (lf 118209782210711) (lf 125356405981236) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674136010772) (lf 8191327264458147414166) (lf 2072812)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 35738221977645) (lf 140202833862875) (lf 3522845))) (node (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15503515811) (lf 1630279) (lf 1908967)) (node (node (lf 46732801122323) (lf 123155503644696) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 12396644407632502292496) (lf 130857723297968)) (node (node (lf 101715631349909) (lf 12482773050) (lf 101715631349909) (lf 101715631349909)) (lf 11437512784544503578662) (lf 6510288981) (lf 8523849793)) (node (node (lf 18144022470681) (lf 123159530176596) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 123709622460577) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 140200551866543) (lf 8634112179769926238370)) (node (node (lf 647215) (lf 10201653272) (lf 647215) (lf 647215)) (lf 828759099600830600) (lf 119311039013063) (lf 59930565189677)) (node (node (lf 117108525703317) (lf 138548935098396) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 14698602707) (lf 135255098540210)) (node (node (lf 120409073901723) (lf 15301640256) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 977398781112287384) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 1630403) (lf 1062975421309026468)) (node (node (lf 5436088337) (lf 1105999) (lf 5436088337) (lf 5436088337)) (lf 129205167022243) (lf 1679555) (lf 16980484301)) (node (node (lf 47832447000599) (lf 138550008840236) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 117112082825364) (lf 860249)) (node (node (lf 103914386186381) (lf 15435874371) (lf 103914386186381) (lf 103914386186381)) (lf 855787295844221082) (lf 53332555767837) (lf 3195157))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (lf 15369281669) (lf 125908377215173) (lf 9076843046387410583718)) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 13758931085) (lf 140203773452463)) (node (node (lf 1253401) (lf 12214337590) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 9076798001593970114710) (lf 16980476092)) (node (node (lf 86441664369572614550798358) (lf 14228774996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311917) (lf 140202833862815) (lf 3309861))) (node (node (node (lf 42334217805837) (lf 3539315) (lf 42334217805837) (lf 42334217805837)) (lf 100617059360931) (lf 127008023060679) (lf 15638241481)) (node (node (lf 29138736029701) (lf 139648178307096) (lf 29138736029701) (lf 29138736029701)) (lf 11879702699) (lf 123709085556881) (lf 974947)) (node (node (lf 7969822190145161576596) (lf 13893058618) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642841255) (lf 5973385241) (lf 1024097)) (node (node (lf 35736342732825) (lf 139652204838996) (lf 35736342732825) (lf 35736342732825)) (lf 851282596235411612) (lf 123709957996704) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (lf 11208532131) (lf 860289795624386718) (lf 13134568226422340206660)) (node (node (lf 1433745) (lf 11543830572) (lf 1433745) (lf 1433745)) (lf 1044936280432230536) (lf 128107668906181) (lf 59930162339885)) (node (node (lf 99516339626117) (lf 102266124582956) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 1744981) (lf 974935)) (node (node (lf 981886983952629915) (lf 13422362691) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665770) (lf 6376087635) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 10773132750418740527108) (lf 46734412161093) (lf 57731273252903)) (node (node (lf 14026940557) (lf 14362001415) (lf 14026940557) (lf 14026940557)) (lf 1417261) (lf 1925327) (lf 139104127590573)) (node (node (lf 87421443301523) (lf 12080119860) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 52232641372183) (lf 8255266875)) (node (node (lf 846764701413228692) (lf 17046683715) (lf 846764701413228692) (lf 846764701413228692)) (lf 1548349) (lf 68725718556701) (lf 3408153))) (node (node (node (lf 9731907717) (lf 3457383) (lf 9731907717) (lf 9731907717)) (lf 8412526040113556504708) (lf 117111747289221) (lf 7047274597)) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (lf 130303739076749) (lf 647239) (lf 16040960177)) (node (node (lf 10330573011789929414664) (lf 13893025846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 846777897163571364) (lf 48934106603545) (lf 140203773386943)) (node (node (lf 14966595743) (lf 15302516836) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 8265145767599913156766) (lf 3522861))) (node (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (lf 11879637157) (lf 1646665) (lf 7449960547)) (node (node (lf 46732801187861) (lf 102265050841116) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 14027399313) (lf 1007699)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 123709622509781) (lf 3162371)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 1564735) (lf 6913040483) (lf 3408193))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27ba50bc4570a61 0x23b250cc9ed0ac6 0x272a50dc5630af6 0x272250ec9f90ace) (w 0x287650e85630af2 0x287e2a1870706e1 0xa7a261c4c30035 0x6a510c66f04ea)) (q (w 0x1bc2511c24504a6 0x8140554a258ebe 0xc643774a27841a 0x15642fa8a1c9453) (w 0x1d3c4e84a2b8e72 0x1f8a517c779145b 0x28ce43e8a31911e 0x21f2517ca2f1315))) (q (q (w 0x1de44c54a35911e 0x28e628080aa946f 0x1ae451dca3713a1 0x1e443c74a3d945e) (w 0xc74379478f800e 0x18bc1504a3f8a02 0x1e563ca87e49483 0xd8a3f2c87d0e71)) (q (w 0x21e440d4a438722 0x291600384b30f0a 0x4e439f823b0892 0xe84310861f04c6) (w 0x1fdc428836f06e2 0x21f43ce87930fda 0x17fc2ae873910f6 0x47429b4a478652)))) (q (q (q (w 0x8e421e88e71286 0xdc4310861f026e 0x1e743c987ed10a2 0x11a2524c87b10fa) (w 0x14c429988e70236 0x292439c85590ad6 0x25cc1948a47138e 0x16a41df817f0756)) (q (w 0x131c2ff859b0ea6 0x1ac435486b7139a 0x267c4588a2f0d26 0x1c344e289a11386) (w 0x27243b383ff0e32 0x249c39489cf0e56 0x256c51b89d1147a 0x25ca517c7610e5a))) (q (q (w 0xefc1f3817f148e 0x267c45887530b52 0x107a51ec59b1386 0x272a523c09d013e) (w 0x1ac43a74a4b8efa 0x293e32f89cd149b 0x273c51b89d1145e 0x209a517c7610e52)) (q (w 0x1df44c54a37911e 0x294e20a83f694a3 0x28bc3678a4f139d 0x29560968370949f) (w 0xd22401c79b1005 0x145c2ab4a578642 0x272c28085f094b3 0x296e39c85590efa))))) (q (q (q (q (w 0x1ac449382391399 0xd1c3a78a5d8d72 0x296c43e87930fc6 0x25cc05583230782) (w 0x271420a841d1316 0x1c7452786d31166 0x297e51786cf139e 0x1f9c530c87110a9)) (q (w 0xd1c2ff862114c7 0x1ac452e83bf139a 0xc843a787530d26 0x273c52f895b14bb) (w 0x297e5278a2f0d9e 0x1e1600387870f09 0x6a403d81830f4e 0x10544ad407b835a))) (q (q (w 0x1e1e191832112e6 0x1e9e3b28a5f1285 0x2643c1888b0f55 0x22044004a5f800e) (w 0x185a533c87f14cb 0x31437a4a698446 0x95433a831d0542 0x29b644987ec94d7)) (q (w 0x224c42d4a6f8ffa 0x7742fb8a4a94e3 0x292e4c58369083e 0x16a42ab80dd0335) (w 0xe2c14c4a738a2e 0x19143108261045e 0x1e743c9885b10a2 0x296c2ff887b10fa)))) (q (q (q (w 0x272439189cd139e 0x256c20e80ab14e6 0xf9c263898b1496 0x1b7c35886b707e6) (w 0x1d4c34986db0dba 0x1b143b287a70e9e 0x268423d86cb0da6 0x1b3c4e788b3138a)) (q (w 0x241a3d3ca4f145e 0x38c0fb836507e6 0x15ac09b815f02c2 0xa6c1c8805311ce) (w 0x1884130822f0532 0x216c42887c30c8a 0x22143ce87930f2e 0x17fc52d887b10fa))) (q (q (w 0x271c5248a2a90b7 0xca42d48a3d03b2 0x1d4c1f389730802 0x1d3a515c5ff1392) (w 0x28ac2638a3d8d6e 0x26844c5885b0156 0x1b6c4e488b3138a 0x273436f86b9124e)) (q (w 0x1b143a786930d62 0x216c52e894290b7 0x1c64395872d12b6 0x293c3d3870d0e1e) (w 0x1b3c4e786cb0da6 0x29b443d47a7945e 0x271628085f690b7 0x2232515c25506c5)))))) (q (q (q (q (q (w 0x1e5c416488d911e 0x1e9e3d38a3a8f2f 0x18ca416c6b50c65 0x9f212dc6b504b6) (w 0x8e41a34a2f844a 0x2643c887b29493 0x1ece04082e88f23 0x1e7a525c12306c9)) (q (w 0x26402d87a91112 0x21ce4398708949f 0x272252dc20f0155 0x14ca52ec9c70aba) (w 0x29d60858a738a2a 0x1efa53bc7970fd1 0x17da3f1c7e3111e 0x14442a64a798dba))) (q (q (w 0x29f63cd87ea94f7 0x1c5a53fc56b1391 0x14442a84a818a26 0x78406e81509507) (w 0x2a1e538887a950b 0x2a26305866b0ca5 0x1fd243fc88110fd 0x4441b047f58f36)) (q (w 0x14442a94a8b866e 0x212e426884a951b 0xe041c281e702a5 0x1eac4458818951f) (w 0x1ef2548c0990966 0x574549c7ed1126 0x67254bc371152b 0x163c0bc419d83ca)))) (q (q (q (w 0x19d44e64a99823a 0x2a762b7852a9537 0x25c64b888a90035 0x288a429c88110a5) (w 0x382511c9a11166 0x42c00d4a9f8a2a 0x2a8e27d85fa9543 0x2a9645e89d70155)) (q (w 0x2a9e2ff865f0c45 0x6a554c4fb0951 0xe4449f49a99352 0x2ab612689329557) (w 0x14a4557ca3710f9 0x2a762db8a9c9563 0x2ace2c7810b02f1 0x1ce255ac3191241))) (q (q (w 0x4241b04ab7955e 0x44454f4ab9866e 0x1f1e44587c69577 0x1bd255ec72b0aa1) (w 0x141c2944abf89f6 0x14d2561c55d1583 0x2a86388860f1542 0x12a425384d108d9)) (q (w 0x2b1e2898532958b 0xd7a564c6b90ea1 0x87c12f4acb848a 0x2a72566c2a1053e) (w 0x2142567c56f156e 0x28d44284ad1911e 0x1f7643887dc946b 0x2aa3e7c79b0f9d))))) (q (q (q (q (w 0x2b5617d8ad383ba 0x20aa1c3c70f070d 0xdba42ac85510e2 0x188a56bc7210642) (w 0x10dc2534ad994c6 0x2b7600d8adb886a 0xd2a56fc3210695 0xcec1c24ae194fa)) (q (w 0x115c31a4ae384da 0x2b9e553899695cb 0x1cbc2a94ae99332 0x10042154aeb88ee) (w 0x2bbe367876295db 0x2afa578c6b90e9d 0xd7a55fc6b90632 0x9d414e4af387e2))) (q (q (w 0x2bde26a874e95eb 0x2be6396841d0705 0x2bee12683190541 0x17c42fd81df0421) (w 0xc6435c86f495fb 0x2c06349874e95ff 0x1f32581c6b10c65 0x1afc31947cd911e)) (q (w 0x92612483648d7f 0x154a582c60b0c61 0xa72583c5110e56 0xc040554b09848e) (w 0xc6412882a09617 0xf3c1e98936961b 0x2c4618a829e961f 0x2aa589ca770a51)))) (q (q (q (w 0x87c1504b1584e2 0xf0448f4b17853e 0x16442fd4b19879e 0x2c761058b1b89f6) (w 0x14ca58fc4f10bf5 0x10441bf4b218e22 0x10541c14b2384e2 0x2c9e1f68752964b)) (q (w 0x2c2a594c3110155 0x2c2e1db83bb03ba 0xeda595c7731231 0xce4596c18b0826) (w 0x2cc62888532965f 0xabc1dd4b33822e 0x1036206899c966b 0x2cde2e9872b0ec9))) (q (q (w 0x2aa59cc6b1132d 0x260a59dc4170832 0x10441da4b3d8786 0x2d061f183b6967f) (w 0x18ca40cc8190965 0x11dc2ab4b438c1e 0x2d1e3998382968b 0x2aa59fc2ad167d)) (q (w 0x20a2596cb3f165a 0x2d2644888299102 0x2d2e36983150de5 0x2d363118a63068d) (w 0x15d41a487070a51 0x2d42444b4f81f6 0x141c2a14b51891a 0x19f433f861e96a7))))))) (q (q (q (q (q (q (w 0x2d560f1819a8cfb 0x2d5e23e867108f1 0x4e4132826314bd 0x18825acc37106de) (w 0xf041a34b5b8bfe 0x11dc2a94b5d8646 0x205c2594b5f8292 0x77451c47818f02)) (q (w 0x1d9436985f50be2 0x1564485889b0ec2 0x131a51cc72b0ba6 0x13fc0554b618d6e) (w 0x2d963be890096c7 0x28e651c8b679222 0x2d863a786a916c1 0x245c5b4c7791201))) (q (q (w 0x242c4828b6116d7 0x243c2b189110b9e 0x17c25b0c7391472 0x241c5b08b6d89f6) (w 0x243c2b185671222 0x28e639c85591472 0x24025b0c6790de9 0x28e45b7c9190ee6)) (q (w 0x2dc636787609473 0x246438c8b738ba6 0x243c38e89150e36 0x28e65b38a390e3e) (w 0x194a5b3c43d1585 0x14d25bac6cf04ea 0x18343184b778236 0xc540554b798d4e)))) (q (q (q (w 0x2df6289853096f7 0x15325bfc5cf0ec1 0x19425c0c5cd0a2e 0x1bb25c1c6c90c22) (w 0x2aa5c2c6cb0d52 0x28fc3b1876103d6 0x13ec5a586cf0e52 0x2934489865f122a)) (q (w 0x244432e890b1136 0x2dac5b78a3916ca 0x2e262e98760970f 0x1b3c394865108f2) (w 0x226c48087731232 0x244432e890b120a 0x1994489860b16ca 0x2e1c4838663122a))) (q (q (w 0x118c31a4a399472 0x19a431a4b6584ae 0x14da334c60b08ae 0x11742984b878a26) (w 0x1dfc44487b49717 0x2aa3dac0070206 0xa725c6c1df018e 0x21ac3fd4b8f84ae)) (q (w 0xf741a347fb8f5e 0x20c644988309723 0xd1a5c9c0fb069d 0x5241c24b959466) (w 0x296e1038a5a972f 0x18d426a803308cd 0x2d9412b829d0c66 0x10ac53287c09733))))) (q (q (q (q (w 0xe0409683ff02ba 0x116c31a4a65870a 0x1f0e42687c29737 0xaf25cec1e10341) (w 0xba25cfc2ff044a 0x1e2c40e4ba18116 0x9b41c0478b8966 0x2c7e2c88b1e903b)) (q (w 0xe0a5d1c77d1411 0x1ce25d2c149071e 0x1c742b98ba78cc6 0x2eae56c8b5c9753) (w 0x18ca5d6c0fb0a51 0x1c745094baf8cd6 0x2ece0a483829763 0x2ed62b684430a55))) (q (q (w 0x2ede31187030a51 0x3fc5dcc5b71769 0x2e7606e8b9c9777 0x154a2f3c5e702b9) (w 0x17fc30f4bbd8292 0x2f062838524977f 0x21464138851176d 0x25b240dc81b0965)) (q (w 0x5341c24bc38e42 0x188c42a8528978b 0x21f439c86f70df2 0x149a3c9c8510f26) (w 0x1c7c2838739155e 0x2abe13a838090a3 0xaea5e3c77d1339 0x21ec39c4bc985ee)))) (q (q (q (w 0x1e763f6865f0f3a 0x2e823f6c85b0e71 0x2f1c5044bcb8d82 0x2e565ca8738979b) (w 0x17fc3214bcf8472 0x2f4e3f1816297a3 0x1f123d5c7ab0131 0x9fc37a479b8f36)) (q (w 0x1f0644087c08f8b 0x220632186c50de1 0xdc25eac4710c8d 0x2a3a5ebc1370e4e) (w 0x2d242934bd984da 0x1c1c2934b498e9a 0x2efe2218bbe97b7 0x2f76099812f14bd))) (q (q (w 0x2f5a5efc6ff0a4d 0x1004194842b14de 0x18143038a4494df 0x14a442a861e8c0b) (w 0x2f86283855b0886 0x14d25f1c0fb02c5 0x2b4a5f2c3630e2a 0x2b4e1c28383060a)) (q (w 0x2f9e28885810a65 0xa2e1c1828b0711 0x2fa607983cb0691 0xd225f5c32106e5) (w 0xd225f6c3230782 0xd925f7c1630fc6 0x1bca5f8c33307c6 0x144429a4bf38d0a)))))) (q (q (q (q (q (w 0x207e40f84b297eb 0x1bc25fbc3d31339 0x29dc2934bf98d1a 0x20c44074bfb8692) (w 0x19425fec4890a82 0x1e8a5ffc7290d9e 0x1dfc00347a390f2 0x8240e24c019112)) (q (w 0x1ac14f4c038102 0xabc1164c05863a 0x90c15782e0980f 0x302e34682b89813) (w 0x255c39684150ec9 0x2aa606c96f133a 0x182c5ff48a99152 0x1bec37c8bfa981f))) (q (q (w 0x304e5d489ca9823 0x194a5c7c065171d 0x151260ac2730dae 0x1ddc4ca4c178a0e) (w 0x306e418887a9833 0x2aa60ec14902f5 0x2ec260fc41b083a 0x5040b94bb18e36)) (q (w 0xe040a28b149843 0x141c2934b158706 0x30963b5899c9847 0x148638185210c45) (w 0x1bc252ac3ff14a9 0x332613c6cb0d56 0x197c39c4c2980d6 0x30b636786f29857)))) (q (q (q (w 0x10d42364c2f8cda 0x30c635d86f088db 0x30ce38f872112c5 0x30d62b7855d13f1) (w 0x1eba5e1c71b1785 0x1fec04c47af90d6 0x1c342aa440f881e 0x13942fc454f8a9e)) (q (w 0x94431c455589d2 0x15bc4e547fb8d6a 0x14842924c378ae6 0x30ee38783b49873) (w 0x1ce261ec87d1751 0x1ad431c4c3f8cca 0x310e36587629883 0xce4622c2b10769))) (q (q (w 0x31161f48c44988f 0x1b40be4c498672 0x22a64bb88a89897 0x1bc2626c1490a9d) (w 0x1cb41c44c4f8da6 0x3146026804f11aa 0x1fac4138bdb0691 0x221c43e8805111e)) (q (w 0xe0a413c7390fd7 0x2aa5edc733029e 0x146c0704c53862e 0xabc1da413f827e) (w 0x2ca618d8b2898ab 0x17c2439c89310e5 0x174c62bc4fb0b0a 0x222443186a298b3))))) (q (q (q (q (w 0x1f52259c4b3102e 0x1c120877f1112 0x1dfe0a683828d47 0x8b240bc7050c41) (w 0x31c56a48638c1e 0x316e142838895ab 0x1f843fbc8930fed 0x298431348938742)) (q (w 0x17c14b4c5d9106 0x1e0e3c1800698bf 0x262630c72d0ed1 0x4dc2a147af8f5e) (w 0x11dc3284c638a0e 0x174c2fa4c658e5e 0x31a62ff864498cf 0x2a12635c4fd0155))) (q (q (w 0xc0c6054a85809a 0x11ee21b847a8607 0x11e236cc4eb0db1 0x10dc23e4479886e) (w 0x177e27485de88fb 0x185a2f1c4e90bc5 0x10ec53446178876 0x11ae21a846a94d3)) (q (w 0x1192234c43508d1 0x10e428e4465886a 0x178627485e08a3b 0x9f250ccc351431) (w 0xbfc517427d809e 0x5460268150945f 0x54a0aac04d02a9 0x13942814153809a)))) (q (q (q (w 0x1be025806e89cb 0x2e32233c43508cd 0x1054630450389d2 0x4f6022813c971b) (w 0x11ca277c4dd09dd 0x12423a44738092 0x166021805888eb 0x113202dc04300b5)) (q (w 0x13842e4444d885a 0x171e27085c68b93 0x113a2e5c4e10b95 0x138c363444f885a) (w 0x9a602382688d8f 0x2c32133c04704cd 0xce45914b0d8cea 0x2cfe19c8b3e9647))) (q (q (w 0x2d6a5abc43716ad 0x144c2d44b5b8cbe 0x30563948c149817 0x2f8a602c6791809) (w 0x157c6314be38aee 0x293e0218a4e98c7 0x2a82562cadb1589 0x15744284aa18876)) (q (w 0x1816219860490a3 0x2e6256dc3391659 0x1145ee4b2d801e 0x2c561c78b149733) (w 0x1a5acc72316b1 0x1e3400347898f12 0xb63cc802c800f 0x2623c6c7ad0131)))))))) (q (q (q (q (q (q (q (w 0x1ec404c47998f52 0x75e3e881d68133 0x1c2210ec7d30439 0x21dc38447a990ea) (w 0x1eb643888128e13 0x8723d8c87110bd 0x213440a421d90e2 0x1f4e42688368fa3)) (q (w 0x1fe20ebc84d03ad 0x223c3d447f9911e 0x1f7e40287de8f53 0x219a016c8050059) (w 0x22243cc48059112 0x1ede44587b68f33 0x20623c1c88b0f05 0x21e440548139116))) (q (q (w 0x1e2643587889017 0x262003c845000d 0x10ec00d4099908a 0x10d621a801a8877) (w 0x6a25bc4b70035 0x10dc00d44398872 0x1306260801a886f 0x6a40ac9a50035)) (q (w 0x249400d48199342 0x21164e0801a906f 0x6a426c9b50035 0x26e400d485f920a) (w 0x21ae4d6801a90cf 0x6a438c9410035 0x256400d48759312 0x21e6472801a90ef)))) (q (q (q (w 0x6a444c9bd0035 0x5c263401b9362 0x3e00784c6802f 0x131a00cc019098d) (w 0x10bc23944c7915e 0x10be217847488e7 0x10ba239c4df08e5 0x139c23d442f89be)) (q (w 0x11e6273847888eb 0x28ba23dc4e708f9 0x14421b447d809e 0x205645b8814886f) (w 0x2d5a263c8b9098d 0x22cc40c44e789ce 0x20de44f88369033 0x2132422c8d51089))) (q (q (w 0x226c42f484d9192 0x219e466886690bf 0x26a2435c8c110d5 0x2284438488b917a) (w 0x21d6456887490e3 0x21e243bc8a510ed 0x23444444879912e 0x6e462801a9113)) (q (w 0x2b6a447c72718c5 0x1a6c120489b87d2 0x30043c287d51036 0x22be21a85368483) (w 0x130245bc0171115 0x1c2c32c41998332 0xc841b846558caa 0x22f638a85369173))))) (q (q (q (q (w 0xeda472c33f0775 0x17c06649058e1e 0xce420a83b4924b 0x256626a85369283) (w 0x262619283270f09 0x26861a0833f0981 0x269619c84150779 0x11d24d4c60d0e2d)) (q (w 0x26b62a785510e5e 0x26c62b3857d11d9 0x26c64d88a7f11cd 0x26d647b857d13a5) (w 0xd244dcca310fdd 0x23ba4dec3211172 0x270650d89f90ad6 0x286e43c856b10d5))) (q (q (w 0x28be36a86110d21 0x1bd23d9c3e90f65 0x14042fd4a7f8a02 0x276c4618a5e95b7) (w 0x2041704b57935e 0x3740aa4bdd87d2 0x1b543284c6383c2 0x13542334c6d8e52)) (q (w 0x1882637c6350c66 0x1f4c2a24c718d26 0x170c3b24c738fe6 0x22de00c88b698eb) (w 0x31de00c801710bd 0x31e600c801712e1 0x20da63dc7110a99 0x68263ec0170032)))) (q (q (q (w 0x31fe0e281c1021a 0x320619b810d06c1 0xe7a641c0fb0691 0x3c43a4c858e7e) (w 0x21c2643c019002e 0x322600c8017001e 0x31f2645c0171099 0x31f649586b7001e)) (q (w 0x16a24dcc9b90695 0x31e2646c1e303d6 0x88c38b4c79801e 0x223c2f38526991f) (w 0x1fa441887c30f2e 0x4dc28385710fc2 0x1e3440584728ae3 0x179e51b852a88e7))) (q (q (w 0x21da405c8310f79 0x257c00c800f002e 0x8040fb89109923 0x32264a38c889927) (w 0x204264ac8590c45 0x10c0af481195a2 0x3c63b4c97808a 0x321e4c78c8698ef)) (q (w 0x22da64cc3f30ea5 0x16ac29348b7801e 0x112c3c14c9b8a12 0x3ec5f64c9d8a52) (w 0x14242ce8526993f 0x10c421685288b3b 0x149c26585c09943 0x210c2e385071586)))))) (q (q (q (q (q (w 0x16743cc87af1076 0x1e2c41e85c08b3b 0x149c26585288b83 0x10e421d87168997) (w 0xfc41f988f88b8f 0x20f61f989009077 0x328e086811f10f1 0x24ea2e0c4cb0b81)) (q (w 0xc8c6414ca58e42 0x32a60968382994f 0x17da655c6b11225 0x1c7c5a94cad89f6) (w 0x32c6358894e995f 0x1adc00c800f1915 0x13d42fb4c8b93be 0x32d635b8c869967))) (q (q (w 0x22da645c6b11915 0x5c44448b793ae 0x275e4f38019001e 0x274265bc40b06e1) (w 0x32ee2fb8cb989f6 0x2d1265ec6cf1421 0x15c0b14b458e5e 0x33063968764997f)) (q (w 0x17d2661c5170e2d 0x231c5484cc58b0a 0x1492663c9dd1366 0x21da664c431085a) (w 0x15f44e34ccb866e 0x333e2848524999b 0xf361e383cd127d 0x1cc430982790ca5)))) (q (q (q (w 0x33162e98cc499a3 0x334e40d86030f09 0x191a66ac6cb0ec1 0x4cc65b4cd78e06) (w 0x180430f4cb78652 0x336e27d8c2e99b3 0x337608f810d1115 0x27e266fc50b0a51)) (q (w 0x17ea670c9cb08ee 0x274c50084fb0b0a 0x336c4cc4ce39412 0x102c204878c99b7) (w 0x19fe33f88728817 0xd92611c55f1845 0x2b02672c3ef021a 0x14645754ac18abe))) (q (q (w 0x47c43b4ce7829a 0x1f4c3f94ce991fa 0x96e307825a99d7 0x33b630f87030a49) (w 0x310a677c7110a69 0x29ea678c4150e5a 0x33bc31a4cf38ba6 0x13e46184cf588ae)) (q (w 0xcb43c14c318636 0x4c452f4cf78656 0x17143c64a5f826a 0xcf421a4cf99036) (w 0xadc1164cfb8676 0x14342878a44856f 0xcc41c6838499fb 0x17ec2eb8c6a99ff))))) (q (q (q (q (w 0xf42344c6b8bea 0x14c4681c5331a03 0x1fc63d887f09a0b 0x12aa683c1170a65) (w 0x76c0a84d0989f6 0x3436589834a9a17 0x2d3e5188a37169d 0x93419983e306bd)) (q (w 0x2dee18e8b7a9a1f 0x223a112c2250571 0xeda675cbd719d6 0x3152688c341031e) (w 0x34444448c55867e 0x8c0128d0c9a27 0x345611e834a9a1b 0x28dc1a5802b1759))) (q (q (w 0x34340b187bf1462 0xbfc1124d0d81ee 0xc141838762844b 0xc1e12a863485ff) (w 0x24f268bca770691 0x10d268cc3d3078e 0x19d45814d1b88c6 0x347e38a85329a3b)) (q (w 0x346a690c60b0cad 0xd8c5f28337066a 0x94c122897097cb 0x348e35887509a37) (w 0x2f62692c1f902b9 0x572693c3350716 0x178a694c5431016 0x21542924d2b83be)))) (q (q (q (w 0x3ec4de4d2d8c3e 0x113c3c788089a5f 0x202601f8466889f 0x1bd437682fd0db1) (w 0x34ce53886429a63 0x5e25bbc45916ed 0x34d608d85350066 0x190a69bc6110e2d)) (q (w 0x4541b04d398e06 0x34f628885309a77 0x12243218a71101d 0x34fe2838540901f) (w 0x1e63cc87a500f1 0x2bca3d2c8090c61 0x3540a84809849a 0x2bce2a9854d03d2))) (q (q (w 0x2bba6a0ca951171 0x1a2415e4aef8e52 0x93c04382e905c2 0x3516029829e9a87) (w 0x351e019803f0539 0x3526017803b0539 0xd2240bc817068d 0x1e343c1898901ce)) (q (w 0x2f4c1a74d4b8f56 0x3536096838497a7 0x2ff26a7c7b11055 0x20442444bfd8886) (w 0x20c460b48118c3e 0x3a407c87829aa3 0x4dc2388c169aa7 0x1c1c2a24d558e4a))))))) (q (q (q (q (q (q (w 0x5440f387649aaf 0x174c2a6854f0a32 0xdcc38286469ab3 0x20e441a87f50f62) (w 0x1fc43234d5b8e4a 0x1514383870306e6 0x4dc2b484711ab6 0x11bc2a947f18e4a)) (q (w 0x29c41b98647025a 0x10f42984d5b94da 0x357e23885469abb 0x1ba6b0c79b02c1) (w 0x8641a34d63813e 0x359e19083469acb 0x35a61b1802f00dd 0x28dc29286ff0e99))) (q (q (w 0x21ec5d44d6b911a 0x35be03584a49adb 0x2d6c6b8ca350e71 0x35d633c86f29ae7) (w 0x16a26bbc77912dd 0x7ac3b14d79831a 0x1b3c3948d7b8ec2 0x303e3338c0e9afb)) (q (w 0x2d8e6178d7d16c5 0x2e826bfc39106cd 0x11bc69f4d818632 0x1b2430886529b07) (w 0x1b243088c649b0b 0x361e2218ac298cb 0x1e126c4c6671609 0x1c143114d8b846a)))) (q (q (q (w 0x1df44be4d8d868e 0x36463378bfe9b1f 0x9d4398838f0701 0x1de457889829b27) (w 0x35de6bb89829b2b 0x260c6cbc3f70ea5 0xd3a6cac7791b2a 0x14c4071843d15b2)) (q (w 0xd146ca4d998a66 0x76c0bc4d958346 0xe3c5104d9b82fa 0xe3c0a2817a9b3b) (w 0x2bd61c78af49b3f 0x11326d0ca350c41 0x1e4a6d1cc01100e 0x2a326d2c4430ae6))) (q (q (w 0x2a360a487330b06 0x334a6d3c1411565 0xf6c5e746018c02 0x25ba5e7c7210642) (w 0x368439c4cd39b2a 0x187a6cac6fb0e0a 0x2a8a6d0c5290e06 0x3fc4284aa38b16)) (q (w 0x131c1a185c69b53 0x2e521a1c017001e 0x16a26d5c3210e42 0xd0a6d6c51b01ae) (w 0x161c0a843438032 0x174c39585570a9a 0x6421c843710d6 0x29626d7c4c7002e))))) (q (q (q (q (w 0x21ac21b804d0e56 0x1cac6614a598982 0xc04182822c9987 0x19c423b86589b63) (w 0x15fc68246598e5e 0xe1c1bf4db38a22 0xe1e4858c7686ff 0xfea485c3331681)) (q (w 0x126c23c4b41882a 0x91c21b86568937 0x2f1263bc60b04ae 0xf444cd4bc5867a) (w 0xbec6294db587be 0x3fc07988ea98a7 0xa64061829c9b6f 0x36e619d84368187))) (q (q (w 0x5ea6ddc03308d9 0x1d926dec177005e 0x15fc2994dbf8b9e 0x370e0f081529b83) (w 0x371608980890379 0xa826e3c06b0541 0x157c4c94dc980da 0x373634286d89b97)) (q (w 0x373e27584e90ec1 0x1d8a6e8c3ef06cd 0x9846a24dd38da6 0x14c408884349a8b) (w 0x11dc2534dd58a66 0x37662258a4e9baf 0x376e19d833d10e9 0x12946eec4d508d9)))) (q (q (q (w 0x2c0e12a8b029bbf 0x2112565c3351595 0x2a2c6f0c24504a6 0x379626a86f49bc7) (w 0xa826f3c61b10e5 0x3746e14de984ae 0x37ae11887849b87 0x15126f6c2750709)) (q (w 0x1c4429b4cd799ae 0x20726f7cb650242 0x93c150481d8676 0x17e18b805f1be3) (w 0x1c5a5ecc33b17b1 0xc414f468b8d16 0x106c1c04df38532 0x13c1c24df584e2))) (q (q (w 0x118c6f74df7809a 0x91412984389bdf 0x37e438a83629bf3 0x7ac2ef4dfb8a2a) (w 0x6ea6fec7630ec2 0x214c676407d80fa 0x214e3a688911052 0x2d226ffc7d310ad)) (q (w 0x380628385bf01ea 0xe02701c4150ec5 0xa72702c38503ce 0x111c5224d699ad2) (w 0x17fc5ea4e078882 0x63c0e14bd58cc2 0x5342ab4e0987d2 0x30c6b44e0b8a32)))))) (q (q (q (q (q (w 0x2f6600a8bd89ad3 0x3836309826f0ca5 0x15325dcc0f51771 0x35421d4e0f8e2a) (w 0x38462988533007a 0xce413884110701 0x30c037829c9c27 0x11e602884789c2b)) (q (w 0x37dc5474e178cae 0x34863358d20951f 0x317a5c7c677171d 0x1cc46904c5f849e) (w 0x1c2c3194e1984ea 0x29c469c85449c37 0xb6426d4d399062 0x1d5a70ec07f007e))) (q (q (w 0x17c270fc3f50d5e 0x341a710c47509fa 0x5c4224e238e1a 0x3852712c9eb0032) (w 0x8f43114e1584c2 0x15946924e27888e 0xc345484565826e 0xf0420089bc9a4b)) (q (w 0x38a615883ba937b 0xd8a0aacd9b02a9 0x38b608c8e2b84a6 0x38be15082f904f9) (w 0x5e2718c70b18dd 0x14a4096805301c6 0x1f443cb8545091a 0x188c42788571062)))) (q (q (q (w 0x141c2ff86610886 0x14a2719c55b08e2 0x156c22186471a9e 0x353e2ff850708e2) (w 0x1fd65eb87f50e11 0xc8407d89b906e5 0x27ac0078e249373 0x11d602884749c4b)) (q (w 0x139a23dc05108f5 0x14424d44e780a2 0x25de4bb8c788937 0x328a636c61118d9) (w 0x48c66e4c79822a 0x33763588d889947 0x382a632c66d18c9 0x1ccc5e24d898e66))) (q (q (w 0x382e2c68e22978b 0x32ba63ec6b918f9 0xcdc6724caf8aba 0xade19f82b699cb) (w 0x2ef25d7c60b175d 0x1cac5c44bbd8e66 0x37d63968df49713 0x317a5dfc661177d)) (q (w 0xc8c5f44c5f862e 0x360635d8d8097d3 0x2f626aac55b1aa9 0x19ac63b4bd98026) (w 0x2d7e2c48b5e98ef 0x2b4a596cb8f1659 0x10c467e4ad39bee 0x33f61f48d12971f))))) (q (q (q (q (w 0x350a689c0151a4d 0x10b46d14d27801a 0x368e3888e109a87 0x31aa69cc7231a71) (w 0x138467c45558aaa 0x297e0228a5e98d7 0x381a50fc727143d 0x1c8c7194cf9885a)) (q (w 0x38460288e209c0f 0x19522cec4e10b39 0xada710c04f00a2 0x14446e042b78c2a) (w 0x2d7e3998b5e9b83 0x18c2689c0131a25 0x64c2d44e238e22 0x1aec35589d69c67))) (q (q (w 0x184c1218c069c6b 0x2a4c1b84c07867e 0x1acc35389d69527 0x1de4526896a9c6f) (w 0x38ee35487509c73 0xeda71ec6a91921 0xab41704e3f8326 0x390e3bb896a9c83)) (q (w 0x214a722c6a70c65 0x21b2429c69d0886 0xcd4665486d8132 0x391e04382e89997) (w 0xd92724c6cb0ecd 0x2b844434e4b8496 0x110c2b98da095c3 0x30b2727c6651c9b)))) (q (q (q (w 0x29845ad4c2d8cce 0x394e43f87389ca3 0x395637984d30ddd 0x2cd272bc4631179) (w 0x2cd61f481931342 0xd3a72cc33306c1 0x1abc00c4a6394c6 0x78c0554e5b8d82)) (q (w 0x6430a88e51b62 0x90c6048bdd0116 0x3459a83e9067e 0x1a4272ec2af0026) (w 0x108c6d8830905be 0x185447281e31136 0x22c04080191676 0x3459a83e9067e))) (q (q (w 0x2f5a16fc2af0026 0xfa40e044238642 0x4c56a8e5c8d23 0x78c6298c0891cb) (w 0xfa400988e50d22 0x28d4553469185be 0xfa43488c5491cb 0x301e1378c068d23)) (q (w 0xb7e1f482df18a9 0x5f2604c3d312ad 0x90c1734c538ab2 0xabe1f482af05be) (w 0x2cd41578e5b1c69 0x1512157c013001a 0x57216fc507026e 0x1bec1b642e78fc6))))))))) (q (q (q (q (q (q (q (q (w 0x7440ae436d86ea 0x381470980aa86eb 0x36c63bc898e966b 0x13ac5c6877313d5) (w 0x39443f34b8d89d2 0x2e344af8d671ca3 0xf9c4c789470472 0x251e3a98693077e)) (q (w 0x373a4afc1f714dd 0xe2c1af4b8d8e5a 0x107c4a389e29cb7 0x373c3b38b8d0e52) (w 0x29c27484eb13d6 0x186436187730152 0x29e49584bf096a 0x277c64587791c6d))) (q (q (w 0x263c25e84bf014e 0x2a60688372814f 0x12f435c8db11c69 0x1cac6ac40a7814e) (w 0x12f60968556896b 0x15cc2218c5d0e71 0x13a61df8756897f 0x93c72344eb869e)) (q (w 0xfc24f84689257 0x18b629b85330c5a 0xe0a4a3c3e706c1 0x2fc24c7c389051a) (w 0x29c3a749df849a 0x278e1f68756814f 0x279a4f5c70b0459 0x2eca053cdb1014e)))) (q (q (q (w 0x5041c249e78e66 0x2ece12a8d1c971b 0x10e262ec11906cd 0x1ee40824d598a2a) (w 0x11c42a041058f12 0x1c3eb823e8f13 0x1f5e09b8d2e8f73 0x2e92697c25318b9)) (q (w 0x12925d2c7330672 0x3fc5f64db1887a 0x391e2218bac9b9f 0x33ea72ec4570a71) (w 0x128a72fc533007a 0x1232730c66d09f6 0xefc1a34e6388de 0x399e53b8c829ccb))) (q (q (w 0x285a719c5171c65 0x2bdc6804e698b02 0x14ca680c5310a66 0x391a735c531007a) (w 0x39b62ba8c8314ee 0x24025fbcbf71429 0x39be6da891707a6 0x117e090845f0a71)) (q (w 0x2c3c4cd83dd1241 0x25ac39389fe9ce3 0x255c39289989ce7 0x3026604896a9ceb) (w 0x19603284551bad 0x375e50883d31331 0x2aa513c0a7144d 0x29c44d40ab814e))))) (q (q (q (q (w 0x2c2e0538b0a9137 0x2b4a52dc0a714b5 0x29c5944ad3814e 0x2c560538b149653) (w 0x307a59dc0a71675 0x29c56a4c1f814e 0x66053801895ab 0x3a00bc0a7002d)) (q (w 0x29c5bd400f814e 0x2d8e0538b6296f7 0x36ba1a1c0a70685 0x29c3484daf814e) (w 0xabe05382ae8d23 0x39a2053c0a71669 0x182c4164b358a22 0x384460f482d84a2))) (q (q (w 0x384602885d3166e 0x194a2bac5751c8d 0x1c944b24e478d9e 0x15d45014e69940a) (w 0x1bec4f78e6713de 0x29dc2ba4e678df2 0x39de027837e94ef 0x304607d85b51821)) (q (w 0x264273bc04d1ced 0x1552608c99b1822 0x39b44e84555944e 0x1be437d8a0d13ea) (w 0x39e636980aa9cdb 0x307c3b287630bba 0x13402885529cf7 0x1adc27986ec9cfb)))) (q (q (q (w 0x32d63548cb49cff 0x2062732ca7d1cc9 0x116429c4e818032 0x3a163368bfe9d07) (w 0x3a1e367866d0dd9 0x17d406a81b9024d 0x370455e8e6b0ea6 0x3a262e985110afe)) (q (w 0x2c92745c4fb1d0d 0x1b3c5c44b258672 0x3a3e30787169d1b 0x219a35ec6bd0e9d) (w 0x3a4600b8019001e 0x3a4e00b80190869 0x118c22e8e95898e 0x3c00c801a88bb))) (q (q (w 0x397c69e4e97802e 0x397e288857f0e2e 0x3c00b801910d5 0x3a6e28b85a89d33) (w 0x1c5a6dcc33d1b71 0x1c6c5e64e9d8a32 0x3a7e6e18388979b 0x18d2750c3ed076d)) (q (w 0x9c40554ea388ba 0x1da636587689d4b 0x105419c8e9f1d41 0xf441e0890f12f6) (w 0x3a86349861e9d3f 0x3a9e13a8db91a41 0x3aa620a83390711 0x27f44ff82751d3d)))))) (q (q (q (q (q (w 0x1c7c38e87191866 0x11e45bd8b629d3f 0x2bbc32a8d7d0836 0x1b3c7108c3304ea) (w 0x97c14d4eab8cde 0x31435c800f1d5b 0x176437986ef1caa 0x3abe73d8761063a)) (q (w 0x3abc758c77d140d 0x33446c286530c16 0x38841a2871904ea 0x2f34755866f0d9e) (w 0x3ad63be89649d67 0x2812759c7211d66 0x3ace38e8eb30efa 0x182c5b28ea70e2d))) (q (q (w 0x33447574eb78cd6 0x1b3c6c28e211d5f 0x144413a8eb70cde 0x26644c989571336) (w 0x2f341a287191d66 0x3ace390871f0e3a 0x125629984950a6d 0x184c2e38065001d)) (q (w 0x195c63685d90e26 0x11dc3388e7d0a9a 0x9d4288858119ce 0x3ae63bc8eb280cb) (w 0x3aee335860b1c8d 0x3ace7598eb91831 0x9d432b8df31b71 0x1c7c4fe4eb98e26)))) (q (q (q (w 0x1b043d94ebd8e3a 0x3a7c4c94ebf862e 0xf2c4804e9f8e3e 0x2bbc5e64ec192de) (w 0x26441e089789d87 0x29346c28eae9d8b 0xd1438c866f0d9e 0x9d40ab87431d3e)) (q (w 0xf044b84eaf979a 0x44004801310ea 0x3b0c5e684151d5e 0x3b0e3be89569d5f) (w 0x266a757c7211d5e 0x3b263be8ec78eee 0x3b22765c3c11305 0x2f2c0074eaf9d5e))) (q (q (w 0x226c0c9824f062e 0x344462883b710ce 0xabc20a8339188e 0xf0448a89351302) (w 0x375c3bd83d1079e 0xefc757899912d2 0x1c8438e8bcd0e36 0x1dee3908ec2855f)) (q (w 0x3acc5e5c77d1321 0x9d436786589baf 0x2f3438f877d1326 0x33744cb477b8ef6) (w 0x15ec5d6843d0aea 0x1dec4c54eaf8df2 0x1df43f487971d5e 0xabc37d8dd71906))))) (q (q (q (q (w 0x1dec3be8c108ef7 0xabe157857b1d66 0xabc3bdc77d1331 0x3afc00742af8e3a) (w 0x6c0c9889b049e 0x301c1db8c4718a2 0x25f420a83391a22 0xf044888a071262)) (q (w 0xefc1e883d3079e 0x399a608c965132a 0x196432989cb0c16 0x9d4608866f0d9e) (w 0xabc50289f912ca 0x3acc5e6871b0e32 0xabe390871f0e3a 0x2f361e883c111fd))) (q (q (w 0xefc3a94c479d82 0x264c1e98e9e9baf 0x3b2c4cd4e678e3e 0xf341e9896e9d3f) (w 0x2cda1e6c3451d3e 0x2fdc73383cd082a 0xabc38d81571bae 0x375c3908c089ccf)) (q (w 0x13c47124e679cce 0x19642518b810d0a 0x3a7e2c2867108ee 0x184c21a8ce71a01) (w 0x397c69e8e6b1d6e 0xabc38c857f0a22 0x1c6c38f8a0111aa 0x3abe5268a0e9cbf)))) (q (q (q (w 0x1d3c74f89d30aea 0x1fa43cb8bad087a 0x397c4fb85771906 0xabc37c86fb0e32) (w 0x1c7c50082751cce 0x184432d4e5f8e36 0x31ec32b46118daa 0x1b562c2867108ee)) (q (w 0x1c6472f8b731d55 0x1de450a4b73855e 0x1c6c72fc99d18f7 0x2d2c0554e9f96e6) (w 0x388427d8d7d147e 0x1952710c6cf0ce2 0x3ace3378eab8d9e 0x368a710ce2108f2))) (q (q (w 0x144473e865319a2 0x38c2994cd18afe 0x17d26d1c5110afe 0x1fa43e1815d03da) (w 0x27442be8da30692 0x144455e812d0df6 0x1de415785d30afe 0xabc38c8e2100ca)) (q (w 0x19bc668406584ea 0x1c7c4c982750e32 0x15fc2888abd0d9e 0xabc03289930ba6) (w 0x1c7c74f8b731cce 0x196c273865280cb 0x196e3bc89fe89cf 0x15dc6664abd8e3e))))))) (q (q (q (q (q (q (w 0x2a243bc8e6c999b 0xabc55e85d30daa 0x2af613a86cf0e32 0x262c2ba8ebb132d) (w 0x174c3f486d50f2e 0x2af44c889931906 0x2dcc74f871f00ca 0x1be437d871904ea)) (q (w 0x25aa032ce67055e 0x255c74486d58ef2 0x55c15787211866 0x2af60328bc3068a) (w 0x1943908e3912ad 0x128c2788c9096e7 0x19c423b8b8118da 0x259c2ba895b0b0a))) (q (q (w 0x1e5c5d6843d16e6 0x25842bb8c830fd2 0x2f0c55e87211866 0x1be437d871900ca) (w 0x2842032ce67055e 0x266452684f18ef2 0x2af6032871d12b7 0x15fc53d8b6d08e9)) (q (w 0x2ec475e85d30e32 0x273a5b9c065055e 0x1fa43cb857518b2 0x282c5b989f31906) (w 0x3af45d8871d157a 0x1be437d8e6700ca 0x17347124065855e 0x2af6601889a855f)))) (q (q (q (w 0xa5a5b9c10710e9 0x36f40bc8ad50076 0x19ac5964cd180c6 0x352456a81729b47) (w 0x9d41bf83851d72 0x5f2710c063071e 0x1a40554e398412 0x1a60348e389ccf)) (q (w 0xe0c13d81450155 0x38e66fb8c1f0702 0x2d3202ec05d02f9 0x1d9a37dc6f70df6) (w 0xffc3628b4d8b86 0x2c261368b089cdb 0x39f66fb8c1f1629 0x3a260558c1f17b5))) (q (q (w 0x2af213cc2790cad 0x124c7434abd87d2 0x303c3588cdd08f2 0x1bb406586ee9d0f) (w 0x174c708854e8197 0x139a708c1490b0e 0x2dec51046d78dae 0x36be0078dae9d3f)) (q (w 0x213275bc3eb0ea1 0x3aee00780170032 0x2aa75fc2090155 0x5dc0be814700ce) (w 0x3b0e00b88789d83 0x2cca765c4530c69 0x94435f4b338b06 0x3b362ec87608d7f))))) (q (q (q (q (w 0x6f2514c66f1451 0x51457c40bd817a 0x3b4627f8c2e9d9f 0x3b4e1c7827506fd) (w 0x3b566908db90709 0x2f141c2833b1089 0x9d47108ed49daf 0x388476b4ed5871e)) (q (w 0x23541c782750cde 0x23dc5e187190292 0x1c6c38f8a0100ca 0x3ac63bc8eb09daf) (w 0x3b0e00780191d85 0x3a9a76cc03d0c69 0x368e38982751b46 0x160c5468d35086d))) (q (q (w 0x8e44984d358292 0x110c60f86fb18be 0x272c00d8a030012 0x1c8438d8c1113de) (w 0x238237dc2751dae 0x27e2608c8ef0efa 0x3882753c9930efa 0x1df443a80090cde)) (q (w 0x368c5af8d350df6 0xe145e287150676 0x5241c782751da6 0x1cd438f87191d4e) (w 0x1bba37dc0651822 0x2dec72a8ecd1c7a 0x2294367866f1afa 0x1c8438c86fb1866)))) (q (q (q (w 0x2d4402c47359dae 0x1cd47214b5f891a 0x1bee39086fb12ca 0x139c51f87131cf9) (w 0xe3c13a86cf0cde 0x1c7c032871911da 0x1bec74686fb1dae 0x3a3461944e79dae)) (q (w 0x139e76b86fb09ce 0x1bee273871d0ef5 0x3af43908e1112d1 0x28145d8806511e6) (w 0x196273871d0df6 0x139e08881250b8d 0x129237dc1231661 0x9e2018c031007e))) (q (q (w 0x10441c442798c26 0x222a13dc73104f6 0x21aa39ac1070226 0x2222598c1070226) (w 0x3a7a608c1070226 0x1c4c1c28e0502da 0x9d4398866f0cae 0xf344a94d35871e)) (q (w 0x30e45da4d199a32 0x2ed62218ad1146e 0x246a61cc0890389 0x2c6658c893d0786) (w 0x2c3c4a983d71235 0x368e21b8556961f 0x22fa39ac1170e69 0x38460228049182e)))))) (q (q (q (q (q (w 0x21c2239c4df08e5 0x1dcc5044e3d8226 0x267276bc77d1c87 0x3b5c4ca8edb8ee2) (w 0x42408c85c69daf 0x42408c88749dbb 0x3b861e888f89dbf 0x6ea733c04b1ccd)) (q (w 0x3a941bf4ee38406 0x80c75f4e779cee 0x5ca75fc1731d4b 0x22ba772c0670412) (w 0x306c2a348af8872 0x18c0898ebe9dcf 0x3ba608c83629d7f 0x3bae122825310d5))) (q (q (w 0x3bb612282531115 0x3bbe122825310e9 0x99a778c1070035 0x3bc2779c7830fb2) (w 0x94c00d4ef18226 0x9c414b4ef5848a 0x3afc188824f1def 0x243a77cc00900c6)) (q (w 0x23ea77dc94b07a2 0xa5a77ec3c50782 0x151277fc2431652 0x2462068c50f01a2) (w 0x36e45de4f018b6e 0x13346a14f038e2a 0x5dc0608ad2899b 0x3c16399814902f2)))) (q (q (q (w 0x128a783c3e706bd 0x3b8a784c4570ce6 0x13fc2544ee38316 0x3c361f5891a9e17) (w 0x5040bd80c915a5 0x129c22d8add19f6 0xe3c33b8b090952 0x8e43c94f0f80da)) (q (w 0x19e47854f118886 0x151c23889c69e17 0x19dc2534f13995e 0x2bd278ac06d08ae) (w 0x9d4398866b18ee 0x31de08d887495eb 0x2ace559811b086d 0xc740a28ad31b3d))) (q (q (w 0x5e278bc38f16f6 0x14d278cc1090282 0x1341228df9086a 0x4740bc83631c5a) (w 0x9146ac85329e37 0x18c025811d06c6 0x356478c8f1a9ab3 0xd3a78ec331071e)) (q (w 0x110c5534f1f8472 0x2ea422188e49e43 0x3c8e117862291cb 0x251a792c193037d) (w 0x44c5b94f278666 0x3ca601c846896e7 0x3cae022804706d9 0x251a796c0ff14ad))))) (q (q (q (q (w 0x383a4a3c3331dba 0x9641b24e0f8e1e 0x63c71480169dbb 0x1aa445b4e298682) (w 0x51e0a3854e9e5f 0x247a798c3f51591 0x1c5a799c937078e 0x3cde3098f35867e)) (q (w 0xed422f82b1001d 0x1c5428985150872 0x31da158c69107d2 0xc44720445f8216) (w 0x5e403689ac98ef 0xe4408485190286 0x3c961f68f249c83 0xa7432b80531cc5))) (q (q (w 0x337e0778cde9cc7 0x3ce61c8825506bd 0x21d269dc3911a75 0x34be5658ab91a5e) (w 0x2ae44458eed18b9 0x345279dc3911596 0x112c5898d158202 0x8641344b138202)) (q (w 0x2f4632f8bd09e7b 0xd9a581c60b1605 0x340c69e4f3f849a 0x2c0e3378b029a07) (w 0x3c6a720c0111c81 0x3c6a7a0c3911ab2 0x3c6e08e8d5914e6 0x6a7a1c6650cf9)))) (q (q (q (w 0x4241b14f459572 0x3bd41b34f47866e 0x3d2e56c8d669e93 0x345e0778d1719bd) (w 0x2112550c11b1541 0x21127a6c1090232 0x2b2c55c8de118ba 0x4546e84c5d8722)) (q (w 0x269c5d688e29ba3 0x16a218c431085a 0x9d45444f4f8f42 0x3d4630686329513) (w 0x69a7a9c4490a55 0x61a3e6c7cd00e6 0x1eca7aac5090a16 0x19123d9c89b0636))) (q (q (w 0x2b2c63c4f5785e2 0xe2c4044c7987e6 0x198c2174f598662 0xd82217c48b0922) (w 0x1e2245c3310716 0xe2c6544079803e 0x38145bd82968923 0x17062e08bde9953)) (q (w 0x15427adc11f1111 0x1bd27aec519029a 0xe42334f5f8d6a 0x3c1e1998f069ec3) (w 0x245a7b1c38b12d5 0x92c5a14f5b9eb6 0x3d960ff87aa9687 0x20da7b3c33106bd)))))))) (q (q (q (q (q (q (q (w 0x3da6126824504a6 0xbe017803d1a11 0x149a557c731155d 0x217a684c5070aba) (w 0x19846a74f6b84a6 0x3db66d8861e9a9f 0x3dbe283855b0f11 0x27226e8c24d1ba1)) (q (w 0x2aa27b8c475189a 0x11242924aa98cf2 0x9144444f738b7a 0x184c71685c69eeb) (w 0x38f60838e3c9eef 0x2aa26a3ce2f1a8d 0x9b414c4e2f88f6 0x3dee23d84a49ef3))) (q (q (w 0x19e45bd8dc70155 0x52c0c480e09b8f 0x371c13882988297 0x32520c4c67916f6) (w 0x1d411d8055005a 0x1bd435486d8805b 0x2bdc23640758de6 0x33946748bf095ef)) (q (w 0x2045854c9591fa 0x33a60c781be99cb 0x3d6a0e0ca270381 0x6ea7adc917021a) (w 0x22c7144f7d8762 0x9641ad88771c12 0xf9448e8691192a 0x9645f84f7f91fa)))) (q (q (q (w 0x6fc1068b0a9f03 0x32547bf835b0326 0x22941f783330d22 0x3c740435b923a) (w 0xc846414c95802e 0x3d960f98f649d03 0x185a7bfc693177d 0x1ccc5cb46878d0e)) (q (w 0x170637f85c0972f 0x3d9e7b38ab91ed1 0x23fc6e8c3911ba1 0x3e0e1e38d191e66) (w 0x5727c2cbc5125d 0xdc27c3c1f701ea 0x53c0554f8999ee 0xc9c1a44f8b809a))) (q (q (w 0x3c327c7c0ef1f1b 0x19c14b4f0d87ce 0x1afe30586be9f23 0x332a7c9cc791e4d) (w 0x135c7944ccb8662 0x38de3588e369e53 0x9e271ac6b91c69 0x1ca430842798e62)) (q (w 0x2c963968b248c23 0x3b32754c72d1d51 0xce413d4ecd8e56 0x3d763998f5c84f7) (w 0x22e271ec1151c79 0x199c41648b980ca 0x38b61c88e2c905b 0x3c62714c3e91c51))))) (q (q (q (q (w 0x1c8c5ea4f19871a 0x3c2e0358f0a97ab 0x11ca5bbc58f16ed 0x1c8c7b744738092) (w 0x52e19e814a9edf 0x353a4dcc0651371 0x1944de4d4f8e46 0x257e1e2895e937b)) (q (w 0x3ae23ebc7270fad 0x1cc471c4eb98e1e 0x39f61c78e7c9c73 0x3bfa6acc3911ab1) (w 0x2475f4eff8026 0x34be1c88d2e9d7f 0x33a268bc3271a2d 0x1945ca4ce987d2))) (q (q (w 0x35060328d40972b 0x3b52053cdf7014d 0x247104ed58cd6 0x39ee3968e7a9c43) (w 0x1802668c00919a1 0x1c8c78944338866 0x3c4e1c88f1a8c03 0x3e0a03cc0af00f1)) (q (w 0x37dc6544f1b87b2 0x3dde3858f769953 0x1fd2016c4470059 0x3cac5ac47f58e4e) (w 0x3cae269875696b3 0x29a73ec72d1cf9 0x1cc476a40a78672 0x38863988e209dab)))) (q (q (q (w 0x3c6a03cc04300f1 0x199425f4f1b87ae 0x2ed62b68bb4897f 0xb27bbc3911eed) (w 0xd6c47e402d81e2 0xfb41f588f886b7 0x19ae33586be9f07 0x1afe1f683331a75)) (q (w 0xd9a68dcd1b06cd 0x4541c883371ed2 0x642e34d3b9a76 0x2a4c7c34f95801e) (w 0x2d1e1c58b469527 0x1a3e347822b0c2d 0x37b61c587311bd9 0xe227cbc38b155d))) (q (q (w 0x187a7ccc73104ea 0x16445544f9b8d36 0x191a7cfc06d1f3b 0x3dd2024c049008e) (w 0x9741b14f7584a6 0x44443c4fa18232 0x1c541b04fa3824a 0x3e9609183f30a66)) (q (w 0x21c202ec11b00b9 0xfc21a4fa78676 0x3a0e08d8e829f53 0x2c5a13bc27706fd) (w 0x33d27d5c67916f6 0x115c33b8ae51542 0x11a426a82e49543 0x18347224fad9e52)))))) (q (q (q (q (q (w 0x49408888668c1b 0x39ac08784349c8b 0x39ac6ea4faf8a62 0x355e6ab8bd69f63) (w 0x3ece08781210035 0x5727dac6bb0de9 0x4840e24fb78f7a 0x3ebe7d785329f73)) (q (w 0x4dc53688311aad 0x494088801a9aaf 0x3ef635986309f77 0x1e663cc882109dd) (w 0x2f727dfc3e51495 0x7025eec0811efa 0xccc7df41c18116 0x3efe35986389efb))) (q (q (w 0x2a162ab8a850b51 0x3f0638b8341086d 0x2f5a7e1c3f11591 0xf9c3a94fc58652) (w 0x3cde79b8fc09f8f 0x29de2838a77193d 0x3f0627d8f0b15f9 0x3f2638886131f61)) (q (w 0x39ac29884511d29 0x1c2c30784e69d2b 0x19dc12a863519ea 0xc345274cf588ae) (w 0x57421581350166 0x98c5cc4fcb97a6 0x3f361b7837104ca 0x279a699cd3310f5)))) (q (q (q (w 0x273a7e7c331071a 0x364e32f86651b26 0xd8a57dc06d15f5 0x2443c4f239e46) (w 0xb247904fd18022 0x16bc6674fd3977e 0x187c2678524999f 0x3f561e88952899f)) (q (w 0x3f5e47f8f6b1e0d 0x3f5c35f81151a35 0x1afe1c88ab91596 0x2bee1c8867915f5) (w 0x3efa68dc3f31e75 0x8c45c8445388a6 0xd3a4c4c7851312 0x3efe0808b91846e))) (q (q (w 0x3d823d2c7a50c65 0xf5c59e4f6189ae 0xf647ea4b3d9e66 0x38240458e289e67) (w 0x70c67281be8117 0x1d2e3a5852a9fab 0x4347048ce519d1 0x622672c3330022)) (q (w 0x3f4c6ec4e098716 0x29344bf4dd98166 0x3cc45c9891f0472 0x188a7ebc8ff127a) (w 0x3a344874fd98866 0x3f6e48c8911122a 0x3f76025804f0535 0x1c5a112c68d0449))))) (q (q (q (q (w 0xed428e83030456 0x8ae71f8d110ec6 0x14764d588bf1521 0x171a346cf971761) (w 0x9341b248bf823e 0x3b7608f8edc9357 0x30a20cec5a50339 0x175c73c4c2996f6)) (q (w 0x165a73cc7650ec6 0x34fc4ec4fdf8cf2 0xe2c1c14fe189be 0x3f9651389c49fc7) (w 0x1d9c2fb86d3144d 0x30a42cb4fe789ea 0x3fae0418fe995b6 0x141c7f6c1371a51))) (q (q (w 0x3fc609b82e69fdf 0x3fce07d8e810abe 0x34a228ec9d90a39 0x297a7fac1c903a2) (w 0x3a304ca910c12 0x7241ba4ff79c7e 0xdd60ea8ff48393 0x14ec708880b192d)) (q (w 0x13847f0480b8abe 0x13e418d8fb4992f 0x252c7e3897a9c23 0x281a7dacb3713fe) (w 0x179c43e4fe19f8e 0x3f863be8fe08bcf 0x3f847fac77d1299 0x1de47da8d8f0ef2)))) (q (q (q (w 0x16dc0d44fb587fe 0xffc59b8a069fc3 0x3fe63be877913fe 0x3ad27fdc6351419) (w 0x304c5024ffd966e 0x1f0c442877d0312 0x94c1b180e302ba 0x4b40a7814d0b8e)) (q (w 0x2d1c7cb838b103a 0x1dcc6288b370e56 0x5c7ca4c138662 0x10046098ffc9fff) (w 0x32646494c1387fe 0x304e1ff8b371826 0x3fd27fec5090a4d 0x3ed460983ff166e))) (q (q (w 0x28f474c4c139ff2 0x3a9c801cdbf2003 0x258c39687630d96 0xffc7fc8c13200b) (w 0x304e2bb8fb50802 0xf941158edd19f9 0x20e43cd8f87122e 0x147c3b285c3111e)) (q (w 0x4dc2af853b07fe 0x1de420089830666 0x642e18fe69f6b 0x38c7ad8d29056e) (w 0x38fc0d188d106ca 0x3dd421383e50666 0xf9468883b508fa 0x1c7c2af850707fe))))))) (q (q (q (q (q (q (w 0x10044c18333026e 0x1de44b58fb50e52 0x197c1838a0c856f 0x2b0439c843d0cba) (w 0x1efc3e18a37110a 0xadc48b80f51f0e 0x3ed438587291422 0x25ac09b871f0abe)) (q (w 0x275a15bceb10ef2 0x1d8c6df86cb1fd6 0x39e404e820d0a02 0x1cb4468853b0a3e) (w 0x55c7daceb1060f 0x3f9e3bc82b707fe 0x1d942e184911a51 0x3d47f5c3310e5a))) (q (q (w 0xffc7f3891703ee 0xadc38f855f0a0e 0x31a450842b78ef2 0xd8a7f3c6c50d9e) (w 0x3d8c68982551eb6 0xe92803c33106d2 0x1d042d087a90436 0x354c423832f0b92)) (q (w 0x28dc3d587910b3a 0x1de415b89528437 0x131c7ff42b79826 0x1b2c51e8c90865f) (w 0x20e43cd8f868b3b 0x100409b888f11fe 0x3f1c2ce87918abe 0x1d943b18dbf0b86)))) (q (q (q (w 0x1d3a2cecc9907fe 0x3ffe64888478d52 0x2ac035800b1bbd 0x17c40ec85970336) (w 0x1b7436d86d30bee 0x173c2d4874f0ece 0x3f1c51e8fff149a 0x1c3428f8157114a)) (q (w 0x377e29d872908f6 0x1e444bb85c31c91 0x32641ff8a3d1f8e 0x1f343d74e498802) (w 0x3d47c388430f7e 0x229c48f85c903ee 0xfc43c888ff12ea 0x16a43a9817f07ce))) (q (q (w 0x4dc724859b0b9e 0x377c2008405080e 0x32642f2855f07fe 0x16762ce870d0ee6) (w 0x3f1c75a84011b1d 0xffc248459d8b3a 0x28e2248c72d0662 0x20c4694887b01ea)) (q (w 0x170c2488b53084e 0x1c7c2af85070eca 0x167464c83ff0e5a 0x3e1c59388fa8923) (w 0x170c44788390f36 0xffc09b855f0eca 0xadc2488401127a 0x32c43a7459d9826))))) (q (q (q (q (w 0x1f0c44287390cbe 0x157c59388fb1f0e 0x1f360598a4e8f23 0x1674394879112a1) (w 0x10043938137127a 0x167660982b70922 0x1d8c3658a3d1911 0x24ec39683ff1b7e)) (q (w 0x304c15b84910b3a 0x304c15b84911fea 0x1246200896a856f 0xada2cec6170e2d) (w 0x176474d42b7884a 0x25f42008964914f 0x3d42db88509827 0x13dc18b89249bbf))) (q (q (w 0x3a0421382e689ef 0x3926212857701f6 0xadc72481371ff1 0x3ac275ac77912d6) (w 0x3ed47fc4fff966e 0x1de475a83ff02ae 0x260c53b89d09f6b 0x13541da8a0d094a)) (q (w 0x1bd41fe82250d66 0xa2c14682851c22 0x275c09683830712 0x1b3c3658d2908f6) (w 0x36fc73c85010b86 0x141c50387650ec6 0x3fe40fb877d0a76 0x3ad43968fb5122e)))) (q (q (q (w 0x3ec032834507fe 0x1de42bb88d1056e 0x121c25289d08517 0x1ce423d843d0cba) (w 0x21f436780531586 0x2fbc73c85010f2e 0x3ac43f48a310ec6 0x3fe4641853b084e)) (q (w 0x1c3c75a83391a32 0xd141ff828b063e 0x234415b80fb00ca 0x2e82145c7790aee) (w 0x38d459484f91c3a 0xed415680ab1c7e 0x1bd227cc3b70316 0xe0c1c4828d050a))) (q (q (w 0x293432f8a02851b 0x28f474b4a778e72 0x1d943b185d90d96 0xffc1458b370e56) (w 0x29344fd4ba18efa 0x1ce457789fd0cbe 0x1947408a3110fa 0xa2c15b83ff200a)) (q (w 0x2e862bb84251742 0x8e470ecd951729 0x1a4c35c865f123a 0x25a4526874f12ce) (w 0xa2c15b83ff15de 0x1adc1974eb58abe 0x3ed619c86cb0e5a 0x8927fcca7f1cf1)))))) (q (q (q (q (q (w 0x3cac802c9a507d6 0x3fe42ef8e9703ca 0x1b2c3b28fb5051a 0x1cb419c898f0ec6) (w 0x3cae5928ea9050a 0x3cac2d29005076d 0x1d9419c8ea918a2 0x2e52795c72d0ec6)) (q (w 0x8e443383230cbe 0x322c007801712ee 0xa1453f86b718fa 0xe244c78e7904da) (w 0x2bbc3968c510706 0x3c2528818850b 0x1adc36d8483087a 0x1d3c69f8ac10dba))) (q (q (w 0x1fa402988310f2e 0xcf46418bef0fc2 0x3ec032831f0676 0x3dbc4e543898abe) (w 0x1f84146883109e6 0x281474b8c9f0d6e 0x1b2c1c4828512fa 0x3cac577847b0ec6)) (q (w 0x1d942e18d29025a 0x141c032855f0e5a 0xa163b9853b01f6 0x280c518865f0fc9) (w 0x25f45028a4d193e 0x2bbc79582850b9e 0x170c694812d0a76 0x157c3b9872d0eca)))) (q (q (q (w 0x3ad407d850700ca 0xadc1ff8ff30efa 0x109c2128ba10516 0xa2e35b8386850b) (w 0xb5c1538239089d 0x68c03c87cd05a6 0xf041a282bf07ee 0x274c5a28a1280f3)) (q (w 0x173428b86650cbe 0x1adc3588e25141e 0x4b439c874f0d52 0x21f45e185771c92) (w 0xf441908c831462 0x2c9c48c8fc712aa 0x10044c28779142a 0x2e8c142877312da))) (q (q (w 0xa363b982851402 0x1de415bc74f1429 0x393216bc2850ee6 0xe263328739146a) (w 0x315c4e98665156e 0x113e34986b1141e 0x1adc157c6a9055e 0x1dcc3bc8285142a)) (q (w 0xb5c34687cd8aee 0xffc14683311402 0x285464c891901ea 0x2e8c14287730ef2) (w 0xb5a146c773050a 0x1945008a090f9a 0x1dcc146895501f6 0x3e62146c77d050a))))) (q (q (q (q (w 0x6a2346ca13025a 0x28520d4c1f701ea 0x1de414287cd9932 0xa143b989190ee6) (w 0x4346f0835e946b 0x2d16198848b0716 0x1de414287531429 0x18244394ba18ee6)) (q (w 0xe5c00f80af00ee 0x6a40d6839b030a 0x1e6c3e78f8702c6 0x234c6118825105e) (w 0x1dcc14289bf13d2 0x1c7c07a837503ee 0x100c14685070abe 0x2b040298db0803f))) (q (q (w 0x28dc27d867902c6 0x221c43e89d30f36 0x197c2ff873917c2 0x14ec7cb8a1308f6) (w 0x1de198871f0abe 0x29343a78a0f0d26 0x25b400f85b71412 0xfc44c289390802)) (q (w 0x7dc07a8ba107ce 0x1de450a83ff146a 0x7e14682850ee6 0x3434098848700f1) (w 0x5745d684cb0e72 0x1f7443e842717c6 0x1f9c51887c30f2e 0x100c64f83230fd2)))) (q (q (q (w 0xfb41fa89851272 0x246416b86931742 0x1de450a89e911a6 0x255407d8375137e) (w 0x141c2af871f003e 0x1e61428773051a 0x29847c38b5b0d19 0x2e4c3f487e70f86)) (q (w 0xfdc50783390472 0x1a4c35c86b11272 0x3fcc4b68ba105ae 0x255403c81a303ee) (w 0xa1450a83ff003e 0xa342af87730ef2 0x1e61f98b44803f 0x196a00fc425003d))) (q (q (w 0x1de448b40af9ffe 0xa162e98fe48353 0x234448b89ff1676 0xa3620b87791d62) (w 0x1a4476e8c8110ed 0x35dc14680ae85af 0x32cc74d89d6851b 0x1b2c20f8a2703c6)) (q (w 0x1cac46887610612 0x3ac41bacb370ba6 0xe543bc891713fe 0xd6c16b428d851a) (w 0xb5e48e88fd0666 0xe5e65685970be9 0x3fa21cdc679147d 0x6cc15980ab0a02)))))))))) (q (q (q (q (q (q (w 0x3dd41b28f5b035e 0xedc1da8d110316 0x6ce199891711a2 0x21ec39c865d147d) (w 0x170c3af85431062 0x2cec51389c50567 0x141c28f81b3082e 0x14ec739891711a2)) (q (w 0x289c6aa8cba8367 0x1d9c57786d31422 0x2ffc508440391a2 0x197423785fd0c7a) (w 0x94c04681c48997 0x18266598365049a 0xe401b865f1ff5 0x2ffc44481c51422))) (q (q (w 0x18243898335066e 0x1bca304ca470cba 0x58418484851972 0x18240f68a2715aa) (w 0x1cfc3a085c101c6 0x197420184cb0fea 0x21ec60b873908de 0x29b451b87c30fa6)) (q (w 0x2f5c2e187ef0fe6 0x6cc4c1832919d6 0x39cc09b8eb10efa 0x27944dd891712d6) (w 0x141c2af877911a2 0x7c0ab828d0a76 0x20e0418c7e8367 0x20a146c38b1bed)))) (q (q (q (w 0xcc414640838972 0x18261268e5a851b 0x182232dcf6906bd 0x3dd41af46098662) (w 0x1de448b8f631902 0x6ce0d983690662 0x71c27d8b4b083d 0xc34242821b13a2)) (q (w 0x1dcc5378161061e 0x1f0c3f787f90efa 0x21ec39c865d0806 0x141c390854514da) (w 0x2f5c3f987d3026e 0x27fc1948ceb0b86 0x26ec4c18eb106ea 0x15dc4f288cf12d6))) (q (q (w 0xe720e3c01f122e 0x20fc15287c7030e 0x7cc0ff85c90436 0x1d042e080e9038e) (w 0x1ce426587f50e7e 0x28dc3e9887b0a8a 0x1fbc3f98a6d0ff2 0x141c09b8bd719d6)) (q (w 0x7c3b9837513fe 0xca43908577122e 0x26ec4c1877d1d62 0x24dc4f288cf12d6) (w 0x1de448b83e507de 0x1acc33986ec838f 0x3ac4468828483e7 0x23446fa89ff1d12))))) (q (q (q (q (w 0x197c65e8a3e8437 0x354c64e42858cba 0xe6c2cb85f88997 0x99c09a8fe70566) (w 0x55c26587d90f56 0x26ec4f288cf0a3e 0x140405685070a76 0x21f451b887b14e2)) (q (w 0x1c7c2bb82850e72 0x27143498a248bf3 0x2b4428086030c42 0x29fc14a80cc8d1b) (w 0xb44167869300e2 0x1a342fc830d054a 0x1ce4443887d0fbe 0x307c5bd8501050a))) (q (q (w 0x3ac45138307083a 0x283438f8df511a2 0x3dd4067822f200e 0x14ec6898f5b06c6) (w 0x260c1f789370436 0x55c48b857707ca 0xcc41b48f630e5a 0x1c60d981c70ef2)) (q (w 0x289a0d9c4150701 0x4346748d11082e 0x23043488edd10d6 0x3dfc4fd41c78666) (w 0x1b4c7f28b3a8437 0x1722152c7610eca 0x63c67242cf83a6 0x15c02a8fcc85a3)))) (q (q (q (w 0x1a3642185c88bf3 0x13ec6628b4b144d 0x3a345088ba913a2 0x15dc39c865d11a2) (w 0x1f5c51889ff10fa 0x19400f896b1d02 0x2cdc4ff47c792a6 0xc8c4c18415060e)) (q (w 0x28343678a88860f 0x1cb45d486651422 0x2ac2378d6e8fbb 0x17dc2e185d70a82) (w 0x27fc2838ac1087a 0x13ec5a58a27198a 0x197446887dd13a2 0x1e5c43e85770e72))) (q (q (w 0x1f843f48a311062 0x1940ab83071906 0xc1e4a987c701f6 0x181432286830439) (w 0x245c1838eb0843b 0x3932038c0710ef2 0x23fa183c6651602 0x7c5eb8fc70652)) (q (w 0x326451c887b14da 0x161423784b48c0b 0x17fc32f89070c86 0x1f1e47e8721060e) (w 0x10ac7908fd30f71 0x354c2c28f65120e 0x11bc1328263096a 0x190c32280e901f2)))))) (q (q (q (w 0x244c2ff865f0f8e 0x3f6c5c486c5149a 0x7c0ab8605121e 0x242444c89030bca) (w 0x221c401887b14e2 0x28e443e8ad1146e 0x1c464c88fd0e42 0x32ac3a740f98ee6)) (q (w 0x3b440358f7a896b 0x36fc20e8c1f16f6 0x10f43a786b7070e 0x2e1462c890f1586) (w 0x13ec3968679051a 0x326425a8307120e 0x2efa25acad1146e 0x3f6c52689131602))) (q (w 0x2c0425f46058bca 0x29341b18913045e 0x181438f83310716 0x326451c887d15a2) (w 0x173c5b846058ee6 0x2d6c1c389150f73 0x3e3c6930d6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,46733606772761),(22,257522057164194992526507319301),(23,8560302678878136213637),(24,8560226109437932511365),(36,13208400238713586335751),(44,1188963496839159812),(45,1188989885118226436),(46,65289853400915678338359429),(47,1044936280230731909),(50,974901),(52,65289410679056260041703569),(55,900803498022609028),(56,77078318542287465982689305),(58,76776124642991820974194862),(59,23203847585107927143331863466010068433858187173908),(60,9372085500767638888574),(61,212522434562944746281378621978594027842483066687766532),(62,56825417187140972093513861),(65,507612242483531835203894091921),(69,8043622684385975894163),(76,14942214005766452543494),(83,9076640358562769715344),(84,93696104699460626340290579),(85,95668115996806),(87,1148556456195964993),(94,6530868064355559309457),(97,1044936279761125521),(101,130857723297937),(104,103367511405016790553763859),(124,42373706358469896404109479706653589529),(130,1703885830509216145507382959587332),(158,10256777031044749778962),(159,66195256380948201331654803),(163,8191327264457341788313),(165,7748456757111532191891),(168,819742003801809042),(169,963857191877664914),(170,4381530368342877960579801465110664),(196,7416419880578997010566),(204,8080516166485946712196),(206,122606016749714),(212,138548934615068),(217,77078097640791172657332390),(224,557134982063435866618056622214),(227,5172571586633322546657277053739094),(228,10330573032681254363156),(235,129660762420795607546544150),(249,1071982619355881673),(269,881484945238682047069211500617),(270,21344340522237092422849295925469253771396302818384534919233540),(274,131403183644839),(277,42374132368309108652925001629196189853),(288,1393944955634238029669111417706056277599240196),(292,6936791021115491508372),(301,1044961019779457187),(307,1324087980348203042),(308,1324114368627269666),(315,7010591510958125113494),(316,1044962120432017571),(317,1040434330542137494),(318,1035927981531652258),(322,77078319172835398575267941),(325,9335119983066211385372),(326,135252212621447),(338,77078097811948849486602374),(343,345768926434528390913683139034982807937044),(344,534854480056560543610554261638),(345,42373706459984004153907693842227413014),(347,139653815451772),(359,12913288357932669026327),(360,6936818044362523123859),(363,557129844091845049484797378588),(367,846786653429897556466059370521),(371,11400484171913575448596),(383,140204242755751),(385,131403183644834),(387,107606942871138355810738196),(407,1108014165824995506),(417,74357571964423071751127220),(429,557129541786603169532665495580),(438,1396149973036613654),(442,631425590664182871192539209852),(447,855785096552431766),(451,1053962173263609884),(452,841834894010688850359902347284),(459,8302034749948547039384),(461,130856984846481),(486,138550947848245),(513,3813774558838241873523819301014431025531904025),(517,119686534117683002794442758),(518,1143949493952536631),(519,2555776748051376657561661292544006),(529,11437373172956055117849),(535,812187196472522363137763606536),(536,12544740816812287483957),(537,250093812170447533423001124868),(538,887298196832829572),(539,109412279795844),(540,950348591616016516),(541,1022406185653944452),(550,11953868503918762827780),(551,345768926434528393029709151730205473808404),(553,1044961021390299300),(558,1053968221517553861),(559,959355791340642368),(562,1026937276964864197),(563,954875284611965060),(564,1026932878649892996),(565,1026937276696404100),(566,1026937276964839556),(569,3763460089245669244944),(570,15436677319),(572,14362935495),(573,15436792007),(574,126456052408487),(581,103366375415956),(584,9297978736455878959163),(586,959382182841344148),(589,119311374540937),(601,269902968788186869195566759980),(602,8458396230615642060442910253613076),(603,923326993851793540),(606,9076798001593970114583),(607,4353918045686252249124),(608,986377388634980484),(609,1058434982672908420),(611,128657491853447),(613,534980375038277396597455464525083279769606),(614,269896318663066720822047588356),(615,59157542089216055076426124762620207172),(626,1008921229187940496),(627,74356797034524494475206790),(628,16980475965),(629,11364333889856737673236),(631,1513262256791060496),(632,138553900974145),(635,68009641297603818190635141),(636,34065321515335141681730672470208323708),(641,1004400035360940166),(654,529870376669163829950157144080),(656,107598235323379625314517013),(679,999917878962077846),(682,77077323008153811294593158),(690,84628386433217747979804692),(696,93393098625440303915671572),(698,102762421292397422382063641),(718,74357572018479463029686434),(736,3791295484243229327861710183860627337149382676),(739,9076599814069012185220),(740,12913288357932669026334),(741,12913288357382577635358),(751,1008928926708973726),(752,1144037465621479582),(753,1144036915530088606),(755,13909259411126936436756),(764,421969743184182852091291874797111784710153),(768,846815067318801235305653002262),(770,5132006758056585673685805776248860),(772,103366375415981),(774,129208187396260),(776,1148547113099509926),(779,1053968771944571042),(790,8597142120531693445268),(810,1071984270166769830),(812,1071983719337238694),(813,6936804533563976466476),(820,1040457422299799716),(821,139103724937389),(830,13134581738870691110980),(831,124826092412250233525387314),(835,1067479570826682530),(837,1108016915744964786),(838,14757962765303624187934),(839,126459139874987),(840,102815948365981),(849,247607956756579826726766428164),(862,16980418765),(863,9334899277543049216028),(867,1648386740300103726),(874,138550679445558),(875,77078097838972648086167718),(876,1144045712696983726),(893,972895731307683997),(900,15938536383717355175986),(922,729669461565677652),(933,841837009667708115662812979220),(948,1148553160682094782),(957,15435874401),(959,74356870862036485904154771),(960,14352044320389790793794),(961,14499438098204019703812),(962,14647012050793696116740),(963,9408740302525538148403),(964,846786653983331405525146026057),(965,14794766178158820032578),(966,14610172612439680614406),(967,15089733908562725355524),(968,344396829679517111073086226653597562773526),(969,31435797948646748888268820),(970,3449141),(971,3514709),(972,237708971168674583382570696710),(973,3547417),(974,1400684362211303512),(977,3252489),(978,71335183677961896250147016),(979,140202632347720),(980,15385134061506068627506),(981,14462598659850004201478),(982,3481929),(983,14794640053176776130566),(984,3481959),(985,71333523263800539251712134),(986,1703885825068828578298268649308164),(987,3219733),(988,1148553160413683931),(992,3449113),(993,3514649),(994,1062977069368271013),(995,484604464769840784025984175975748828692508),(998,1144013821691543676),(999,3547421),(1000,3514697),(1001,3514711),(1003,26297272802366881110859801),(1007,3547437),(1009,2531609),(1010,228706338275416),(1013,113944653095951862753304596),(1014,170981977817176),(1016,31435871731112846156939289),(1018,302086991478316143573624832025),(1019,3383611),(1021,127558718357677),(1025,3547457),(1026,3187055),(1028,1139511872942653613),(1029,4353823461293957480455),(1031,19608344260406572436250161416688418884),(1032,2190757759251544668352068463411268),(1033,14499618272979467206722),(1034,89070240825423),(1035,881506399244266231986502672420),(1036,900808995714924616),(1037,14610298737421724516418),(1038,1107989974287311011),(1039,15053020595190753755202),(1043,292185284737256998297772924948),(1044,3449173),(1046,15504023725),(1048,3383639),(1051,774708206148550700),(1053,1139514621720625180),(1054,1139514621720789020),(1058,1144003375592931454),(1059,2072811),(1061,3514721),(1062,1026909785281298532),(1064,468424944620576788),(1065,20771662145633012960815346511126167597),(1066,2924885),(1069,3088695),(1071,729668911339962396),(1073,8449410519962276364451),(1075,1035916984536039526),(1077,963859390498111574),(1078,13540261456164526620678),(1080,810737003167514676),(1081,15237560108916392214578),(1082,89070240825408),(1083,819744202422255670),(1084,729666712316706840),(1087,3449209),(1088,7261687008676477116619468741296198),(1092,1134996176338190460),(1093,954852191243370580),(1094,3416445),(1095,12617996332616766644249),(1097,93394020850040255082283034),(1101,6899906537417474179206),(1107,140202431144090),(1108,837765198806908986),(1111,7859042639913562456196),(1115,1053962173800874068),(1116,1396149973036736534),(1118,117111143162004),(1119,609121209789515216922422165638),(1138,463926292661215268),(1154,1112493574183149722),(1157,855786745685713050),(1170,7674638256168252833925),(1173,8707709976289488380037),(1184,1148521271623344298),(1187,626472015716219764208684966022),(1196,1067470223769706644),(1197,15436914790),(1199,26296534919090384597655577),(1208,837758600931737658),(1211,1053962173263855674),(1220,8052879221495280024446808461721604),(1223,9076847527444163739798),(1232,986391134744920196),(1234,1148520721598988442),(1236,1108014716319056050),(1237,846776247694762132),(1238,67103352950441143751065734),(1240,117661167190105),(1242,1144024266716463193),(1244,25691703047370651400871958),(1246,2398342472200383283220),(1248,123159664853081),(1250,123709957603473),(1259,1135035763589218428),(1263,102816485318804),(1265,139104060137629),(1267,7932955736791659724953),(1269,9113493306615820222627),(1291,1031443076219551945),(1292,123159665344601),(1293,7895936130260004798553),(1294,123159665246297),(1295,846844682090604492249562013718),(1296,1040432681274704008),(1297,900819442350571592),(1299,1013405584475791494),(1300,130857723289773),(1301,1031425481885761684),(1302,129755794866248),(1303,1148547663124029610),(1304,3416373),(1305,3088693),(1307,3416405),(1308,25234210844),(1309,16913072200),(1310,2072781),(1311,130857454805137),(1312,71637415132849608745943176),(1313,815249400096039060),(1314,2150158270771006118228631549427716),(1315,105015844192401),(1316,11363649245956354228269),(1317,7859159751647963676829),(1318,2072805),(1319,23576710020813959689478148),(1320,13422567496),(1321,77076068507949713904205980),(1322,11437841596249796960306),(1323,1387141674270367764),(1324,77077212341178725563400278),(1325,1013405584475758726),(1326,963886881912332360),(1327,1764762774112797123438590556241924),(1328,3481957),(1329,1607818055877165076),(1330,2743242137651021540630094790381612419944488980),(1331,3088705),(1332,1053968771944571045),(1333,1062975418490331281),(1334,3383607),(1336,3383655),(1337,118761551200403),(1338,118761551241363),(1339,113648362105147634085527640),(1340,1076490618170753184),(1341,9076798002144061595846),(1342,3547445),(1343,1062977070509195409),(1344,1108009767845666994),(1345,9076798002144061595798),(1346,609133602792038000836243538072),(1347,3088743),(1349,959370087072440467),(1350,968391031162069145),(1351,609131183648982553635815882898),(1352,2150158270771006118235229424582662),(1353,19607898000342084483055836563415179286),(1354,11474271148208413655060),(1355,2393542229418190908026593388707860),(1356,64382716314358482300223624),(1357,128106527227976),(1358,12544222866020157857812),(1359,7859114700806403817619),(1360,69218973125754595333841030),(1361,123709353959584),(1362,954858789118541908),(1363,1603338098971279396),(1364,1013428676904665224),(1365,101715093749812),(1366,1026920231916568620),(1367,1040435979876753586),(1368,13909241395078958186516),(1369,4320650957624447180485462869581960),(1370,11878793260),(1371,187474652233816),(1372,846777897163366547),(1373,7859128224799693914259),(1374,56524034354523949080150150),(1375,1139538264174698669),(1376,12544177830023884120084),(1377,1531271707766587412),(1378,574473094970082794893887996036),(1379,120411020501140),(1380,16980082861),(1381,103366442524835),(1382,574473093789347045242760659076),(1383,35667149038294789903327252),(1384,3416421),(1385,74355727132375418508853392),(1386,105015240040582),(1387,1396149973036736550),(1388,11400556267445663858724),(1389,123709554950289),(1390,574469467638996418572978274436),(1391,1387138925356941332),(1392,1697886199932551188),(1393,1107986675685154966),(1394,8560320698775009566884),(1395,13135108657825653981220),(1396,13135117733744385458212),(1397,8523368657784919367830),(1398,96716463916148333144834080),(1399,17114652862),(1400,2072749),(1401,609131789255712101706524459157),(1402,8523427186984063484040),(1403,1139536064278995076),(1404,9408668240540568117398),(1405,110513066713241),(1406,8302007725048489771152),(1407,139103791874221),(1408,2072685),(1409,139103724937397),(1410,1062977070912282820),(1411,9408812373323179147414),(1412,8560320675683251806344),(1413,56826413405900393277423750),(1414,125906430828680),(1415,1135006073687121981),(1416,1044936280365121672),(1417,30528623955077411402825733),(1418,74355948493304302486552710),(1419,1044936280432205960),(1420,837768498280669245),(1421,123708548317337),(1422,123708548292761),(1423,1013422629590401177),(1424,124809067012244),(1425,842274297670394006),(1426,1148520721666203798),(1427,16980074653),(1428,97318390186118),(1429,139648446242844),(1430,8560320698773063123077),(1431,846779546565075101),(1432,7895936133009253769302),(1433,118211795460249),(1434,125908511531209),(1435,140202833797310),(1436,139104126533696),(1437,1148522920890466438),(1438,1135009372222005309),(1439,846779546565206189),(1440,77078319019737204460454044),(1441,1062977070777671843),(1443,7932955736241769693334),(1444,2535603290470436162648534027829268),(1445,140203303501999),(1446,140203706007647),(1447,126033652970117782307250201),(1448,99135754527523827993837585),(1449,103367511432038939215175702),(1450,860289793879400594),(1451,554626153516774707917492453380),(1452,421967250557172199599835663569579493425156),(1453,1603340847884836900),(1454,1387144423317872676),(1455,6653284013773808845578436851466244),(1456,129756332368048),(1457,9408879919618525085830),(1458,1044961022799683717),(1459,1531332181040472084),(1460,10470006812),(1461,16912711708),(1462,123709958062281),(1463,17046929436),(1465,729669461565677632),(1466,9408947490659057287351),(1467,959382182840967301),(1468,129208187396292),(1469,11879563398),(1470,120411020501188),(1471,1148553160883445979),(1472,9076811514592278274246),(1473,1108014716520554694),(1474,1148557008972873936),(1475,120410819035284),(1476,140203706294487),(1477,1031443076219551949),(1478,74355727132375418844422291),(1479,262469585527588075253608267780),(1480,11363464594522804224005),(1481,11363577188362316185625),(1482,3837319117087701352484),(1483,7932928714643804045465),(1484,1582191373794443236556237485244420),(1485,8560320698774203957381),(1486,119859250946199),(1487,128655344099495),(1490,968378386040152217),(1491,1693418337990279241),(1492,206715098931273),(1493,257522057164172485525500239908),(1494,102761941677051505598177305),(1495,129757876101284),(1496,17047535735),(1497,139103590695093),(1498,1032473428561996332260836057124),(1499,7221379649562506678158901750562836),(1500,102762421346442267177754649),(1501,102762421346442267177951261),(1502,7969961829224420925593),(1503,13134568225872584286281),(1504,12544200349672563974212),(1505,17047142519),(1506,968375087236694163),(1507,17046683745),(1508,1053944579265757355),(1509,14227873876),(1510,837755296960454709),(1511,31435797948630255207292957),(1512,13208400242012121243718),(1513,217895582757038166813528195080),(1514,13208332683068834390054),(1515,11437373172956055093273),(1516,9076761955752708694168),(1517,7932955736791659724959),(1518,31739131955413126791725489957255676049),(1519,12544339963460102823956),(1520,267426484283635823224025587732),(1522,567041827846105093127747567750),(1523,118211795820692),(1524,1387141124380139545),(1525,11437512780696078565398),(1526,1387144423317872660),(1527,217895582757101217208311382024),(1528,842272647731773588),(1529,1067482319874031792),(1530,972895731307806868),(1531,1144052852273422389),(1532,1062978718635786411),(1533,227807566732857313112256561172),(1534,160630559199384287956843076351652633583686),(1535,1148545463832297670),(1536,14351864145614343290884),(1537,6936754980772258152593),(1538,110513267982481),(1539,127006143783075),(1540,1135007165749575733),(1541,122060489269402),(1542,999868390804242486),(1543,140203236565190),(1544,9297888682611179692156),(1545,8264979114614571147327),(1546,1148545463832297647),(1547,103367511405016791560798230),(1548,15033409600),(1549,3088727),(1550,65289927187904618030112904),(1551,1148522920622030982),(1552,55617339931263982684496008),(1554,17046675520),(1555,1148547111555825837),(1556,62871558931741159854276742),(1557,1693418337990385752),(1558,1148544913942118576),(1559,1148544912532775088),(1560,130855642439825),(1561,14362787959),(1562,123159664336981),(1563,123158724812885),(1564,7564011834922329342085),(1565,1112493574183149738),(1566,228705331486793),(1567,1693418337856061513),(1568,1044961020786090148),(1569,140204243247294),(1570,8670825501388973645981),(1571,102265050865717),(1572,8670825501389309190301),(1573,7969898764533436194964),(1574,8191327264457341984921),(1575,1148547661311639727),(1577,6789122479188067024985),(1578,855787295844180131),(1579,123709958054089),(1580,140202833797321),(1581,74355948502314252198355094),(1582,1144017671593074814),(1583,828757450333233285),(1584,1148548761762906295),(1585,117659959255191),(1586,129208120172745),(1587,1148541614534877344),(1588,108203214782563847118823462),(1589,8032096675049588280127517135863814),(1590,1148547113166889158),(1591,70126147164364328548991108),(1592,13135149190774271000612),(1593,93998336303003415255498774),(1594,140204242878559),(1595,6936818041063988297868),(1596,9334881263144808914968),(1597,139654889193537),(1598,1139541013557887020),(1600,846777897163399315),(1601,11363577188362316300313),(1602,94904624722236330264117290),(1603,128657491853376),(1604,1053962173263806516),(1605,1139541013557887076),(1606,120410617667743),(1607,1108000969000788131),(1608,1053962173263822902),(1609,1008892082800304153),(1610,1053962173263970376),(1611,12618536781614682906703),(1612,16980025501),(1613,12544222869320035377172),(1615,11363577191111498047513),(1616,1531272257522393108),(1617,815240603533221972),(1618,100067638698036),(1619,11363577188362718978073),(1620,74355727132375418844512392),(1621,1139541008322428956),(1623,1540282755446382614),(1624,1139541009933041716),(1626,139104127500352),(1627,11437512782895235981337),(1631,84628054328761381772492817),(1632,140202632265911),(1633,1148542164492017842),(1634,1148541614467653792),(1635,564532698138107373520033136656),(1636,1531274456747122755),(1637,99517815881782),(1638,116561655046169),(1639,12544348970109601751108),(1640,65289041744179733653012613),(1641,102258474131485),(1642,140204243247326),(1643,59489889687644719326815724927050891286),(1644,13134568228071808999492),(1645,9408852898020760272960),(1646,139103724937412),(1647,12544182333623511719955),(1648,8523404677778193956936),(1649,9371666634660507205704),(1651,8523368657784315240595),(1653,28412966877252667945926681),(1654,7221379650771543236788617971671108),(1655,1022435876964696212),(1656,140203504656567),(1657,77078097811945552831226054),(1658,69218973125754596474896518),(1659,14499438109751106387972),(1660,2150185509078721673959301611405318),(1661,887309743919513732),(1662,76169337240737896247361660),(1663,9076622342513851834518),(1664,9335079440773625299144),(1665,68916741679864737452097736),(1666,8412688192243150454984),(1667,972894631594533017),(1668,1531274456680013844),(1669,819743653069250706),(1671,102816686710957),(1672,855787295844049043),(1673,9076761955202818662552),(1674,11363649259700249575429),(1675,3247009800328629886995),(1676,1135009372758876221),(1677,9335007363934375321684),(1678,139103590695076),(1679,118761551454356),(1680,1108012517295702182),(1681,16980418748),(1682,144294678971646624732516993322254533263366),(1683,56826376503412194704334981),(1684,2393557092557860895820887300947988),(1685,1144036915530088609),(1686,2190757759251544686370865824809028),(1687,103366240968768),(1688,9372008967614943248592),(1689,113945612425733335698653254),(1690,8523373152036885569670),(1691,1108014716453273778),(1692,1022571721747150195846537592854),(1693,846776246285312044),(1694,118761685950660),(1695,103367511432038939215175750),(1696,217896187293811511616619069460),(1697,207996898847158477818741964804),(1698,1044936280431190025),(1699,4706088540011644650867130872430725),(1700,1044936279761002629),(1701,3434420939639543337634424304236807586849013764),(1702,9076626847213796245527),(1703,31133566489239492302782484),(1704,124825944703176459411832854),(1706,103366957998189880329822233),(1707,1022574139008421547254860931097),(1708,7969952806080905158793),(1709,4605438757239141006403171110384577788753887270),(1710,118761551708229),(1711,846786653983331405525145952278),(1712,15975276702193544249352),(1713,900816142943199364),(1714,11363464594523139924003),(1715,1387141674270367780),(1716,574464631308614247537274290328),(1717,1032479775680781205898776838204),(1718,226506308231241),(1719,8560226109437932765329),(1720,196270745256024),(1721,35667296643782474791059492),(1722,130855843995824),(1724,999919527893655709),(1725,140204243271839),(1726,17114652831),(1727,846776246755074196),(1728,923341289315139741),(1729,103370499912668569821438037),(1730,1108014716520554662),(1731,12544240881519320178708),(1732,999917328065290387),(1733,982954919004746136508650536964),(1734,881506399096678750456002289700),(1735,123157785092154),(1736,140203236540614),(1737,60453301567736066977112165),(1738,3984965149813752881188),(1739,1139512972387123356),(1740,4381527900317939291022519024656420),(1741,7969822189595405746312),(1742,1040432131048939656),(1743,7969817686545936883848),(1744,7221379650771543236786418746949652),(1745,609133602644441503856929685636),(1746,3837377677628094578708),(1747,64382716314359581811826824),(1748,3837337146331765317661),(1749,3837319117087835594788),(1750,122060488745107),(1751,631420150498008126055739801686),(1753,8412728725739509743816),(1754,138542559174685),(1755,954846687443263509),(1756,109413689352324),(1757,1026937276964839561),(1758,7969822190145161576581),(1759,1148553160010981566),(1760,123709488275604),(1761,117658147291287),(1762,7563885732483294240901),(1763,7416419875631194685574),(1764,8560194574893215678617),(1765,963819254229499929),(1766,1144045712898310318),(1767,11363577191111498047517),(1768,99517413433497),(1769,140204242878639),(1770,65289853518020814125973636),(1771,2072637),(1772,484579206354595946115805658833258627186697),(1773,100617327509568),(1774,1067478470241067140),(1775,3837359664329901973529),(1776,1144013822228578430),(1777,76774648705282250026295422),(1778,1044949476518174896),(1779,1022575349041126888143673925682),(1780,8560320675682781823109),(1781,982944340424173133789904551940),(1782,1040432131384688790),(1783,1044961021926809733),(1784,8560118009301302313093),(1785,1044936280432230533),(1786,1148519072331612335),(1787,1107986675685277831),(1788,950359038251647110),(1789,7859263336088861835398),(1790,9408947493957122343126),(1791,2924887),(1792,2535603290470288584192343247396889),(1793,1148553160883134647),(1794,9076626847213796245663),(1795,4381456082568430915963916080717860),(1796,7416415375879858012294),(1797,1112512817314111641),(1798,1108016365787996323),(1799,999917878962077875),(1800,127557107556497),(1801,1107988325019869359),(1802,70125077064030477544882215),(1803,74357498236005668575838374),(1804,127008962560183),(1805,1112518865903722660),(1806,32644834507274264206811172),(1807,139103992914077),(1808,8560329682330737361029),(1809,1062977070777917636),(1810,1144042962843959422),(1811,107598235323386771469148165),(1812,8043699253277296402579),(1813,828761849185075333),(1814,99517748945029),(1815,8486515702584170848392),(1816,74659729681894429093560452),(1817,999919528229429405),(1818,130306759041148),(1819,130307497607292),(1820,77077544224957612397109392),(1821,16980467900),(1822,729669461565677620),(1823,8080529691580627828893),(1824,8191327264456200888467),(1825,139653009899585),(1826,8486461640143698829414),(1827,9408947490659057287334),(1829,8449455562006669320340),(1830,881516070650823149021578207252),(1831,107606942218116409842016276),(1832,1391671665398423588),(1833,231455117344856),(1834,130857454641328),(1835,1031441424669900933),(1836,846779546632364180),(1838,1031443076219478164),(1839,17047715966),(1840,8523409190730717511876),(1841,3657657088960370072645424077158217897489276996),(1842,1950162546057429028),(1843,905319193217540233),(1844,1035951071812313184),(1845,118761551708293),(1846,140195182403647),(1847,138548934582325),(1848,138550008324149),(1850,126456051982400),(1851,7010591510956984156304),(1852,9408947486808014454918),(1853,1148536114761564294),(1854,1148518522240049296),(1855,1139541563179376841),(1856,11363577188362450542617),(1857,972894630990520453),(1858,1148544913740734662),(1859,1148557008704413910),(1861,1148547662855545033),(1862,140203236532439),(1863,1108011416508842147),(1864,1053968771273293926),(1865,8634058123378244501636),(1866,8634058129976388632777),(1867,1053965472738410592),(1868,1053962173935091798),(1870,1108009767576944787),(1871,8523224525001167274118),(1872,13135149190774271000644),(1873,70730720768154582065520804),(1874,783714856385847430),(1875,15034138710),(1876,1148520721598955670),(1877,1148545463832068262),(1878,4706083583113257583043781168529540),(1879,139654956302436),(1880,16913268801),(1881,140203236311206),(1883,139104060137645),(1884,8560329682882506678448),(1885,1053967671761666148),(1886,15436791927),(1887,6789185531782209126533),(1888,534855083523274098506038673542),(1889,1053962173263577112),(1890,954865381221572661),(1891,16912228416),(1892,2064481),(1893,8560320698774472695972),(1894,140203706245335),(1895,9408668240540568117401),(1896,1148544912062808209),(1897,1040435979809398934),(1898,8523427186984063516806),(1899,2080992),(1900,8560320698771720806533),(1901,17046446144),(1903,815240603264786496),(1904,6346382558636177530924),(1905,56826413320329801267052684),(1906,6789108968389319229585),(1907,113945612353666944493731862),(1908,6789217068525211033733),(1909,963869837133758550),(1910,954862637879017556),(1911,99516876472384),(1912,8264871014483444801632),(1913,163424407381511107640194809860),(1914,1008905833407463520),(1915,6789226074625692434568),(1916,55617339989812977199136901),(1917,7896017197248293642301),(1918,810733699196231739),(1919,6789181033131055235208),(1920,9371648620262064889941),(1921,7969961814379738636420),(1922,65289927187904619238072468),(1923,1139513522411446436),(1924,8449581680390435315910),(1925,118760746303633),(1926,1139514622123343916),(1927,609135718301478805002182140038),(1928,257522056795314169642618298388),(1929,972894629648547993),(1930,8449581680389965529241),(1931,609131788074976354254218920070),(1932,7969817698090406273160),(1933,9297996766801333592125),(1934,972894629782790297),(1935,11363649245956354187284),(1936,13134545706773861965860),(1937,7220993435544912735908521325641796),(1938,9335038892430503157908),(1939,1139513522411446420),(1940,125357748953229),(1942,11363577188362450542621),(1943,9335119974269716103252),(1944,16979959965),(1945,1135006066506440733),(1946,1108009767241474211),(1947,74357461319990725920120964),(1948,1031427680909017241),(1949,954866487243513940),(1950,1324114368627269669),(1951,846777897163530388),(1952,7969952806080905158802),(1953,13134581738870489555012),(1954,554653963902589310454398484576),(1955,828761848245592211),(1956,67706782702952795746746464),(1957,257522057164172482776452735012),(1958,9371761230047717007486),(1959,1765450637421649924),(1960,1062978720246833316),(1961,102762421323925919114043412),(1962,10404346509172259651611),(1963,886400735498763035597200678959),(1964,139100503318701),(1965,9297974253752610160668),(1966,999917878961954963),(1967,1044961021591421101),(1968,116561655931021),(1969,1135008823070654518),(1971,6936804534663689478188),(1972,99516876472364),(1973,6678464537692285845532),(1974,59155351846500615702434801537751228514),(1975,12618036868861838139465),(1976,569519521424157798756376035400),(1977,102762421305909871135793181),(1978,1135006622973837436),(1979,69823841719803698333499526),(1980,8560118013149794566307),(1982,959369537115160733),(1984,842272647731642501),(1985,1139514622123278364),(1986,55617339985314324970913836),(1987,84628054382822719511273494),(1988,7971754532725210340484412470247428),(1989,968374536876777616),(1990,1387141674135879699),(1991,1387155418501259283),(1992,6789194543930004414609),(1993,9334894775594569146392),(1994,74357571964423071213961350),(1995,1040435979809628338),(1996,1040435979809603734),(1997,107599010100150317097787460),(1998,1013420430365761672),(1999,123708548628633),(2000,8449437547608159756421),(2001,7859128216003466666008),(2002,9335025395926883016861),(2003,6752319077326712242228),(2004,887299847174111366),(2005,7416419869583477899398),(2006,564561111473924030507882152068),(2007,7969952822022750052486),(2008,7969952822024025161862),(2009,8265100700813488201824),(2011,15200513451097743081492),(2012,7859159740101682102405),(2013,8265100711259184210016),(2014,1044961022799618244),(2015,11363577188362316259333),(2016,8302007721203017679000),(2017,16980025517),(2018,11437373172956323569689),(2019,16980074677),(2020,8523418197930777419910),(2021,16071096903453038107502205804887647244713402602766030881325060),(2022,421969743184182849975524084990973204103172),(2023,968378385771700377),(2024,89070643503128),(2026,465521978621190066574122451078),(2027,6247608611806284715780601983238169),(2028,484579372508107798630940965591815636959236),(2030,127555161325703),(2031,1049458024551973016),(2032,703179261901438377002587602964),(2033,9076653868811761893526),(2034,8302034727954623373446),(2037,347119587136386251913659257686728942755860),(2038,2393557092557860895833532154454036),(2039,2393557092557860909344331036565524),(2040,93392766584030482925821972),(2042,123157382438964),(2043,579417600612967842296559280261),(2046,12544200351321898524692),(2047,1148556457874538561),(2048,1139539363216670806),(2049,631425893670486615781178589270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480438,get4 s2480438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd423d82910949 0x94c57b87c71d16 0xd8c4898b85045e 0xcc41c58a4d0cf2) (w 0x241c3968c5909f6 0x147c25a80e30c0a 0x326451c887d15a2 0x107a07cc0f900e2)) (q (w 0x1c9c6ab429183ba 0x18163548c8a896b 0x1c23e3c6a91d2d 0x1df448847dd9932) (w 0x3e607c87dd0fdf 0x1b4c36e8a270bed 0x157c3ce8bd68fbb 0x1c64394894b12a2))) (q (q (w 0x173c3ee87611d9a 0x32c451e86a91912 0x24f4194874f1142 0x23ec00f893b164e) (w 0x1d823cec0f900e2 0x1aa464485cf0fba 0x1cb43a788a1147a 0x3e447d80710f3a)) (q (w 0x145c2ec8a848f3b 0x3e43ce8ff48ff3 0x1e7653c876081f3 0x1e72512c72b0ba6) (w 0x28f435483430b9e 0x107a3cec74f164e 0x77451ac7610612 0x1cac59b85d3144a)))) (q (q (q (w 0x173c51a8dbe944b 0x1aa43ce8343040a 0x1e763a78b27147a 0x28d664887d71d31) (w 0x173c2d481b1072d 0x1aa43ce870d146a 0x2c9c3a78a25147a 0xd1428f81570ea6)) (q (w 0x3a045198a388f3b 0x63420f4a2591fa 0x17642d486d30eca 0x1aa41a18ecd0a2e) (w 0x1cac593874f147a 0x3a9c3eb8964831b 0xd1400f818d0efa 0x1c400f8a250f3a))) (q (q (w 0x16cc7a9418d81f2 0xd1464f8fd68687 0x4c52c84c68f3b 0x28f43ee80110012) (w 0x174c3b0874f0d0a 0x2712342c72d0a76 0x400c60f85cf041a 0x28f439688c11d32)) (q (w 0x219a512c74f0d52 0x10ec32f88191d0a 0x131c39c8389086e 0x181400c800f002e) (w 0x165a51ac6a90d26 0x11ec2f8804b094a 0x1b3c36d86dd0fba 0x10f451a85cf0ec2))))) (q (q (q (q (w 0x28f4512855f1582 0x1d3c396851f02ae 0x1cfc3a085c08fbb 0x19434287dc8b83) (w 0x28c43cb887d01f6 0x63407c879d0fd2 0x32aa0c6c071164e 0x1d3c47f8f830472)) (q (w 0x29f45c98c9f0ea6 0x3e40388a39110e 0x5fc453418d831a 0x28f435483a11d2e) (w 0x7c3be89db0b82 0xc8c3a780fb0e86 0x1e5c21887e10fee 0x2c9c6c78c9f0fd2))) (q (q (w 0x6342bb80f900e2 0x280a342c1570a3e 0x29342838ac31bce 0x1df439c85c113f2) (w 0x21f42188685192e 0x1fa451888310f2e 0x363c64f83230fc2 0x1d0c28f8157164e)) (q (w 0x3e407d806500e2 0x6343f7818d0aee 0x1e6c2fc816280e3 0x2ea443d888714da) (w 0x274207cc7210aee 0x7c07c818d98b2 0x26ec4f280f503ee 0x19141b58f8681f3)))) (q (q (q (w 0x21ec4438a710f36 0x1c842bb8ba90cc6 0x1b1407c818d0e0a 0x3e67468a111712) (w 0x63636a80710ef2 0x145c2d483ab0ea5 0x2cdc29d84191b5e 0x28f439585d319aa)) (q (w 0x1c5428b832e8863 0x33140f384750aae 0x28f42188291083e 0x1d841848cd51d1a) (w 0x17e659b85d30e56 0x632342c2391729 0x3aac508418d8bf2 0x1ce4130865d0c7e))) (q (q (w 0x12d4442836d08de 0x3e1c3de87c314da 0x7c4ff896b026e 0x1b563bc8c330aee) (w 0x252a3eec6791709 0xf9c32f892f0d0a 0x29343a989fb07d6 0x7c549813713fa)) (q (w 0x3a62342c57700e2 0x1fbe2e185cf1fda 0x252c4a881370f21 0x1a1634283211f8e) (w 0x1aa43a883a9145d 0x141c74c43a995de 0x173c1d487918fde 0x1a1439486cf0ec2)))))) (q (q (q (q (q (w 0x15dc03880f503ee 0x112c7e543a9947a 0x1e5c40085290d0b 0x12fc3f487950f86) (w 0x247449d82391726 0x259c1f583e70d26 0x141c52687530e9e 0x7c1d4895d12c6)) (q (w 0x30cc36a857701ea 0x10aa1d4c07103ee 0x1974185873914ce 0x1b2c3548b850de2) (w 0x36841768dd88fdf 0x2b441b7842b02c6 0x29b4401879b146e 0x1ce443d888710fa))) (q (q (w 0x1a4c35c865f125e 0x27f4526874f13f6 0x2a4c099813713b2 0x1c407a81f7003e) (w 0x18fc39c48a78aee 0x29b425a888506da 0x4dc7c387bd0f86 0x229c194898112f6)) (q (w 0x18fe2bb8071003e 0x1e443dec6a9145d 0x1d8420f85cf0602 0x2bbc39486cf1afa) (w 0x28f42bb80f50c7e 0x1c40fb8c330daa 0xc3409a8dd88c7f 0x10ac7c381631582)))) (q (q (q (w 0x200c3cd8a3715a2 0x247439c888710fa 0x1d3c4b386b90cbe 0x3d40fb801f149a) (w 0x1e464ae857700e2 0x173c18087bd1921 0x1b3c6be8761083e 0x1e444b48aef0e52)) (q (w 0x28f41d4863f12c6 0x6340388c330daa 0xea66c4819a831b 0x174c62c85a908ea) (w 0x155a31fc5171d1a 0x3e1c294812d0a0a 0x21f421e879b146e 0x2ec5d484db110e))) (q (q (w 0x31644e289d108ea 0x28442e9857701ea 0xe223c8c7790a02 0x197c221861f10aa) (w 0x316450689d10bfe 0x3d43c886930d66 0x1de4508871d0aee 0x1e4431f89d68f23)) (q (w 0x39ec66a841d082a 0x68c2e98b371d1a 0x1c43bc88d10e5a 0xae41fe89408f23) (w 0x3aa44c7826d1c22 0x1b4c2e18d29025a 0x1d8c3b28e7913ae 0x105419c8feb1b7e))))) (q (q (q (q (w 0x27fc468872d19e2 0x1cb460f8e788f7b 0x10f432e84a490ab 0x3dbc560873913a2) (w 0x20c43cb887d00a6 0x1f843f48a3117de 0x254c2e18c9f0646 0x3d40fb8feb0eca)) (q (w 0x1c7c28385770e5a 0x2154280879113fe 0x229e038877911a2 0x17c24a0c8d116f5) (w 0x29fc378875f1fbe 0x2576280851f02ae 0x2f844e886791add 0x135450685ff0cbe))) (q (q (w 0x24da4b1c6930d66 0x38d409a867b1a4a 0x233c2e782b313ae 0x2b438f89bb13ca) (w 0x3d8c5208a0c8567 0x327c39c89530cbe 0x20bc51b8a7d10fa 0x165c252843d1586)) (q (w 0xe5c2f886db0182 0x15dc28f81570ec2 0x19ee28089ff0e3e 0x10ac32e8e531001) (w 0x19ec3af82b30de6 0x258c28385b10b7a 0x1c7c04e894112ba 0x27fc280801f03ee)))) (q (q (q (w 0xace07a85770ef2 0x1974379875f0cf5 0x229c4ae82b310a2 0x284423d87bd1306) (w 0x141c1b480f50346 0x215404e89410a02 0x1e444ff871f11a2 0x63439685770ef2)) (q (w 0x361a159c07103ee 0x283433dc665156e 0xacc7688c2d13a2 0x215404e85011282) (w 0x3d43c889ff0e3e 0x1de44688577031a 0x107431f42b380e2 0x368a31fcb37082a))) (q (q (w 0x64007871506f2 0x335431f832f002e 0x28f439685d3166e 0x173c42384c686f3) (w 0x2841088397147a 0xfda31fc37910aa 0xce43c8c75315e2 0x1ef6396832f0662)) (q (w 0x129457b80311c11 0x1b6c2cb80c114a6 0x17c44e287610d72 0x173c6df87530e9e) (w 0x14043f787bd149a 0x11ec31f809b013a 0x7c28f81571d7a 0x28f42bb872d03ee))))))) (q (q (q (q (q (q (w 0x68c0c682b306f2 0x211c3de437980e2 0xde436787610b9e 0x1cb403881a3147a) (w 0x37b20c6c2b3031a 0x4cc6ec42b38662 0x2b447c381631b42 0x221c43e879b146e)) (q (w 0x280c186865f0e72 0x1a4c35c86b11262 0x1d3c4ed80f503ee 0x1df47348a0512ca) (w 0x15dc0fb801f0856 0xde6038818d1d62 0x1df47348a771409 0x15dc1bc880110fe))) (q (q (w 0x3ac231fc18d1d62 0x7340d347bd8e9e 0x2d6c6d082c71bb2 0x28dc5688f8702c6) (w 0x221c43e879b0f9e 0x280c186865f0e72 0x1a4c35c86b11262 0x276c502871d0f7a)) (q (w 0x7dc00f842b0efa 0x69e0388eb101ea 0x21fc502871d14ed 0x3ac40d388010efa) (w 0x3b347f789f8834f 0x170c3a786b70f8e 0x1ca436787210ec2 0x3ac407a837912ca)))) (q (q (q (w 0x7dc3be818d0aee 0x297c69441cd80e2 0x8ec11985070e3e 0x3b343c9830d13f2) (w 0x1f1c22186651262 0x1d3c50186b90d6e 0x2b42e189cb149a 0x106c60f876116c6)) (q (w 0x1cb40d38aef0d9e 0x26bc4ed88c5039a 0x7c215830b0efa 0x15dc75880f503ee) (w 0x1f1a0e6c071031a 0x3b345bd86ef1caa 0x4dc39c89f90cba 0x25943678d7d0e42))) (q (q (w 0x231443f8eb10c7e 0x20043e08f870efa 0x6342bb8071039a 0x327c159894c858f) (w 0x69c577841512fa 0x1f047c3812d058e 0x1ffc400877d1462 0x1c40c68577039a)) (q (w 0x63627f8b6080e3 0x7c19481371525 0x25ac25a89fe834f 0xace5438738839b) (w 0xb1e0558b3b1ba5 0x943c184871e9d 0x57c5618ca10e72 0xcac3cd8a3710f6))))) (q (q (q (q (w 0x20cc41881ff065a 0x150c6948ceb1072 0x4dc2838577003e 0xca467540259016) (w 0xde63af839a83ff 0x17dc2fa84fd0b2d 0x9e401984348737 0x11dc6738e610952)) (q (w 0x9e633684fb0b0a 0x21f451b8ad1060d 0x113a183c6650e72 0x26140d38a010b9a) (w 0x1aa4712875307ce 0x246407a8a3d0aee 0x25b43be8a091932 0x28543a787731786))) (q (q (w 0x69e03887730ef2 0x8bc13a866f1ad1 0x110c18387931762 0xe2c19889d30cca) (w 0x84403b8ce2889f 0x55c04f80a50612 0x1de48c80f51412 0x3e5c13a8e050841)) (q (w 0x1a4c03b80750e62 0x283c64c86f50de6 0xf9c1c58331149a 0x284c5d88c2a80ef) (w 0x21fc7c3812d1bda 0xc2c21588010f82 0x13ec33c875300ee 0x69c198844f08fe)))) (q (q (q (w 0x283c48c81f701ea 0x1df45048a4d1932 0x28542bb801f02ae 0x1de3b980710ef2) (w 0x69e51e82af0e9d 0x15dc00f87d71402 0x28243bc8a1501f6 0x1dc4aa80650efa)) (q (w 0x1c22157c77300e2 0x2e545d685c10c36 0x29f411c85070f2e 0x283c50083230fd2) (w 0x69c4c289390f3a 0x68c5938f31149a 0x28542bb89bf13d2 0x1df450480fb0ef2))) (q (q (w 0x1dcc03b895500ca 0x1a1456041a780e2 0x197c50982791402 0x1e5c400887d0e72) (w 0x1fa43ca8a310f86 0x2bfc49c82391726 0xc1c4e984fb0cf2 0x27a400f8a4d141e)) (q (w 0x1de450a857711aa 0x1943be8a0901f6 0xabc4b6807712aa 0x1dcc0d3891903ee) (w 0x2d3c43e407180e2 0x15dc33284430e72 0x17642a8407780ca 0x105c0e041a78a2e)))))) (q (q (q (q (q (w 0x7060c78d111c52 0x31f213cc1371a81 0x360441b42af8d52 0x234426383d71ed2) (w 0x335400880090026 0xefc2e98e33054a 0x23441eb8836889f 0x121e00880090026)) (q (w 0x121c5138adb1675 0x13f61df822b082e 0xa6c3b086e10be1 0x94025804f0b86) (w 0xd6c61980e3117e 0x71c5f882d10632 0x1a44304824d1a1e 0xefc28f84fd057e))) (q (q (w 0x1c422783330346 0x2cec1bc82a4838f 0xccc1df822b090e 0x3f7445f422b889e) (w 0x9345f882d10632 0x165c33c822b0d22 0x147c0ab844f038e 0x71e1998071077e)) (q (w 0x8ae4ff83d7125d 0xefc16b83d712d5 0x24140d78396854b 0x289c1cd41af8e56) (w 0x1cac0d784171676 0x55c07180250b86 0x121c38c83bf0a3e 0x96038872b0456)))) (q (q (q (w 0x6be7ba83d71ed1 0x70c0df80bb1675 0xd940d7818f1a22 0xccc1df8487004a) (w 0x1c40d1872d054a 0x2fc43bc8f5a804b 0x940d18691049a 0x2ec0df4025838e)) (q (w 0x9475841af8386 0x71e3bc8952804b 0xc5c5ee4025804a 0x2342115c0ab144e) (w 0x9e405742a58ef2 0x3ec2bb801f0852 0x2be01280711812 0x317c11581c10251))) (q (q (w 0x98411785d31c66 0x108c56b8adf13fe 0x21ec4438a6d14fa 0x106420b834502ae) (w 0x3f92094c8d11676 0x1ce432e8a3f0ebe 0x2bc20b8b3b0252 0x147c0ab8c090726)) (q (w 0xd142bb83bf003e 0x234473880fb00ca 0x2be038802507a6 0x289c007808109ed) (w 0x312444d8e3f19fa 0x2bc19c8415167e 0xf4c4688e71077e 0x967588071004a))))) (q (q (q (q (w 0xcd4742830504f9 0x2744201829b0e26 0x11bc242865d06ca 0x305c39c80e300a6) (w 0x1f4c43d815d02c2 0x1fcc53685c30f86 0x27fc09b8bd719d6 0x93421483750632)) (q (w 0x1c842bb83bf003e 0x1de44c1896b0652 0x940388d19167a 0x1ce442d8bd6803f) (w 0x7e00f8eb0815f 0x16cc2d585231fb1 0x275c2e785f68253 0xc6c2808083184e))) (q (q (w 0x3ac442a809d041a 0x2cf400f877911a2 0x1c41df80251a32 0x4dc07c89fe803f) (w 0x9600f8779122e 0x3a344e88ba91421 0x1f0c44286d518b2 0x245c2bb80251f0e)) (q (w 0x3ac400f877912d6 0x2c947ff8dc2804b 0x105448581570716 0xf5449b802512a6) (w 0x7c7378779122e 0xf1c47f402580e2 0xf1448b408387b2 0x7c01280831306)))) (q (q (q (w 0x375c038401f80e2 0xf3c47d401f803e 0x3b8448d402587aa 0x3d6447c4083804a) (w 0x7067ac891e81f3 0x35e2115c4cb1e9d 0xe2c79f42798bb6 0x1dcc3bc87cc85a3)) (q (w 0xefc56442d7803e 0xf6450a83d51272 0x7c03882d71232 0x8f46c542d78ee6) (w 0x24647988bf68637 0x25541e7893907a2 0xb5c3b9801f00e2 0x1c65a58554803f))) (q (q (w 0x172216bcff114ad 0xd6e2a285470b3e 0x1a8a1bac57f19e5 0x8e46b343798432) (w 0xe6e1238298872f 0x3aca1ecc2831789 0x11747de440384ea 0x19dc3898ae4889f)) (q (w 0x3cc52b448599ea 0x132e23d8fc0890f 0x19e412884571881 0x13ec2c5807089ef) (w 0x15fc63340718cf2 0xb9e1738a5689fb 0x1dfa291c5d91815 0x1ab47a84555867a)))))))) (q (q (q (q (q (q (q (w 0x2abc38986568b3f 0x2d9426045ab84ea 0x1bd22d9c713067a 0x1de44fa45c18d66) (w 0x11d231fc01f0bb7 0x1cac1ba8c591d1a 0xca42008bd68d0b 0x1b566888f748d5b)) (q (w 0x10044c183e51efa 0x11ec78446e187fe 0x19a62c584fb0cd2 0x19945088c0f1419) (w 0x1c664e884790cc6 0x2bf2334c2550cd1 0x1c43348a0d050a 0x234438c858b09f6))) (q (q (w 0x2bbc50842858d0a 0x1e1467b837304c6 0x274402b878d0f56 0x4dc46789bb13ca) (w 0x1ca473c466993fe 0x293c55480ad08f6 0x394334847f0b16 0x101420386e1122e)) (q (w 0x1c8446889e507fe 0x16a202c02100a6 0x1e843ec826908e2 0x3e2419582ed061e) (w 0x7345eb836d0856 0x5840ae8021080a 0x4dc39088cf1376 0x29b44ff856b12d6)))) (q (q (q (w 0x221c3cd880310f6 0xf9459d86d4839b 0x170c4c189c51efa 0x245c5eb8a1f0652) (w 0x7340f681f7084e 0x234443d8a6d1062 0x27fc2b5896b026e 0x4120e6c7790d0a)) (q (w 0x2f5c010832d0656 0x10a4212816102ba 0x734536879b07aa 0xa1439c887b110e) (w 0x26ec00f8157068a 0x25ac09b8721119e 0x1de434289ff0ad6 0x7dc07982e6820b))) (q (q (w 0xdcc6f78e14839b 0x21ec5068a6d0cea 0x36ac39c822f0472 0x73448b80710e32) (w 0x2c3c4a983930642 0x27fc09b856b020a 0x24dc4b586850e42 0x18fc0ab877911a2)) (q (w 0x21b436340719d62 0x121423a410589c6 0x954395857f06ea 0x2f146028478839b) (w 0x3e5c13a8403183e 0xacc5ea4285866e 0x191a159c5670e3a 0xb9e38f84710cc6))))) (q (q (q (q (w 0xe02176c20f1dad 0xa82110c21f0442 0x101612a832b8cea 0x332212c62b0e2d) (w 0x37dc60f827f0502 0x2e741ab8383070a 0x1cb419881bd038a 0x177c262859c8503)) (q (w 0x109e3b4801686af 0xdf413a83570b52 0x30424f8451053e 0x53410a8599018e) (w 0x14dc4578a9f0296 0x37ec12982450a66 0xd8c0d88ea5144e 0xe2c2458df5051a))) (q (q (w 0x536091872d0662 0x213210ac1db02a5 0x38aa146c8670cbe 0xa02214c3310716) (w 0x11a425c84d1029a 0xfc1b083e51e52 0x48c198838b06c6 0x14b403481528503)) (q (w 0x107460f83850a22 0x54110821f191e 0xe2c6fb812306c6 0x2f2034c72d0662) (w 0x2f61c2829f1b86 0x2a7c2d4837d084d 0x9fc1ab80cd036e 0x162c24e80bd04ea)))) (q (q (q (w 0x2ac2c0858f0942 0x37ec0a585330c5a 0x1a47d48df5029a 0x1cb46fb828108a2) (w 0xcc41c5836306c2 0x145438b40698246 0x1a4125862b1f52 0xe2c6fb812306c6)) (q (w 0x14da034c72d0662 0xe2c6fb80691bf6 0x1a609183310e5a 0x5e205ec2730dad) (w 0xcc6a3414d82aa 0xc5417f82968067 0x5565ff828c82a7 0x40456881291769))) (q (q (w 0x1ce43c9887d01de 0x194221856d0cca 0x2664607899681df 0x262c23c86630cca) (w 0x1cb43378b748253 0x88660d8738836f 0x3bfa140c6751ebd 0x15f45ca42ff84da)) (q (w 0x173c4e243578cca 0x12160888bf0884f 0x127e090810f10e9 0x266a250c5670e71) (w 0x2d6c349869d0e9e 0x16760888eee8a5b 0x18ae25c84c50d85 0x1d52316c57f1a79)))))) (q (q (q (q (q (w 0x39bc62383bb05b2 0x21d406b80d9021e 0x167449f803b0486 0xeee2c58c1885b3) (w 0x19a63bb8d231335 0x1ce409483bb142d 0x309434289930ad6 0x19a44ca87531336)) (q (w 0xd3c518887d00ca 0x43c470890107b6 0x248443a80db0216 0x38c1178251048e) (w 0xeee2ce893f0076 0x266a334c7291c8d 0x2d6c349869d0ea2 0x1b5e33786688dab))) (q (q (w 0x266a36ac6d51332 0x1c663a986e18ed6 0x1f9c53086d5133a 0x88c49083db069e) (w 0x21d4480821f0486 0x38c117810b022e 0x24fc1dd89970076 0x336c09447698b3a)) (q (w 0x264c2b587390cbe 0x2b244cd41298d0a 0x21f409489950eee 0xc6416c834f1462) (w 0x265c03280e3045e 0x23842ce893f0776 0xb6638c899d0ed2 0x197432f86691331)))) (q (q (q (w 0x1f9c53086d48ed3 0x88c3a98e71069e 0xb64490825f043e 0x38c1178719133a) (w 0x24fc1dd89970076 0x1b844ce42d98b3a 0x265c0948c248777 0x1ddc12882db132a)) (q (w 0x2384032899b07fa 0x28c443e810f0216 0xb641df822f069e 0x4a62ce893f01c6) (w 0x10f45748671157d 0x28a216dc58b0a62 0x1ce432f89990d9e 0x26543b8857b133a))) (q (q (w 0xc8c1ab898b05b6 0xb741f5899712de 0x238406d806504a2 0x21f43f38a610216) (w 0xefc117834f1462 0x167449f80e305b2 0x293412f40db8252 0xec43a812901b6)) (q (w 0x15f461f40db8b3a 0x4a4551898a8253 0x6e41a78a3110fa 0x19407188e1024e) (w 0xb6e49f8997077e 0x2c6c103816f1f55 0x385a16ec8ad00da 0xb74680870d0a22))))) (q (q (q (q (w 0x1d3c3498b5b1332 0x45c1fe858d132e 0x298c4ca801505b6 0xefc01d80e3045e) (w 0x88c121821f05b2 0x167449f80db048e 0xb763b4873885b7 0x264c288872b1e69)) (q (w 0xfdc76b82dd0ac6 0x1b562f2893f00ca 0x1dc42bd82dd1339 0x21f436a811711c2) (w 0x8bc16d834f1462 0xb641df806501c6 0x265c1118243043e 0x167449f80db048e))) (q (q (w 0x14b43378998843f 0x87c1a787e714c2 0x91c12189971242 0x24fc071822f01b6) (w 0x36e16c83bf0b3a 0x1cb41c08c05183d 0xcc41c58a2a843f 0x8e41e483468447)) (q (w 0x1cb40d942d98646 0xb6e2898ec28367 0x30451f864d1d59 0x2bf47e08015018e) (w 0x13ec01781271546 0x145422c8a1a805f 0x156429985390a22 0x14b615d822c85bb)))) (q (q (q (w 0x24022cec4ff0de5 0xcd412446d587ca 0x1c6656c834c8493 0x12d469c8e6d0a8d) (w 0x34fa3b4c1371062 0x357a3bfc7e11062 0x1c34197479d8b86 0x14cc56387150f7b)) (q (w 0x1ef429947c18372 0x5409347bd958e 0x2b340c4806d04be 0x132a3e6c67916f6) (w 0x19e43e6838f005e 0x13ec2fd85f103be 0x28f435487c10b16 0x39ac2e687530bf6))) (q (q (w 0x17c42e78a4d11aa 0x144c3a786b909f6 0xd740c444cb8b16 0x77c3a984cb06b2) (w 0x17c42e788d50bf6 0x371a265c58b09f6 0xd641ae8afd013e 0x1aa43e081df023a)) (q (w 0x23543a985fb147a 0x13ec2f885cf0e9e 0x296c01747cd8b16 0x284c5bd86f30da2) (w 0x189431385ff0cba 0xc841a687e714c2 0x25b43e689550472 0x283c49c843d0996))))))) (q (q (q (q (q (q (w 0x144c2e7853111aa 0x1a4c2f881df149a 0x1aa43e083bf0d72 0x13ec2fd8a3d0e9e) (w 0xbe071858b0ea6 0x5c21a84390a61 0x132e2638019001e 0x1aa4265802f158d)) (q (w 0xbe2c5874f147a 0x3c7a3e0c1371379 0x1c7c4a547cd879e 0x114474947d780ca) (w 0x35468547ef88b2 0x1a2c3b147ff82ca 0xdbc0e8813c8d17 0x21c4d0413d86e6))) (q (q (w 0x7460c981c31faa 0x14345c78cf91f35 0x50c2a9480b8a1e 0x3ae455745538a32) (w 0x1cf443948398cde 0x3cf2426c0650646 0x293c04c84710fb6 0x72417880230162)) (q (w 0x305c1a5815f02ba 0x29f43cd842306e6 0x20944178a6d1062 0x4dc07d832100ca) (w 0xe426b846c8163 0x2e042ec8ed689af 0x5e2436c5170a9a 0x5245468ae31566)))) (q (q (q (w 0x1b42c1838f0e66 0x1b4338829c9137 0x21c0c788748ce3 0xfa434881c5037e) (w 0xf34738869116e6 0x39e0738f8c914f 0x1da245fc7291a6d 0x1da638e866308e2)) (q (w 0x23e635386b3001d 0x1fba482c7731425 0x242e62b85cd108e 0x233448586191a01) (w 0x282a316c62d0a22 0x18b63168941949a 0x284a4aec0871f71 0x1dcc4fe89cf198a))) (q (q (w 0x39f24b1c55d0ae6 0xe3c0a0833d1dca 0x9b47c88e7c931f 0x219a4dec38f0676) (w 0x2ae44e2ce2d048a 0x275e1c6833106be 0x263c122825310cd 0xbfc5a04a25822a)) (q (w 0x38b47a38867103a 0x2741c6872d1e72 0x289e1988e7d00ce 0x302c30b80150335) (w 0x189a517c717083a 0x266251ac693087a 0x25642344a41920a 0x2f6472249598a6e))))) (q (q (q (q (w 0x88c12a81cd144e 0x1dec50288cd0716 0x293452080690e5a 0x36fc2898a2e839b) (w 0x1aa4748872d0b9e 0x1d4c3a783e70d6e 0x1a43bd8a050662 0x266427881cd1482)) (q (w 0x3d1c17f8866839b 0x38b4126809d00ce 0xe3452083311cfa 0x7344f9801f11e6) (w 0x275c47948679332 0x26640e689f3003e 0x275c43383fa93af 0x20c463a854290cf))) (q (q (w 0x27141b149d7904a 0x141c4eb8d0901c6 0x5044fe8ebd0aba 0x10545928fcf025a) (w 0xcc448a85bf10ce 0x23cc1c68a410e5a 0x28440e689f3003e 0x28941b148679332)) (q (w 0x29041988867022a 0x27cc00f88f3071a 0x3082433c999039a 0x2dec37849c58212) (w 0x109c74886a90d96 0x2154280809d041e 0x28144668867147a 0x7c4798a410ef6)))) (q (q (q (w 0x7364cc81cd13e6 0x1d8a433c12506cd 0x7bc0ae49d78e56 0x72c50f4a258266) (w 0x20c4536815d0392 0x4cc443879b10f6 0x13ec2c58f088267 0x11cc421835a8393)) (q (w 0xcdc55d41cb8f5e 0x11ce01789ce86b7 0x29d429987151e81 0x11ca50fc58d1087) (w 0x21ec239c1290ee6 0x287c4798bd714da 0x10041948dc113fa 0x25a43bc8a110e42))) (q (q (w 0x11ca50fc999039a 0x7344b489990e42 0x15fc31644739422 0x21ec5368bd713fa) (w 0x287c08e88f308e6 0x1de450884010652 0x11ce4cc81cd12d2 0x2502316c11d1085)) (q (w 0x26643bc8a1108e6 0x19947cf89ce88e7 0x25062c88b6c9087 0x149466c85bd1489) (w 0x12fc22180fd0432 0x4e44a089cf060e 0x28dc568837106de 0x1ce443d887d14da)))))) (q (q (q (q (q (w 0x3a442cd85cf1086 0x1574283874f0d52 0x17e451e847b13fa 0x1dcc5098c99122a) (w 0x7c479895b1416 0x1dec502847313e6 0xca44f089b71196 0x1de450887210802)) (q (w 0x26640e689691302 0x26643bc8a111602 0x11ce3bc8998839b 0x7342398fc71421) (w 0x11ce20a8ba4839b 0x17e649a82391415 0x14ca465c0f71721 0xe6a4a0c5110b06))) (q (q (w 0x18c6f4439b84da 0x1bcc6e6818c92b7 0x26de27f809f0cf2 0xc8c4f0c23906ad) (w 0x19946ca83569423 0x289e2c48c1c943f 0x3c52517c31b1035 0x7c4cc4a418b1e)) (q (w 0x282a52cc9f311e6 0xbc52689cf0252 0x7344a888f300ca 0x17e252fc77b140a) (w 0x2d7448a8f31149a 0x7344a888f317d2 0x297e3b98a5e8bf3 0x3cc49a87cd1415)))) (q (q (q (w 0x1d4c48a83eb149a 0x29f42fc8981164e 0x7344a88a5f110e 0x13c44cc8a5911e6) (w 0x1d2c1c445f99332 0x1dc221887d146e 0x15dc07d80650252 0x1b6618486d88e97)) (q (w 0x27f4479c6d31711 0x23344b1855d14b6 0x258e2fc877b140a 0x24d2421c8431415) (w 0x296c2fb498195e2 0x173c5bf86d30dba 0x1aa435b8e91120a 0x17e43bd8a05119a))) (q (q (w 0x382c6cb49058e9e 0x273c11c84be93fb 0x1943588b1d1416 0x1dec50281cd12a2) (w 0xfdc52cc6930bf2 0x1d3c4fe89f30ea6 0x7344c082bf120a 0x24162fc877b140a)) (q (w 0x21f439c8a4d1085 0x17e40328f2d1462 0x254423d877b140a 0x29644f14843839a) (w 0x273c6c98f109303 0x3a4435e8b1f1416 0x1054678820f084e 0x17e446688550672))))) (q (q (q (q (w 0x28144c0891501fe 0x109e0e689510ef6 0x109c4b484311085 0x24144b18981122a) (w 0xf3c4f987731426 0x1dec50281cd12a2 0x1b44858e2e839b 0x3a4428985311a02)) (q (w 0x233451e8a4d0d52 0x28143a785f90b1a 0x2b220e6c1cd0ef6 0x24140e6893507d6) (w 0x6741db41cd89e2 0x672213c015067e 0xc0c1da83b90682 0x6763b18765084e))) (q (q (w 0x21d20e6c1cd1331 0x4400483038ee6 0x109e46a83b98026 0x22a4026804f1d52) (w 0x2294050809b0146 0x10c615288ac809f 0x144c2d481b516a9 0x131c5c385cf1b7e)) (q (w 0x293451e86a908d2 0x2114017874f0ea6 0x2400888750ee6 0x10c402783950026) (w 0x6c3be88ac89e3 0x2400884f10bf3 0x1b2c26344f18026 0x17da35ecdbf0ec6)))) (q (q (q (w 0x1d3c5aa86dd0416 0x131c2e78b7f0b52 0x1af40088715108e 0xe5404d8e7d147a) (w 0x7c44b8845009e 0x229421883b910ea 0x4400484f11116 0x1df443a404f8026)) (q (w 0x24008804f0036 0x1cb4213404f8026 0x1fe2027c8a5009e 0x16bc7fe43b98e56) (w 0x278c35b84c689e3 0x22b43bc88d11e4a 0x1dee39487b88d7b 0x36ac2ac81751435))) (q (q (w 0x232414688a10472 0x2cdc5268aef1932 0x1de41e1884511a2 0x25c443a841f0ee6) (w 0x134008889f0d7a 0x28402580130012 0x1af602783690146 0x1ee63bc8f3111a1)) (q (w 0x22b235ec6bd115a 0xfb40d048438ef2 0x387c04681c5037a 0x12ec262884311a2) (w 0x26c00480110d7a 0xca44f046bd8142 0x25c445988c91142 0xbc52683bf07e6))))))))) (q (q (q (q (q (q (q (q (w 0x234444f8753164e 0x1dcc3bc87b9154a 0x82c7e88875003e 0x26c00980090022) (w 0x1ee602780a30142 0x1ce444b855d0e69 0x21f4460828d17ae 0x2cdc5268aef14da)) (q (w 0x2fb442287e11462 0x107c45087730802 0x28c05083f310ea 0x1af4071872106d2) (w 0x444b883290f72 0x10c402780130012 0xfb41528874851b 0x4c0048011051a))) (q (q (w 0x210c3a988d0851b 0x1a9c376428d851a 0x3ec11c8ade854b 0x4414685f88d7b) (w 0x22ca146c0130012 0x7c1ab8aa5005e 0x231405180a10136 0xf4402783210efa)) (q (w 0x44009828d10be 0x12c7ce45f98012 0x2c1c552404b80a2 0x15642b385731182) (w 0x12c45986650e72 0x28c443e85f9112e 0x1440268239072e 0x1c8405180a10136)))) (q (q (q (w 0x1df44628759009e 0x4c146885f07a2 0x20da025c0090022 0x2934464804b15e2) (w 0x24008801310ea 0x36fc38685a88097 0x131c0cd841f0b9e 0x22843a98a3d07ce)) (q (w 0x21d43be88c50096 0x28400980090022 0xa3402783690146 0x3942004c847084e) (w 0x461908a490472 0x1fd2004c0090861 0x199c0e640138652 0x13651081cc8097))) (q (q (w 0x11ea027c63b08e9 0x182c0e640518c76 0x28631d86168137 0x732051c63b14d1) (w 0x1b3c0e6428d8c96 0x10c632881cc884f 0x73223ac6570399 0x19540e6447b8ca6)) (q (w 0x9f631d827c898f 0x73223ec63b08f9 0x1cc40e645f98cda 0x185e33781cc8c17) (w 0x732325c72f0399 0x193c0e646518e52 0x9d613a81cc8c9f 0x732309c6130399))))) (q (q (q (q (w 0x1b240e646498c92 0x195636881cc8ca7 0x73223bc4770399 0x19340e6426f84de) (w 0x9ce13981cc8c9b 0x73232bcaeb0399 0x30540e64667985e 0x19be63681cc8cdb)) (q (w 0x732364cce10399 0x35f40e646cf981e 0x1ca666e81cc8da3 0x732397caef0399) (w 0x36140e64731975e 0x1ee663281cc8e6b 0x34c2421cb630399 0x34840e648558c76))) (q (q (w 0x196632c81cc912f 0x73244fcc070399 0x38840e648a19daa 0x22a631d8e74914b) (w 0x732456ce8d0399 0x18440e648b39d0e 0x230674581cc8c23 0x732462cb050399)) (q (w 0x3a7c0e648c99da6 0x20b641681cc919b 0x732468ca290399 0x18ec75e48d59da2) (w 0x242e71c81cc920b 0x73248acd370399 0x2bd40e6427b84f6 0x254669a81cc926b)))) (q (q (q (w 0x7324b1cb030399 0x18ec7b849699cc6 0x19ae33581cc9303 0x7324ccce190399) (w 0x3e5c0e649cf955e 0x278e6f681cc93c3 0x1a1a4f9cf770399 0x38340e646878c76)) (q (w 0x28167cc81cc93fb 0x73203ac63b00e9 0x3f240e64a0b9706 0x286e6ce81cc9427) (w 0x732510cf370399 0x16ac0e644038806 0xce31d80328b57 0x732334c6690399))) (q (q (w 0x6dc0e646d78dae 0xa1614281cc836f 0x73241cc8390399 0x22fc0e646718ce2) (w 0x2f605e81cc917f 0x1a3a514cd910399 0x18ec4db468f8c76 0x18ee31d86d8936f)) (q (w 0x2d220e6c77b0399 0x1d3236cc7010e0e 0x1e5c448877b97be 0x1b641a687e90f2a) (w 0x1e562df80ff07be 0x15642bb85311115 0x2443c84350872 0x29661ef8a569123)))))) (q (q (q (q (q (w 0x9d423a4a5f81e6 0x29a630b860b14cf 0x29be33c84ff1add 0x29de00480e3115d) (w 0x22ba53ccb2710bd 0x55c53c81a3024e 0x2443a801f1116 0x1974526815494f3)) (q (w 0x21f43b98739108a 0x29e44b88bed1462 0x21d400f888b14ee 0x55c448843b086e) (w 0x556004887100ca 0x224635681371529 0x1cb4395887710d6 0x3e541aa875294ef))) (q (q (w 0x328c42f81f714ee 0x3754457855901c6 0x55443a801f1116 0x10e425b84c10986) (w 0x132a0aac00912e2 0x1de444443558b1a 0x13044bb8b2714ef 0x29e600484c3096e)) (q (w 0x49c3bc8fc71111 0x1304261897714f2 0x222a4bbc009096e 0x29e6004801f115e) (w 0x55253fc77d0035 0x55c4228977072a 0x1de4444877314f2 0x332c39685c682ab)))) (q (q (q (w 0x29fa43bc00910ee 0x130c0aa887906aa 0xd5600484c1096e 0x284225bc5810a99) (w 0x15dc39c44c38792 0x28462b38ba692ef 0x16fc2ae850717f5 0x240554a7981fe)) (q (w 0x29fe0048b0a8157 0x140a52dc00914b5 0x2459445038012 0x2a1e0048b14950b) (w 0x307a544c0091675 0x2456a4a938012 0x26b600489ac952b 0x2b7221cc0090871))) (q (q (w 0x242604aa38012 0x10ee004843a8983 0x268221ac0090869 0x240cc49a18012) (w 0x171e00485c68333 0x2dea552c00917c9 0x2467d4aa98012 0x210e0048842955f)) (q (w 0x37e2559c0091ba9 0x242734abb8012 0x228600488a089cf 0x3b02466c0091199) (w 0x2455e4abf8012 0x251e0048946957b 0x3c3a457c009115d 0x244a84ac98012))))) (q (q (q (q (w 0x2b560048f1692a3 0xac256cc0091bf5 0x243d942b18012 0x27ce00489f28f67) (w 0x3ec20c4c0090311 0x246e34adb8012 0x2b7e0048faa95bb 0x284a550c0091541)) (q (w 0x247044a138012 0x2ba60048c2895cb 0x33d2575c0091f5d 0x247ea4aef8012) (w 0x16ce00485b295eb 0x13e2163c009058d 0x247d444f98012 0x87e004821e95fb))) (q (q (w 0x1fba142c0090509 0x240e847ef8012 0x20c45388cd68013 0x305c6ff8bbe83a3) (w 0x2502581c4710e46 0x4042194b05823a 0xf2c1a64b0799be 0xf2e0a280aa869b)) (q (w 0x2c2e1c782750ce1 0x3c7a58ac38f139d 0x29f42754b1b87b6 0x2a4c20f44eb910e) (w 0x32c0f58a8905f6 0x32e3b187610dde 0x11bc3648a191a7d 0x131c3548e971d9a)))) (q (q (q (w 0x2aa42e18843060a 0x109c39786d10ec2 0x2d6c2fc86510d6e 0x1f9c4e5883114c2) (w 0x8e416c84bf0fc2 0x27bc03287731412 0x1ae449846c98d26 0x2474b48438d92)) (q (w 0x281c1f686af0d82 0x210c593897c8d5f 0x265450386b11406 0x1b064f780ff1222) (w 0x210e21386170195 0x1b0650386c10e9d 0xc8c4b2847312f9 0x3bc435744738642))) (q (q (w 0x24444be89310d22 0x23bc1e883c1079e 0x1d3c4f78995003e 0x2d6c21346af940e) (w 0x1f1c5018ecd0472 0x1ae449886b10d6e 0x11cc1a487e714c2 0x1dcc504801f11de)) (q (w 0x2352239c69313de 0x1cbc3688a891552 0x387425f865f1396 0x280c364823912fa) (w 0x282435c86b11262 0x1a4c4f780650ee6 0x1d3c35784731432 0x11ce50389950d82))))))) (q (q (q (q (q (q (w 0x9bc30986d71c85 0x272c24a8a288d5f 0x189450486650bfa 0x156421e87731c3a) (w 0x1abc7d98aeb170e 0x25f45ae87e714c2 0x144c34983cf164e 0x280c11c86b70f8e)) (q (w 0x387224ac9310d62 0x23544e58a1d0cca 0x3b3455483f71512 0x109c39786d10ea6) (w 0x24c411c83cf068a 0x1f1c50184951c86 0x125634986b10d6e 0x1d3a357c6511085))) (q (q (w 0x1abc7214495892a 0x281c23984950d72 0x144c2ac8d98892b 0x1a4c35b87c71c3a) (w 0x17fc11c865f0e9e 0x24c41e78a4d1406 0x11cc503849515e2 0x12563968e0288e7)) (q (w 0x1b0644d804f1519 0x184c305833b0e2d 0x11ce23989948d93 0x357244dcb550ec9) (w 0x235670e86270ab2 0x2a2c00d8ef510cd 0x253408c8f44951b 0xf646fe4b1d88e6)))) (q (q (q (w 0x1a1c26286cb0196 0x390c39687170146 0xd7412a8ef515b2 0x23bc00f89ef151a) (w 0x11cc4a68331132a 0xf641428e4287b3 0xcc421483630036 0x23bc00f89ef1f76)) (q (w 0xa16239894d132a 0x11cc4a6855915b5 0x2654477801f13de 0xd6c0bf839c87b3) (w 0x10ac5ad812d0586 0x1fdc4018ad106e2 0x21ec443887d14da 0xca4390865f0e72))) (q (q (w 0x1bcc24e8598963f 0x2aa43de8b871d9a 0x1b4445f86b70f8e 0x2c7c3578617084e) (w 0x280c3b98a0907b2 0x8bc12a8ef506a6 0x24c41f3897d077e 0x281c1f98c9307e2)) (q (w 0x23bc00f89ef1f76 0x2ca6239894d132a 0x1cbc368866d083d 0xc3c215466d8c2e) (w 0x221c53688031f9a 0x19b432f873910f6 0x743b98a0907b2 0xcdc5d9801b1406))))) (q (q (q (q (w 0xca459483630e26 0xa144b28c130e42 0x24c46498fbb15b2 0xf9c1f883f312fa) (w 0x26bc4ed8a8d077e 0x27bc5038473129a 0xa164ca88ef003e 0x27e44e087ed0d59)) (q (w 0x226a3f6c72111de 0x1adc3e385230bb2 0x281c00a872b0e9e 0x197c309866c8a47) (w 0x280c4be89650fda 0x344a3e3c995149a 0x27bc29187c70e5a 0xf9c4ca88ef003e))) (q (q (w 0x25341428acb07e6 0x2eca142ca0708e6 0xa1472147c78c1e 0x148c5044285932a) (w 0x7c4f783950ee6 0x3f1c4be4523932a 0x11cc4a688ef0a46 0xfcc5254523940e)) (q (w 0x281c19a82450a46 0x7c4f78473129a 0x281a291c99511de 0x292e239894d1932) (w 0x253450383510ea5 0x1d4c5034a8d88e6 0x195e2c086569653 0x1ce409689cb0cbe)))) (q (q (q (w 0x29b443f83710252 0x144439087fd1002 0x1ee45638e948ffb 0x1ce44e5865f0b02) (w 0x272a400c5110252 0x197c33284270cb2 0x8cc63886ae90ff 0x26bc4ed8b571f9a)) (q (w 0x9a2097c371025e 0x411d801b163e 0x1f6c43f812f003a 0x32dc1b7809904c2) (w 0x21ec43e8a6d15a2 0x10ac187830d1002 0x280c38b85fd0ffa 0x2824526872b07b2))) (q (q (w 0x144439088c313b6 0x7c4f785231f76 0x23bc5258a8d1926 0x24c44ca8c13077e) (w 0xf9c4be832907e2 0xe2c4b28a071652 0x1dcc239894d050a 0x185c2634001932a)) (q (w 0x6042e181d6825f 0x109c32881cb0ec2 0xc3432f86650fa6 0x257c3f687f3061e) (w 0x24c44888c930d5a 0xfc41f9897d1826 0x1dcc5048b2907ce 0x265450388c313b6)))))) (q (q (q (q (q (w 0x27e409b89c10e42 0xa141c589650002 0x72e4778473129a 0x18e422b859915b5) (w 0x1ac433a87c70e22 0x72c50182551766 0x281c239894d0002 0x2654477801f13de)) (q (w 0x31e46408f488003 0x281c239894d07e6 0x2ae458e8f488397 0x11cc4a683911596) (w 0x2aa43718d7a83af 0x19b413e8297053a 0x6c0318ed702a6 0x1c4c3878331066a))) (q (q (w 0x281c7a381d707ce 0x11cc4a680010722 0x2c5c3728760850b 0x19e456e84ab0bba) (w 0x1ce44e58559186a 0x1d3a0a9c1531752 0x98414b829d0dd2 0x54c43d8a6d06de)) (q (w 0x2bdc19487211826 0x28244f7866d0cbe 0x4743e38a030ee6 0xf9c4be896506c6) (w 0x38b400d899503ae 0x41c88f47050a 0x54e5038473129a 0x281c4e58c37060d)))) (q (q (q (w 0x21ec50c873887b3 0xdbc0a98a6d0e56 0x1b4413082290cbe 0x19e40368adf053a) (w 0xca43e38a0307b2 0x25f44b28c130e42 0x6c07181d707ce 0x1dcc5048f471c5a)) (q (w 0xd8c08e89ef132a 0x25345038391050a 0x2b520a9c00108e6 0x2b8c4de806702d2) (w 0x28240a9872d1cfa 0xd8c716801b0ee6 0xe444ca8f47050a 0x6e239894d0002))) (q (q (w 0x1adc38b851b002d 0x3245c286f50146 0x19c13f828302e6 0x3b5c3968e7d19fe) (w 0x281c1c8814113c6 0x75c1a98ef506ba 0x253400d82550002 0x6045ab415388e6)) (q (w 0xb0c4f7839d0896 0x33c2158b1f061e 0x188444388030fee 0x21f45688aa70bfe) (w 0x29b41b7826304ca 0x1c8432f873910f6 0x111c4e541818652 0x7ec0b98b5700da))))) (q (q (q (q (w 0x4b40c081ed03e2 0xdc4553826504c6 0x21f45368ad106de 0xe4432f873910f6) (w 0x6061948721019e 0xa7c263849909c9 0x107c55483051696 0x109c36886b7148e)) (q (w 0x7c635786170e5e 0x35640368c3713dd 0x144785427f8ab2 0x366c0a18213143a) (w 0x156413f817902fa 0x72c48881f10302 0x25f41df81570722 0xd7411783f11262))) (q (q (w 0x95450183531dea 0x75c1f38c130036 0x2654239894d140e 0x40a989651dae) (w 0x6e21387608003 0x3e820a9cab10e71 0x1cc20c0c38d0662 0x11dc2a941cb8d62)) (q (w 0x7c62df885283af 0x3ac213fc09b0e2d 0x19a2142c9950e86 0x42161c04b0136) (w 0x10ea1ecc3dd0d3a 0x330c22e44738c1e 0x144408585348933 0x91c12b80511546)))) (q (q (q (w 0x115c0368aa11482 0x233403684788a47 0x278a334c38f0806 0xa14000466d8662) (w 0xa1633b8b9a8003 0x1b5a372c67518dd 0x1dea36bc61304de 0x223451b83e10b7e)) (q (w 0xcc41c583628ef7 0x15262a485a88fa7 0xb923f6c33d1719 0x19e46e447fd973e) (w 0x21fe0a08b249003 0x6be0d78a7f037d 0x330a461c1251f01 0x3409348ef8146))) (q (q (w 0xc8c5ca4911802a 0x12ce51784b29263 0xac634882b115d5 0x253626f84e30c85) (w 0x1424b2c5670f11 0x2e9a0e4c1c9166a 0x7c4c6497d8afa 0x26be0e489d5132b)) (q (w 0x2706032897d1386 0x44e5c77d1319 0x33124e0c9c113b7 0x27be27d8b4b14b6) (w 0x27a44fcc7731319 0x12a402889ef1407 0x19d42c8806d09f6 0x1dac52689e493df)))))))) (q (q (q (q (q (q (w 0x27544ec868513d2 0x27bc4e18ba91422 0x276c4e088e900ca 0x27bc4d788e88d0b) (w 0x1dac4f249af93b6 0x198c4d789c29383 0x1a1443d8a71129a 0x28444ec49af80ca)) (q (w 0x275427e89d893b7 0x292227ecba91422 0x15744ec4a0787b6 0x270c0178cc513aa) (w 0x296a27ec9e909fa 0x157447489d911e6 0x36cc4ed48f3803e 0x27540178a3d1386))) (q (q (w 0x44f484fd11e6 0x1df43b9873913ca 0x29c443d898d0ef2 0x26bc4ee865f129a) (w 0x3994691402f80ca 0x1a1468e8887045e 0x17fc4ee87050bfa 0x1a164e084fd805e)) (q (w 0x27944ba8b271211 0x23ce1ee83c907b6 0x3cc44f283d31319 0x24241e8898c92eb) (w 0x23ce479892912ea 0x24264b28c1b1421 0x9c3c187a100b1 0xd246418f8f091e)))) (q (q (q (w 0x22145ca8a7d0fa2 0x27545d48573110e 0x24244ec872b06ea 0x19402789c30cc6) (w 0x22d427084df09ba 0x1c0c38289a30122 0x1a144f488f30c0e 0x7c4ea4375805e)) (q (w 0x26544f788e88d0b 0xbc2ff89dd06ea 0x148e2c78522916b 0xdd445a81c913a9) (w 0xbe01785ff13ba 0x427e877713c9 0x1c0c4a6402f805e 0x20c453885410393))) (q (q (w 0x1984221880e86eb 0x138c26f84dd0bfe 0x13f62838bfc89c7 0x2aa342c68511d1) (w 0x11e426382730da2 0x27a42138a3f115a 0x11fc017861713f2 0x11d2407c9cb0002)) (q (w 0x205223ac64b08ee 0x205600c8017001e 0x23040e686a90d6e 0x272c000877313d2) (w 0x162e2c58000839b 0x22c6c58d0001 0x82c000420d841a 0x13d627a80008417))))) (q (q (q (q (w 0x22e9c5d30001 0x174400045cf8b9e 0x175e2eb80008ba3 0x22eac5d50001) (w 0x140400044fb89f6 0x17be2f780008a03 0x22f5c5eb0001 0x161400045918b22)) (q (w 0x161e2c380008b0b 0x22bfc57f0001 0x173400045ed8bda 0x81e10380008b9b) (w 0x2102c2050001 0x17ec000420f841e 0x17c62f880008bf7 0x22fac5f50001))) (q (q (w 0x17cc00045f78bee 0x177e2f285de8003 0x13922f0c5e50bc1 0x17942cc44e58bca) (w 0x84e2f282128b33 0x164a2cac5e50b29 0x163c74145938bca 0x17ce33a87fa8bcb)) (q (w 0xe5a3fdc7431e35 0x13cc0f94397879e 0x75e2c481d683e7 0xaca279c09d15d1) (w 0x1c8c50842b38cc2 0x1e263918788915b 0x3d9a45ac58b1d29 0x12e422748c1871a)))) (q (q (q (w 0x23ce1ef8a78889f 0x2422494c0471de5 0x203c07749098e46 0x1da62b4876881df) (w 0x8724a6c7251f99 0x19543794005800a 0x25d62e98760843b 0x3a4cac77d0b15)) (q (w 0x268e25484a709a2 0x11d6309826f08e9 0x31320e6c1cd1319 0x166468049af8ba6) (w 0x205428985d90b9e 0x210c3b086b70d52 0x27a4328842712c6 0x7c4ea815713f2))) (q (q (w 0x270c4078945131a 0x137427e4815839a 0x150227ec4e109be 0x199427084df0442) (w 0x27a438f88b313ba 0x7344e189d913f2 0x14d42ef858c8a83 0x2c0440849c1970e)) (q (w 0x141438189c1087a 0x13f44ea811d0a82 0x22cc38f89dd0cca 0x23a426f84dd13b2) (w 0x109c3b086d1102a 0x25144fc89e90ca2 0x13760e689c3101e 0x263426e877d0ba5)))))) (q (q (q (q (w 0x27a432884270ec2 0x174c28e44dd93f2 0x1d8426e85790ace 0x27e44f48651084e) (w 0x25404881cd1386 0x12c425784ad012e 0x29c40e48788839b 0x72639184e11062)) (q (w 0x72426ec87b1159 0x198c27ec5670393 0x13f44ec451d839a 0x1bd227ec1cd0cc6) (w 0x1814554854189f6 0x18160e6865d0cbe 0x203e0e687230e71 0x15ac4ea862d11d1))) (q (q (w 0xbc4a285590aba 0x137c1ba4815839a 0x203a1bac72309c2 0x181440a837510f6) (w 0x7344ec84fd1386 0xdd650185cf0bae 0x162c4e186630391 0x1d820e4c1cd0ab2)) (q (w 0x1ac436e8d010e1a 0x27a43a784df89f6 0x17c2270c5f10ee6 0x72427044df89be) (w 0x13ec2c885f08393 0x23a428e89c309c3 0x26340e489d5003e 0x7264e589d906ea)))) (q (w 0x7242c3857f0d09 0x331a1bac98d1396 0x27542b984e3149a 0x12b404b80950122) (w 0x73438e84b1095e 0xdd42f884fb1386 0x919396 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,999917878492004448),(2,2605510317655895071148595694027008517016150246384830824452),(3,14942159955973048942596),(4,8080520683830677577876),(7,128657491853445),(8,32644797613770723289374765),(9,302086991478316143573893308441),(11,128657491853459),(12,128657491853475),(13,140204243140710),(15,5704785945),(18,810733699196231725),(22,257522057164194992526507319301),(23,6912860213),(24,8560226109437932511365),(25,574463724614254032468170547303),(36,13208400238713586335751),(37,15638241382),(38,828762948562387046),(39,13423403111),(40,14362927207),(44,1188963496839159812),(45,1188989885118226436),(46,65289853400915678338359429),(47,1044936280230731909),(50,974901),(52,1148535015250239645),(55,900803498022609028),(56,9408974484765070073881),(58,76776124642979724198789223),(59,3726625148993857298457),(60,9372085500767638888574),(61,212522434562944746281378621978594027842483066687766532),(62,56825417187140972093513861),(65,810742501396193341),(69,8043622684385975894163),(72,139103120818255),(76,14942214005766452543494),(77,15369789542),(80,1053967672365301863),(81,1053967672365326439),(83,9076640358562769715344),(84,93696104699460626340290579),(85,11678236816),(87,292185284589678529463749853209),(88,6916519578589406715916121169666054),(94,9408947487359381135462),(97,1044936279761125521),(101,1148553160883536104),(104,103367511405016790553763859),(109,117109062541376),(115,1387141674135920659),(119,30528955996465790372315142),(124,9334876759545113575452),(130,38085258972452033805811718),(148,1693418337855938585),(151,130855172620390),(153,113944505517479178828718100),(158,6288235307460345269194200354848786),(159,66195256380948201331654803),(163,8191327264457341788313),(165,7748456757111532191891),(166,534854781291855219797137703048),(168,819742003801809042),(169,35667148997762394196836372),(170,729663412841750553),(192,1031424932129742981),(196,905324692453490846),(198,129755862401169),(204,986391133604241540),(206,77078097654304170831085724),(211,9408947483511224983702),(212,138548934615068),(215,6936818042712181915796),(217,9408681751889541742758),(219,140202900643942),(224,9334890271445185151020),(227,138550545227828),(228,16980295759),(229,139103590187110),(230,16979378255),(232,8376927351593282970459234346778646),(235,9076766468696171503718),(248,20771662145633012813227876524625338397),(249,130857253314761),(255,28412966877252668214403097),(258,88521357631584),(259,88521357598816),(261,88521223381088),(262,88521223315552),(263,88520954880096),(265,725166411895406689),(266,963858841145106578),(269,881484945238682047069211500617),(270,1044949474571837542),(271,9408744802284324929702),(272,188574163861592),(273,125906363785364),(274,131403183644839),(277,254427431736997729691716607450118816051065502713298948),(288,1393944955634238029669111417706056277599240196),(292,846776247359135892),(301,1044961019779457187),(307,1324087980348203042),(308,1324114368627269666),(311,11208515686),(313,11745419366),(314,12282290278),(315,7010591510958125113494),(316,1148538315596882077),(317,842273747377504358),(318,819750800901554279),(319,1108011416508842086),(320,125908041466029),(322,1031448572972007557),(325,9335119983066211385372),(326,135805726679142),(328,860289795624386721),(338,1071985919501574352),(343,139104127500332),(344,7969952811029311627421),(345,463926292795432998),(347,139653815451772),(353,140203101831270),(355,1148553157460344976),(359,12913288357932669026327),(360,846777347407716500),(363,217903743264660562530653118484),(364,1387164214527172653),(365,8634035609228868255768),(366,7859218287996014067801),(367,846786653429897556466059370521),(371,13208332681419566948390),(374,139648782508177),(383,6789226072975619637384),(385,89070240825471),(387,76468911977138637335240724),(397,119989614136321549866778630),(405,1031425481550102664),(407,1108014165824995506),(417,102762421346443917250895892),(422,93089465064845414636953620),(426,959355790870741057),(427,30528070440149266311970841),(429,959366236768223379),(438,1396149973036613654),(442,16980320335),(444,247607956756588835575288610820),(447,855785096552431766),(451,1053962173263609884),(452,841834894010688850359902347284),(459,11363649248705267540013),(461,8560320675683251912867),(468,549710364511261551708943384731),(476,9408825884121054494872),(477,17047715904),(485,824254399589310608),(486,138550947848245),(492,4612149944718035689517),(513,140201021595750),(514,1031425481885745288),(517,119686534117683002794442758),(518,1143949493952536631),(519,2555776748051376657561661292544006),(529,11437373172956055117849),(530,9076829524041710059685),(531,17114718310),(532,100617461858437),(535,812187196472522363137763606536),(536,9076870068534930620518),(537,250093812170447533423001124868),(538,108312768168068),(539,109412279795844),(540,116009349562500),(541,124805442584708),(550,11953868503918762827780),(551,8634121187518869840077),(553,1044961021390299300),(558,1053968221517553861),(559,959355791340642368),(562,1026937276964864197),(563,954875284611965060),(564,1026932878649892996),(565,1026937276696404100),(566,1026937276964839556),(569,125909316288644),(570,1044953324540158054),(571,118210990497894),(572,14362935495),(573,9076870068534930358374),(574,100067035111527),(578,7859155248048000762003),(579,11363464595622852796441),(581,103366375415956),(584,9297978736455878959163),(586,140203705983159),(588,631420150645618113491829825714),(589,119311374540937),(591,959355791609077824),(592,1693418338057379913),(601,148380726074083326152151943372592503734278),(602,124824837894019089818902553),(603,74357129229059453252870342),(606,9076798001593970114583),(607,4353918045686252249124),(608,120407396073604),(609,3726571098101277630489),(611,1071984267951915110),(613,1053962174069383372),(614,269896318663066720822047588356),(615,59157542089216055076426124762620207172),(619,125358554259597),(622,226506308247625),(623,77078356120409078895386720),(624,122059280818272),(626,941364485729419361),(627,9076757450503478329493),(628,16980475965),(629,13909984572028655796244),(631,1513262256791060496),(632,12544348970109601751060),(633,936859234150260876),(634,14027432032),(635,125908377215149),(636,4158364442789934287320638729265276),(637,14027399264),(640,14026940512),(641,122607426191521),(656,107598235323379625314517013),(657,8560320691627378286695),(662,4746643452373866307779312733159587),(672,1062977068898582624),(676,8080651303615517114519),(679,999917878962077846),(681,9076770979995400216723),(682,9076766462650938220691),(690,84628386433217747979804692),(696,93393098625440303915671572),(698,102762421292397422382063641),(703,119311441764448),(706,119311441666144),(707,119311441272928),(709,119311307448416),(710,119311307055200),(712,119310501748832),(713,977398781112287329),(714,977398781111894113),(716,977398780306587745),(718,1071984268153323665),(719,1058473471150235812),(725,74357498087367087649906790),(729,70126147132839679772483746),(736,1044961021591658672),(739,1107983375740846212),(740,12913288357932669026334),(741,12913288357382577635358),(742,122610245099616),(743,140202699612256),(744,122610244640864),(745,140202699579488),(746,122609976205408),(747,140202699120736),(749,138552692867137),(751,1004422578033639521),(752,1144036915529629793),(753,1144036915530088606),(754,117111478493317),(755,13909259411126936436756),(757,122610110832736),(758,122610110439520),(759,119311038685280),(760,122060287901792),(761,15369535661),(762,122060287508576),(763,122059750637664),(764,15638012006),(765,118761215754336),(768,846815067318801235305653002262),(772,103366375415981),(773,16577388646),(774,129208187396260),(776,1148547110884655206),(777,15235047526),(779,1908838),(789,1135037413527871660),(790,118761551470745),(797,1144045712696664167),(799,138552692711449),(804,131406874861670),(805,16577650790),(806,131404995551334),(807,135803042062438),(808,17114783846),(809,16040943718),(810,16040452198),(811,7933059333877948137574),(812,1071974922304405606),(813,6936804533563976466476),(819,1148532267679088742),(820,9408803348528047005798),(821,139103590260838),(822,100617461874790),(823,1148547113166618726),(824,7416419871233148133478),(829,35667038317299051652522004),(830,13134581738870691110980),(831,124826092412250233525387314),(835,1067478471247413351),(837,9408947492306915147954),(838,14757962765303624187934),(839,125359560679527),(840,102815948365981),(849,247607956756579826726766428164),(854,11437373174605591011353),(855,17114693734),(862,93091014735465544235196441),(863,9334899277543049216028),(864,968391030155190375),(867,1648386740300103726),(868,115461003173990),(871,140203102093414),(872,17114062950),(874,851283146057449500),(875,17114095718),(876,309517654213071936775535353876),(880,16912474176),(882,8449626715836416032900),(893,972895731307683997),(900,15938536383717355175986),(908,2109620692288900978903601092263956),(916,139103590449254),(919,17114316902),(920,129757741351014),(922,1108014716520022118),(933,4612140928723895885849),(948,124830999178606649434103833),(957,1032479775680763189848315240468),(959,93393873420218248523849798),(960,14352044320389790793794),(961,14499438098204019703812),(962,14647012050793696116740),(963,9408740302525538148403),(964,103366958029716727928602697),(965,14794766178158820032578),(966,14610172612439680614406),(967,15089733908562725355524),(968,139100704637084),(969,31435797948646748888268820),(970,37782916756040582982565917),(971,3514709),(972,237708971168674583382570696710),(973,3547417),(974,846818388839539144148914872342),(977,3252489),(978,71335183677961896250147016),(979,140202632347720),(980,15385134061506068627506),(981,14462598659850004201478),(982,3481929),(983,14794640053176776130566),(984,3481959),(985,8707705476538151764125),(986,1703885825068828578298268649308164),(987,3219733),(988,129207046316134),(990,8634049121127262208148),(992,26296534919090384933167124),(993,3514649),(994,1062977069368271013),(995,139103590326435),(998,11363649248705133256724),(999,3547421),(1000,3514697),(1001,100617461989524),(1003,14362771575),(1006,1148557008972677321),(1007,3547437),(1009,2531609),(1010,228706338275416),(1013,113944653095951862753304596),(1014,9076626847212990832787),(1015,1053962173867958469),(1016,31435871731112846156939289),(1018,302086991478316143573624832025),(1019,3383611),(1020,77078097784923404170084504),(1021,837753651719577661),(1022,584378427566128469632441680012),(1023,100066363891861),(1024,905324691983728793),(1025,3547457),(1026,3187055),(1028,1139511872942653613),(1029,32519805371484503681167478438865655560670323720196),(1032,2190757759251544668352068463411268),(1033,14499618272979467206722),(1035,881506399244266231986502672420),(1036,900808995714924616),(1037,14610298737421724516418),(1038,1107989974287311011),(1039,15053020595190753755202),(1043,292185284737256998297772924948),(1044,3449173),(1046,15369347174),(1048,3383639),(1051,774708206148550700),(1052,855785096552513638),(1053,1139514621720625180),(1054,1139514621720789020),(1057,140204243255398),(1058,1144003375592931454),(1059,2072811),(1061,3514721),(1062,15237582615918338859061),(1064,468424944620576788),(1065,20771662145633012960815346511126167597),(1066,9372008967614943068263),(1069,3088695),(1071,729668911339962396),(1073,8449410519962276364451),(1075,7859159753297432445061),(1077,963859390498111574),(1078,1108005919353659590),(1080,810737003167514676),(1081,15237560108916392214578),(1082,89070240825408),(1083,9408654718194666209334),(1084,729666712316706840),(1087,9408681751889541537939),(1088,7261687008676477116619468741296198),(1092,1134996176338190460),(1093,954852191243370580),(1094,3416445),(1095,12617996332616766644249),(1096,217903743449146018765769744404),(1097,93394020850040255082283034),(1099,1108011415703437414),(1101,77078097798418257314799762),(1103,102815948365926),(1104,1031424930250670182),(1106,8560113493055747694694),(1107,76168230300974483495166005),(1108,100063544926272),(1110,206715098947657),(1111,959355791005073540),(1114,8634058128326919790688),(1115,1053962173800874068),(1116,1396149973036736534),(1118,117111143162004),(1119,1148547111690059878),(1120,846777347407552556),(1121,959369537115234437),(1122,1062977070777794662),(1124,855784544783220838),(1125,11363464594522804264965),(1126,828762947354427494),(1128,130857722814566),(1130,7221065244829320737840172030664740),(1138,463926292661215268),(1143,631420150608693100144670056551),(1145,4612077878327770497053),(1148,130307497607301),(1154,14362271847),(1156,463922444504809545),(1157,77075810226508333615022182),(1160,810737553594581141),(1162,1108014715043725414),(1170,7674638256168252833925),(1172,19949268479188367631859716),(1173,8707709976289488380037),(1176,3837319117088104030244),(1178,8449433028613221974118),(1184,118211795427476),(1187,76473634730983857935630489),(1190,51509674117993261889263145027350167556),(1192,977389983072723046),(1196,71637267486846572930695300),(1197,8560320675682781962373),(1198,7859159747248709148805),(1199,26296534919090384597655577),(1201,139103590326374),(1202,103367511472574634396368969),(1204,3657657088960268556605002278588695866428170308),(1208,837758600931737658),(1210,1148553160883363936),(1211,1693418338057363481),(1214,1693418337990156313),(1216,549710666816489904365827178568),(1220,8052879221495280024446808461721604),(1223,9408663722645611774099),(1226,119311307448385),(1228,125907370434662),(1232,120409074065540),(1233,579426064126848921316006887557),(1234,1148520721598988442),(1236,1108014716319056050),(1237,846776247694762132),(1238,8191327264458147430550),(1239,77076990962255236231798880),(1240,117661167190105),(1242,1144024266716463193),(1243,1144024818083045479),(1244,25691703047370651400871958),(1246,9408663733091710558361),(1250,55617340025843423485517960),(1253,794703),(1255,855785096552530022),(1259,140203706212542),(1263,102816485318804),(1264,855784546662498406),(1265,824258249557721190),(1267,7932955736791659724953),(1269,9113493306615820222627),(1273,8375637058863494217830),(1278,1108016365787439206),(1282,855784546460942438),(1283,11363649242107862163485),(1285,1108014716520284262),(1289,1022435876964573286),(1291,1031443076219551945),(1293,824255499100815462),(1295,267425577109543161499457191961),(1296,74357276780486346666967142),(1297,900819442350571592),(1298,84628054247696038992486420),(1299,64987179224166896868991112),(1300,140202900766822),(1301,1031425481885761684),(1302,129755794866248),(1304,3416373),(1305,3088693),(1306,13135149241901763043364),(1307,3416405),(1308,25234210844),(1309,16913072200),(1310,2072781),(1313,815249400096039060),(1314,2150158270771006118228631549427716),(1315,105015844192401),(1316,11363649245956354228269),(1318,2072805),(1319,23576710020813959689478148),(1320,13422567496),(1321,77076068507949713904205980),(1322,11437841596249796960306),(1323,1387141674270367764),(1324,11363757329598631878676),(1326,963886881912332360),(1327,11363757329598631878681),(1328,3481957),(1329,1607818055877165076),(1330,2743242137651021540630094790381612419944488980),(1331,9076843043636752343142),(1332,124258102992998),(1333,1062975418490331281),(1334,3383607),(1335,110514207752337),(1336,3383655),(1337,118761551200403),(1338,118761551241363),(1339,1134996176338190401),(1341,9076798002144061595846),(1342,3547445),(1343,6936818042712450351248),(1344,1108009767845666994),(1345,9076798002144061595798),(1346,11879686302),(1347,9076653868811560362128),(1348,140200551866512),(1349,959370087072440467),(1351,609131183648982553635815882898),(1352,2150158270771006118235229424582662),(1353,140200551833744),(1354,12819243169),(1355,2393542229418190908026593388707860),(1356,64382716314358482300223624),(1357,128106527227976),(1358,12544222866020157857812),(1359,7859114700806403817619),(1361,70125667436400930001584260),(1362,69218973125745250625945748),(1363,1603338098971279396),(1364,1450142),(1365,101715093749812),(1366,1026920231916568620),(1367,108314177724548),(1369,7969952822024025161860),(1370,11878793260),(1371,187474652233816),(1372,846777897163366547),(1373,116010624786578),(1374,6899906537417474252948),(1375,65289927187899670227787924),(1376,12544177830023884120084),(1377,1531271707766587412),(1378,574473094970082794893887996036),(1379,120411020501140),(1380,74357387487973486938742937),(1381,103366442524835),(1382,574473093789347045242760659076),(1383,35667149038294789903327252),(1384,3416421),(1385,74355727132375418508853392),(1387,1396149973036736550),(1388,959382731456159892),(1389,972894631594729634),(1390,905324691849511070),(1391,905324691111264392),(1392,1697886199932551188),(1393,1107986675685154966),(1394,905324142563459230),(1395,13135108657825653981220),(1397,972894631594573981),(1398,96716463916148333144834080),(1399,8449581680389965390002),(1400,2072749),(1401,609131789255712101706524459157),(1402,56826413405906990548598932),(1403,1139536064278995076),(1404,9408668240540568117398),(1405,110513066713241),(1406,108312969625746),(1407,139103791874221),(1408,2072685),(1409,267426182052135883570458206230),(1410,118211795656857),(1411,3791264174277464075806113353142517223489970182),(1412,8560320675683251806344),(1413,905324141422518374),(1414,125906430828680),(1415,1135006073687121981),(1416,1044936280365121672),(1417,30528623955077411402825733),(1418,855784546460967014),(1419,1044936280432205960),(1420,837768498280669245),(1421,11363649242107526488084),(1424,124809067012244),(1425,842274297670394006),(1426,1148520721666203798),(1427,16980074653),(1429,139648446242844),(1430,8560320698773063123077),(1431,846779546565075101),(1432,7895936133009253769302),(1433,118211795460249),(1436,139104126533696),(1441,1062977070777671843),(1443,7932955736241769693334),(1445,140203303501999),(1446,140203706007647),(1448,99135754527523827993837585),(1449,103367511432038939215175702),(1450,860289793879400594),(1452,421967250557172199599835663569579493425156),(1453,1603340847884836900),(1454,1387144423317872676),(1455,6653284013773808845578436851466244),(1459,1531332181040472084),(1460,10470006812),(1461,16912711708),(1463,17046929436),(1467,959382182840967301),(1468,129208187396292),(1470,120411020501188),(1475,120410819035284),(1477,1031443076219551949),(1479,262469585527588075253608267780),(1481,11363577188362316185625),(1482,3837319117087701352484),(1483,7932928714643804045465),(1484,1582191373794443236556237485244420),(1486,119859250946199),(1490,968378386040152217),(1492,206715098931273),(1493,257522057164172485525500239908),(1497,139103590695093),(1499,7221379649562506678158901750562836),(1500,102762421346442267177754649),(1501,102762421346442267177951261),(1502,7969961829224420925593),(1503,13134568225872584286281),(1504,12544200349672563974212),(1505,17047142519),(1506,968375087236694163),(1507,17046683745),(1508,1053944579265757355),(1509,14227873876),(1510,837755296960454709),(1511,31435797948630255207292957),(1512,13208400242012121243718),(1513,217895582757038166813528195080),(1514,13208332683068834390054),(1515,11437373172956055093273),(1516,9076761955752708694168),(1517,7932955736791659724959),(1520,267426484283635823224025587732),(1523,118211795820692),(1524,1387141124380139545),(1525,11437512780696078565398),(1526,1387144423317872660),(1529,1067482319874031792),(1530,972895731307806868),(1532,1062978718635786411),(1533,227807566732857313112256561172),(1536,14351864145614343290884),(1537,6936754980772258152593),(1541,122060489269402),(1542,999868390804242486),(1544,9297888682611179692156),(1547,103367511405016791560798230),(1560,130855642439825),(1561,14362787959),(1564,7564011834922329342085),(1565,1112493574183149738),(1566,228705331486793),(1568,1044961020786090148),(1569,140204243247294),(1570,8670825501388973645981),(1571,102265050865717),(1573,7969898764533436194964),(1574,8191327264457341984921),(1575,1148547661311639727),(1577,6789122479188067024985),(1578,855787295844180131),(1581,74355948502314252198355094),(1582,1144017671593074814),(1583,828757450333233285),(1584,1148548761762906295),(1585,117659959255191),(1588,108203214782563847118823462),(1589,8032096675049588280127517135863814),(1591,70126147164364328548991108),(1593,93998336303003415255498774),(1595,6936818041063988297868),(1597,139654889193537),(1602,94904624722236330264117290),(1603,128657491853376),(1606,120410617667743),(1610,1053962173263970376),(1612,16980025501),(1613,12544222869320035377172),(1618,100067638698036),(1619,11363577188362718978073),(1620,74355727132375418844512392),(1621,1139541008322428956),(1623,1540282755446382614),(1626,139104127500352),(1627,11437512782895235981337),(1631,84628054328761381772492817),(1632,140202632265911),(1636,1531274456747122755),(1638,116561655046169),(1639,12544348970109601751108),(1640,65289041744179733653012613),(1641,102258474131485),(1644,13134568228071808999492),(1647,12544182333623511719955),(1653,28412966877252667945926681),(1654,7221379650771543236788617971671108),(1655,1022435876964696212),(1663,9076622342513851834518),(1664,9335079440773625299144),(1665,68916741679864737452097736),(1666,8412688192243150454984),(1667,972894631594533017),(1668,1531274456680013844),(1672,855787295844049043),(1673,9076761955202818662552),(1674,11363649259700249575429),(1675,3247009800328629886995),(1677,9335007363934375321684),(1678,139103590695076),(1679,118761551454356),(1683,56826376503412194704334981),(1684,2393557092557860895820887300947988),(1685,1144036915530088609),(1686,2190757759251544686370865824809028),(1687,103366240968768),(1689,113945612425733335698653254),(1692,1022571721747150195846537592854),(1693,846776246285312044),(1694,118761685950660),(1695,103367511432038939215175750),(1697,207996898847158477818741964804),(1698,1044936280431190025),(1700,1044936279761002629),(1701,3434420939639543337634424304236807586849013764),(1702,9076626847213796245527),(1703,31133566489239492302782484),(1704,124825944703176459411832854),(1706,103366957998189880329822233),(1709,4605438757239141006403171110384577788753887270),(1712,15975276702193544249352),(1713,900816142943199364),(1714,11363464594523139924003),(1717,1032479775680781205898776838204),(1718,226506308231241),(1720,196270745256024),(1721,35667296643782474791059492),(1722,130855843995824),(1727,846776246755074196),(1729,103370499912668569821438037),(1731,12544240881519320178708),(1732,999917328065290387),(1734,881506399096678750456002289700),(1738,3984965149813752881188),(1739,1139512972387123356),(1741,7969822189595405746312),(1743,7969817686545936883848),(1744,7221379650771543236786418746949652),(1746,3837377677628094578708),(1747,64382716314359581811826824),(1748,3837337146331765317661),(1749,3837319117087835594788),(1750,122060488745107),(1754,138542559174685),(1755,954846687443263509),(1756,109413689352324),(1757,1026937276964839561),(1758,7969822190145161576581),(1761,117658147291287),(1762,7563885732483294240901),(1765,963819254229499929),(1767,11363577191111498047517),(1768,99517413433497),(1773,100617327509568),(1774,1067478470241067140),(1775,3837359664329901973529),(1776,1144013822228578430),(1777,76774648705282250026295422),(1778,1044949476518174896),(1781,982944340424173133789904551940),(1784,8560118009301302313093),(1785,1044936280432230533),(1786,1148519072331612335),(1792,2535603290470288584192343247396889),(1793,1148553160883134647),(1794,9076626847213796245663),(1795,4381456082568430915963916080717860),(1799,999917878962077875),(1801,1107988325019869359),(1805,1112518865903722660),(1806,32644834507274264206811172),(1809,1062977070777917636),(1810,1144042962843959422),(1811,107598235323386771469148165),(1814,99517748945029),(1816,74659729681894429093560452),(1817,999919528229429405),(1818,130306759041148),(1819,130307497607292),(1821,16980467900),(1822,729669461565677620),(1824,8191327264456200888467),(1829,8449455562006669320340),(1830,881516070650823149021578207252),(1831,107606942218116409842016276),(1834,130857454641328),(1835,1031441424669900933),(1836,846779546632364180),(1838,1031443076219478164),(1839,17047715966),(1843,905319193217540233),(1845,118761551708293),(1847,138548934582325),(1848,138550008324149),(1851,7010591510956984156304),(1854,1148518522240049296),(1855,1139541563179376841),(1863,1108011416508842147),(1868,1053962173935091798),(1870,1108009767576944787),(1872,13135149190774271000644),(1873,70730720768154582065520804),(1876,1148520721598955670),(1879,139654956302436),(1883,139104060137645),(1885,1053967671761666148),(1887,6789185531782209126533),(1889,1053962173263577112),(1890,954865381221572661),(1891,16912228416),(1892,2064481),(1893,8560320698774472695972),(1894,140203706245335),(1895,9408668240540568117401),(1900,8560320698771720806533),(1901,17046446144),(1903,815240603264786496),(1905,56826413320329801267052684),(1906,6789108968389319229585),(1907,113945612353666944493731862),(1908,6789217068525211033733),(1909,963869837133758550),(1910,954862637879017556),(1911,99516876472384),(1915,6789226074625692434568),(1916,55617339989812977199136901),(1917,7896017197248293642301),(1918,810733699196231739),(1920,9371648620262064889941),(1921,7969961814379738636420),(1922,65289927187904619238072468),(1923,1139513522411446436),(1924,8449581680390435315910),(1925,118760746303633),(1926,1139514622123343916),(1929,972894629648547993),(1932,7969817698090406273160),(1934,972894629782790297),(1936,13134545706773861965860),(1937,7220993435544912735908521325641796),(1938,9335038892430503157908),(1939,1139513522411446420),(1940,125357748953229),(1943,9335119974269716103252),(1944,16979959965),(1945,1135006066506440733),(1949,954866487243513940),(1953,13134581738870489555012),(1955,828761848245592211),(1957,257522057164172482776452735012),(1958,9371761230047717007486),(1962,10404346509172259651611),(1963,886400735498763035597200678959),(1964,139100503318701),(1965,9297974253752610160668),(1966,999917878961954963),(1968,116561655931021),(1969,1135008823070654518),(1972,99516876472364),(1973,6678464537692285845532),(1974,59155351846500615702434801537751228514),(1975,12618036868861838139465),(1977,102762421305909871135793181),(1978,1135006622973837436),(1980,8560118013149794566307),(1985,1139514622123278364),(1986,55617339985314324970913836),(1988,7971754532725210340484412470247428),(1989,968374536876777616),(1991,1387155418501259283),(1993,9334894775594569146392),(2001,7859128216003466666008),(2002,9335025395926883016861),(2003,6752319077326712242228),(2006,564561111473924030507882152068),(2011,15200513451097743081492),(2015,11363577188362316259333),(2017,16980025517),(2018,11437373172956323569689),(2019,16980074677),(2032,703179261901438377002587602964),(2033,9076653868811761893526),(2043,579417600612967842296559280261),(2048,1139539363216670806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480438 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec299811d0421 0x153c0ed80910a22 0x17c406484fb009e 0x73401789450bea) (w 0xbe4e583750392 0xbc2e9877313d1 0xbe4c689cb0392 0x2462fa80c90be1)) (q (w 0x340a04ac4f50be1 0x29c426e40978a22 0x73612a860c8393 0x128a1bacaa90ccd) (w 0x173423b87b90fde 0x131a256c4fb0b16 0x1262143c6f3050e 0x126628888bf0136))) (q (q (w 0x128a257c2551e8d 0x175c3b344b189f6 0x13f628185f089c7 0x5ae0b587ff06c5) (w 0x279228ec87b12ed 0xbe4c6802f0ef2 0x2482302c2551559 0x96a342c8d9003e)) (q (w 0x19041b9425b8cea 0x141c09b88730a8a 0x20c453687210aee 0x169e2d387168c83) (w 0x138a37dc5a30e2d 0xdac17344e38dbe 0x3c18147ff8e0a 0x17ea181c0170032)))) (q (q (q (w 0x15cc39c480f89ea 0x3ec5708976902b 0x22fe0178a4e9167 0x2e62474c02f16b1) (w 0xbc1204945805e 0x1e36017878c8483 0x26240dc02f1035 0xbc3d54099805e)) (q (w 0x1ebe01787ae8f57 0x204a40fc02f103d 0xbc3c54813805e 0x1e0601787808f17) (w 0x102a4c6c02f1521 0xbc207440b805e 0x27060178b8e881f 0x10ca4e1c02f1a95))) (q (q (w 0xbc4a64433805e 0x1e660178798929b 0x124e5c02f1489 0xbc0584005805e) (w 0x202e017880a8163 0x12ca4eac02f160d 0x50467f402f805e 0x27663c2878c8967)) (q (w 0x5324edc5cf0995 0x6a0a6c94114ea 0x194c152401b8ca2 0xcc43058716854b) (w 0x1aa42e688b48ca7 0x28043a785f10a22 0x15ec4da856b09f6 0x1a924dac1570ab2))))) (q (q (q (q (w 0x17e425644c98992 0x14443258477096e 0x12de2898a16895b 0x1782352c60d1d45) (w 0x64c0d745e18b4a 0x27761ef82d6835f 0x279635386b3116d 0x175c3af8aa90de5)) (q (w 0x27be035829a93d3 0x27e639585d30ec9 0x26422a0c6790a81 0x2c9c4864a038ef2) (w 0x284628080009413 0x22dc36686a90ddd 0x1b3627a85010156 0x12ca50bc4fb0951))) (q (q (w 0x1adc79744b38c16 0x13ec2e685f09433 0x15ac666857b13da 0x2a143784a1d8ab2) (w 0x28fe2c285f0945f 0x18845ad85fd0ca5 0x280c35c89f48c43 0x23aa1f8c3f10eae)) (q (w 0x109c46846539cfa 0xfc450189f49483 0x15362e9854c87e3 0x9d430b83190531) (w 0x1082522c24d0716 0x32a210c655084e 0x272a065c4270bf2 0x2bb20c2c183030a)))) (q (q (q (w 0x23a448681fb061e 0xdc44fa813b1a36 0xf0c19484010ef2 0x188a0fdc71d134e) (w 0x7ec474c23b088e 0x27d479d83e712f2 0x2b4447589910ef2 0x21f453687691006)) (q (w 0x24b4456887b110e 0x258432f85ff07e2 0x1dcc4c841fb93e2 0x7ec527c9f71497) (w 0x296e3b589f483f7 0xe7c0e782a90209 0xbcc38386ff0742 0xf0c3008545015a))) (q (q (w 0x4b41ff8a930c86 0x1fdc4188a7112f2 0x21ec0d983850702 0x22ec15988ad04c2) (w 0x11fc32f85ff0e3a 0x27dc39684710ace 0x27c41f8892d0716 0x26440fd8a4b0662)) (q (w 0x286435488ee839f 0x226a0fdc35f0ea2 0x176428b85a91b12 0xf9c3a787331432) (w 0x292c4fb81fb07e6 0xcc423f804f13ea 0x2e5a0fdc1cf13da 0x1de40fd438584c2)))))) (q (q (q (q (q (w 0x27da0fdc38b1322 0x18063a1876f00e2 0x1cac3a787f91431 0x226e4fa877313ee) (w 0x153c2fa8eed02d5 0x161c2e985531c1e 0x7ec23f804f0efa 0x27b43b989f70e56)) (q (w 0x180444d416b839e 0x13c1f8816b11d6 0x7ec0e789ed08fe 0x16442fd416b9322) (w 0x5ac4e384fb039f 0x2ac33c8b4a83f7 0x27dc0fd8207041e 0x271c27d89910ee6))) (q (q (w 0xcc476741fb82d6 0x7ee5e581fa8a9f 0x25e2300c31d136d 0x226e1e183d51412) (w 0x80427d85d70bed 0x2a544fc420183da 0x15642b5800113da 0xffc66089609177)) (q (w 0x221c401842b15da 0xf9c4bc88bb0e72 0x1df427d85d70ea6 0x264431f889b0402) (w 0xfc4496830b1552 0x271c4f8865f0e3a 0x293c0fd88eb02d6 0xcc41c5821e8403)))) (q (q (q (w 0x1ab4322896104c2 0x27b443d8a6d14e2 0x28744bc85850e72 0xf9c36285cf0be2) (w 0x15043a986f31432 0x197c2ff871d09f6 0x5ac4e3867913e2 0x7ec475863f0402)) (q (w 0x5ae4c8877d149e 0x173c4f48aa90d99 0x185c397801b0da2 0x5ac4fa8a4f03f7) (w 0x7ec4fb416b9796 0x280c0b541fb8ee6 0x1bb426887a482d7 0x26c02580cb118a))) (q (q (w 0x296a065c42702d6 0x2642100c16b12c6 0x1b360b589630c7e 0x279244dc5cf0035) (w 0x109c06584791d9a 0x32e0b586cf0ca2 0x32e065820113ed 0x19c47a3826f1115)) (q (w 0x26c12a8391050a 0x5ac36688eb0196 0xda43a180708197 0x1b3652689f48403) (w 0x27dc0b583f10402 0x222a100c9911496 0xe447a386390066 0x1ac412a86750f8e))))) (q (q (q (q (w 0x8044758a0313ea 0x32e1b480cb02d6 0x18fc329838b14d5 0x292c4fb83310e86) (w 0x5ac4c880cb12c2 0x176a065c16b0d9a 0x26440b580cb0d62 0x5ae10680aa8197)) (q (w 0x27d2100c14502e5 0x34ca1f8c77915e2 0x18fe33188ad08e2 0x159c329c2391b55) (w 0x29344f6896113e2 0x1d8c2e98a930d9b 0x27dc06589490ec2 0x22ee27d89c70a02))) (q (q (w 0x22ec396872b0d99 0xf0427d89c70cc6 0x1df44bc80cb1292 0x1dcc4fb877913ea) (w 0x42366c3f1125a 0x29343a789f10d26 0x25241e0872d12c2 0x1de44fa89790196)) (q (w 0xfc4496877313ee 0x231655486f09177 0x1d842e785d71432 0x1de44fa877d0d9a) (w 0x1b3645d877313ee 0x12044e386790961 0x156421e864308de 0x1f845ca8bab14e2)))) (q (q (q (w 0x197c2ff82d90472 0x1b343628a4d13e2 0x1de44fa83f1125a 0xf0419180650efa) (w 0xfc6065894912f2 0x7ee3be81fb0bb5 0x120645081411269 0x298a0fdc3f103f5)) (q (w 0x144c56388d501c6 0x1adc35483bf1c4a 0xfc63a787530d26 0x191c1c783390709) (w 0x2eac538896d130a 0x2a9c2ff884f1e96 0x10f42378477079e 0x2bfc25584a91272))) (q (q (w 0x280427d867900da 0x15cc2ae88f713a6 0x1941f889f7003e 0x15643bc8a150efa) (w 0x293450a43858e6e 0x144468043f18ef2 0x15cc2b389f71402 0xc6435c854113a6)) (q (w 0x283c1c282391272 0x28543be855907e2 0xa3451043858ef2 0x2ac3128f0b0bfa) (w 0x1bcc3f3865514c2 0x10f4554834f07ee 0x14c42e880e30372 0x17c42fd8ac71cd6))))))) (q (q (q (q (q (q (w 0x19944e984fb0b16 0x144c70e865d0cbe 0x1aa449c8e250472 0xefc34986b70d72) (w 0xa361a287530e9e 0x3fc32a865f0f25 0x2aa405589190de6 0x17ec10382ed0416)) (q (w 0x12ac49c843d0472 0x13ec33c806d15fe 0xf3c6c643f193ee 0x2fb466944b18472) (w 0x1d5c48c83eb01fe 0x12c449c86b91e62 0x221c43e8a7d15a2 0x19433284430e72))) (q (q (w 0x28541c2828d13ee 0xfc21f5c77d0ef2 0x23dc1f589d30b22 0x1df414689f7003e) (w 0x3abc1c28779142a 0x2112146c779142a 0x12ba1c2c113020e 0xa41a743eb8722)) (q (w 0x52c05540298056 0xae0a081071dca 0x28520a5c7791339 0x72e12a814b0396) (w 0x1f1c31c80331089 0x21121f8c2550d62 0xe443e383f10302 0x72e33a81cb07d6)))) (q (q (q (w 0x60414e831504f9 0xe44006806312b6 0x72c72f418184aa 0xfc62c685328397) (w 0xe4456c899d0efa 0x1df42c644af823a 0x28dc5688cec8bb7 0x1cde11989ca8d9b)) (q (w 0x142428580fd0a42 0x28dc56885250a56 0x28041988b969143 0x1c7438f8bc304ea) (w 0x9d439a48bb8722 0x20544fb47358c2e 0x72c5078665095e 0x16f440f48159176))) (q (q (w 0x3b4292878f0b62 0x33643818603004e 0x187c72685bd8c4e 0x23be2b986650886) (w 0x31741f989191602 0x28dc568814b142a 0x26fc469881510fa 0x12bc4fb81cb141e)) (q (w 0x27dc2df82b6902b 0x1cda15bc693095e 0x24e239bc69f0d2e 0x148407e873715f6) (w 0x149429585090a16 0x27dc4df88d3056e 0x24d60e58a0f095e 0x28544dbc3f318b9))))) (q (q (q (q (w 0x283c6e889390d3a 0x35c449a49e58396 0x24d645d89e51232 0x36824f2c8bb1ae1) (w 0x234c4f2861f0b7a 0x283c25789f7137e 0x20544e989350396 0x26741f98c7a8b7b)) (q (w 0xe44313822f06ce 0x35c408a81cb141e 0x22ec49a85bd1232 0x23321b3c81513a6) (w 0x16f619882751c0a 0x16242da8bc11401 0x9cc58845b58b22 0x2aa40848d9a84e7))) (q (q (w 0xe44338829f1bc2 0x283c32f865d00da 0xbb405549358396 0x9bc7a68d9b02fa) (w 0x283c32f8273126a 0xe44036865d0396 0x26dc7808524926b 0x16d45008a150a0e)) (q (w 0xd9c49a85910b12 0x20544e984af13ee 0x16d65e3859086cf 0x2b4a4f2c81513a6) (w 0x280e513814905da 0x282633c84fb0955 0xd9c21e89e5178e 0xd9e40a89d300da)))) (q (q (q (w 0x16d445d89350e71 0x274c1b38a3710fa 0x12ec42a4367902a 0x280a42acddd08da) (w 0x3401f80330662 0x13ec254847710aa 0x15bc50086791412 0x1b41b385590aba)) (q (w 0x72c1c8881513a6 0x2152019c4af13ee 0x2f1c33c8a0909f6 0x1c3c71684af0396) (w 0x2aa21b3c06d0066 0x19c414f835d1b36 0xd9c2fc8ac50c9e 0x38b40e584af0722))) (q (q (w 0x1b40198c5d0e1e 0x19f408243678b6a 0x190c5a881d305e6 0x1f447b78c1717aa) (w 0x22144188a7115a2 0x17fc221887b10fa 0x1a5c45045b588e2 0x2b44477869f056e)) (q (w 0x24e439c887d146e 0x28544db88091232 0x110c33285730296 0xcc387836713a6) (w 0x283c25789f71176 0x26fc46983910396 0x23dc00f899c8067 0x3f1c50a41cb8066)))))) (q (q (q (q (q (w 0x10140948a0e856f 0x257c0b0830b00a6 0x285464c891903ee 0x29b43e1887b0ef2) (w 0x15645e186ad0fe6 0x280409b858b13a6 0x72c4fb877d0afe 0xd9e01988f712da)) (q (w 0xd9c4c28779056d 0xf9c6f18f06856f 0x72c4fb8c7b06cf 0x84404f8adc895f) (w 0x17c42fd85d10c9f 0x34043be88b509f6 0x14cc1ae8a4d0d52 0x1d4c3a78fa50066))) (q (q (w 0x1de450a81cb13ee 0x2242338c99d056e 0x2b6450080e30ad6 0x23dc0e589f70a22) (w 0x7dc338896d0066 0x1de450a8fa51232 0x23dc15b84af130a 0x26740e589f70066)) (q (w 0x4a442d86ac856f 0x162c2bf89d31402 0x1adc3548a0f0f7a 0xd641a8877d149a) (w 0x1de450a874f0ea6 0x397a1a8c8f713ee 0xadc1a889851f8e 0x72c4b68033133a)))) (q (q (q (w 0x219c42241cb9786 0xade5458acb1bc2 0x140415d868917f1 0xa5c116806f013e) (w 0x21145ec826d0e16 0xcc3e981250222 0x1be0e583310716 0xd4629b858b08d1)) (q (w 0x2c00a811115b6 0x34042bf806e895f 0xd9c7ac82990cf2 0x4940aa826d0716) (w 0x144c2578de10fa6 0x1d3c35b86a91c4a 0x18643be814b142a 0xcc47b801f13ee))) (q (q (w 0x2992037c1cb133a 0x1bc1858bc913d6 0x38c092815504da 0x144c2578de10fa6) (w 0x26d435b86a91c4a 0xefc198877d0e9e 0xe2c1b38f59056e 0x72c03c891903ee)) (q (w 0xcc47b801f13ee 0x52c50a8619133a 0x4443e3815480df 0x1bc5078223024a) (w 0x7c4fb814b142a 0xcc47b81cb133a 0x15dc3f589768067 0x3cc1ef80650b7e))))) (q (q (q (q (w 0x1e6146895480df 0x52e27d820b039d 0x1e64ce803300f1 0x72e11c86651729) (w 0x12920e7c06517d5 0x3a7205cc0bf0172 0x13d423342b7866e 0x1bd426c808e86cf)) (q (w 0x119e2808067019a 0x136611c869d143d 0x19c6036858f02f9 0x1afc46b8f9311bd) (w 0x1ef61f3896e8d13 0xa123e3cabb06c9 0x9bc260428584ae 0x1fae3b5895284df))) (q (q (w 0x1bb236ac6d512dd 0x164462547f389f6 0x162c27d85fa9013 0x17d427d8596902b) (w 0xf4424348458bee 0xc3c186878c90ab 0x22ee51a874e9123 0xa42469c20f0bf5)) (q (w 0xc265498a890612 0x2aa49ac7610eca 0xafc1fb495f841e 0x24418485f492db) (w 0x1cac2c389f90ec2 0x261628a84388613 0x26d610782070155 0x1532337c4790cdd)))) (q (q (q (w 0x26de2bf85110e56 0x2aba4dfccd311fd 0x46c44449e5807a 0x3b6471849eb93ea) (w 0x1b42c8817a941f 0x283e3858a0e943b 0x161a510c675129d 0x21aa51ac17b0ee2)) (q (w 0xd32527c10b0236 0xec40c434d8646 0x298e3b8858c94b7 0xaea492c0371249) (w 0x5141bf84130c1a 0xe6c17b8aa90632 0xcec136824710c6 0x1dcc4c5439b871e))) (q (q (w 0xcf473e89d310c7 0x19c031839b1032 0x176e2ed817894cb 0x29ae0b9877d041d) (w 0x41c3be820f08cd 0x2be473e8aa914d6 0xcf40a0877313a6 0x2994586898b0016)) (q (w 0x197c4e6838f0cba 0x2a4c3b244678cc6 0x274c47c85d114f3 0xf43b986390efa) (w 0x81a507c11b141e 0x51450781730efa 0x95c4ad831d1552 0xe6c53284671032)))))))) (q (q (q (q (q (q (q (w 0x198c32f898b139a 0x37c2233c38f0cba 0x1dcc4e94a0f80c6 0xcec546ce7d14cb) (w 0x9c46f98a919032 0x262c1c78aa90156 0x2a460318a909543 0x2a840a2820702e6)) (q (w 0x2a864c5838f14a2 0xc7410785011249 0x2c5c40c877d124b 0x2ab6033831d0542) (w 0x2a461c7898b1522 0x296e1508b1714b5 0x29f457c831f0691 0x1ce43b9888713a6))) (q (q (w 0x249c0bd83cf0ab2 0x2aa418c8145040e 0x38c5288a9114b6 0x1c741c78aad1542) (w 0xa72528c98b08ce 0xca52dc26d048a 0xa8418e87731cfa 0xe3c52d881904a6)) (q (w 0x2a32129c3311316 0xcc41298a5b80ce 0x94e4c58a511286 0x29461988a5b1315) (w 0x2a36198838f06c5 0xcc136872d1951 0x2a3408c87731032 0x2944198898b071e)))) (q (q (q (w 0x5a42fd4a239446 0x39f4571820f0a02 0x1dcc3be828d0e5a 0x294619d898b071e) (w 0x1df45ca820f18a5 0x1cb473e83810f0e 0x2994546c38f1316 0x90c49383cf14a2)) (q (w 0x8bc4c584670676 0x2ef42998a5c94a3 0xc7c38a8b950ab2 0xf3c43189d3151a) (w 0x2064127803b124e 0x8bc141829514a2 0x250c1298467009e 0x28b214ac98b1446))) (q (q (w 0x29845ad87790d26 0x8e41e78a490fce 0x32bc2e187a694a3 0x157439c887b1062) (w 0x29f456884b094bb 0x1a7c443887d1a86 0x8e41e78e1d0e72 0x158c107805c8963)) (q (w 0x29744e384b10ab2 0x279c1c189c9025a 0xc9419387871cfa 0x1c741c78a51063e) (w 0x744c588b108ce 0x257c0be405d8e5a 0x158c4e3811b1b36 0x271a258c5590aba))))) (q (q (q (q (w 0x260436085d30ade 0xe3c2ac84b11392 0x373c4b944b180c6 0x25ce75f8b25120e) (w 0xe3c3608149138e 0xe3c4b949819316 0x2d345a949739316 0x9c44b9812d06fa)) (q (w 0x14341208a2c92e7 0x31842e185430a1e 0x187c33e82350d26 0x1fc020843d1b1a) (w 0x4b40a2837d0156 0x742ff899f1162 0x46c4e486c5124e 0x25cc4e3811b0bb6))) (q (q (w 0x1b1443e8ad11062 0x17fc43d8a710c8a 0x29f44c089c904c2 0x119c2588739110e) (w 0xc6414b82710e3a 0xe3c031805d124e 0x1ae4495407f9316 0xf441e9890713a2)) (q (w 0x249c18c807f077e 0x2a6c532898b00ba 0x262c511894304a6 0xc7473e405d852a) (w 0x299403fc33b137a 0x262c14a805d1032 0x94e19d8e7c80bb 0x10a214ac3111ded)))) (q (q (q (w 0x1ac437a43118232 0x1df418e89d10a02 0x274c73e8a9b0ef2 0x262c30c833d0ee6) (w 0x250c3c38a508963 0x1df410781730212 0x274c3968e7d0706 0xe3c25889cd0ee6)) (q (w 0x1740a0833d1316 0x17419e898b14b6 0xe3c1268f468963 0x1bc43af87a68a87) (w 0x1ae418c85010706 0xa344e8872d1cfa 0x250c3b9877d0ef2 0x50425889270a86))) (q (q (w 0xe3c4c5805d067a 0x41c5f689be80bb 0xc9435144b181c6 0x221c53e84b08a87) (w 0x29ac08581fb1752 0xe3c033828d10fe 0x1a8a258c14100ba 0x176e1738bd50c0e)) (q (w 0x2e5c28c82710055 0xa32303c33d071e 0x12c619e84b11cfa 0x2e52351c2f31251) (w 0xbcc49487070432 0x1c740e88d390a8a 0x276c26f475f9062 0x27b43a786b70d52)))))) (q (q (q (q (q (w 0x27fc39c8ba90ab2 0x28c43be877910fa 0x132a3c3c71d0692 0x1d3c56386b70d52) (w 0x1de439c89ff0ab2 0x5f4138895e8997 0x1fc4358063052e 0x21aa40cc38f1552)) (q (w 0x94e031806704a6 0x125240cc58d1031 0x293c265492b8d8a 0x29c443d8ba913da) (w 0x2074130892b0c8a 0xc8c4bd84150366 0x1c741c7831f0e0a 0x366c40c492b8e5a))) (q (q (w 0x1df4129838f0b1a 0x221c53e8347045e 0x38c07f89ed0996 0x174233871d0f0e) (w 0x24ac3ac84b107a2 0x26ba265c05d08ce 0x13c265877d0b0e 0x206638685328997)) (q (w 0x2aa495c38f1c26 0x1dcc500495f80ce 0xc7419549739326 0xcae12b8063071e) (w 0x2cb417c837b1d7d 0x19d4389838f12b6 0x26644c984cb121e 0x39f4188894b08f2)))) (q (q (q (w 0x263a188c32b12e6 0x12c44a5432b9662 0xc4443583eb06f7 0x26644b987591326) (w 0x94c654431188f2 0x5419d826d048e 0x25cc396838f0622 0x2b7431786f48623)) (q (w 0x39f46fa809d063a 0x19dc22d8aaf093a 0x12040288ac9071e 0x26064b9872d00da) (w 0x1c4c19e828510d5 0x1444c08a6f1cfa 0x1b433b84811612 0xc464b9838f0622))) (q (q (w 0x129c4c0c77d0b21 0x264c38981b700a2 0x9d20dbc06d12e6 0x39f410f8a6f00a2) (w 0x6de4b9838f036e 0x38c2ac853513d9 0x8e43c38b9511ca 0x1c5418f89731326)) (q (w 0x272433083311296 0x129e18889fb036e 0x129c4978319141d 0x1cb41c78a930b56) (w 0x21ac0db847912e6 0x299a2d5c33d0676 0x16ac02f892f094e 0x1c4c19e833b10d6))))) (q (q (q (q (w 0x11e44b9872d071e 0x27433444a7836e 0x264a2d5c9731cfa 0xa84492899f8efa) (w 0x19c04e838f1552 0xe3c18e8b16924b 0x26be4b98e7d00ce 0x2a7c34385a7033d)) (q (w 0x83c06485930dea 0x3c64084898f02e6 0x21ac566814110fe 0x2aa4033872d071e) (w 0x24944b98e7d013a 0x25cc73e8311135e 0x9341bd45a78b56 0xc5c02f82a110d6))) (q (q (w 0x19c2d585a705fe 0x6dc2538e7d013a 0x25cc3ac8993071e 0x6de195897280bf) (w 0x381462f82ff10d5 0x1cb43f682531cfa 0x21da195c973071e 0x252c1988f471dd2)) (q (w 0xdee1b4822f0472 0x19c10789c510d5 0x252c1988e7d1c5a 0x14e2253c973071e) (w 0x243c4f68b310b1a 0xdec25384cb11ca 0x27244b98993071e 0x156429c89ec86f7)))) (q (q (q (w 0x1e1c5ca844301c6 0x25ec4a583231756 0x1fc0d9822f1dd6 0xdec00a833b04da) (w 0x25cc4c9838f0efa 0x27ec30b85ff0cba 0x17c33c89c90622 0x16ae121807e86f7)) (q (w 0xa543d983f51a4d 0x132c129886b121e 0x27fc25386b90962 0x264c1c7877d0ef2) (w 0x25cc2d583190eb2 0x93c3f6886a852b 0x24bc2d582950506 0x17c30b867906f6))) (q (q (w 0x17e4b9872d071e 0xc6402688010529 0x24bc4b98253071e 0x1ff2026c05f15fa) (w 0x21625d84d5010a 0x2c2348da708d9 0x21414186f4852b 0xc5c14a84d509a2)) (q (w 0x21fc3f68e7d00ce 0xe3c497804d067a 0x17c18889730e5a 0x135414187c4809b) (w 0x39f4033829509a2 0xe3c1888973067a 0x42c54f428380be 0xdec0c4846a86f7))))))) (q (q (q (q (q (q (w 0xa5425c819f0506 0x6dc73e8af900ce 0x2c19e814110fe 0x17c1888973071e) (w 0x2bf41c78188836f 0x39f404e805f036e 0x1404066428392e6 0x132c4cf890f0416)) (q (w 0x252a14ac9731326 0x169c14482951c5a 0x13415f8e7d0506 0xe44b9825304ea) (w 0x6de02f81b7086a 0x25ec11c865f1755 0x6dc19883391296 0x27ec4c982750bfe))) (q (q (w 0x13402f843d0622 0x1b8c5498762809b 0xa7414b872d063a 0x1343f6825315fa) (w 0x17c4b9872d071e 0x1cb47028668809b 0xcec1368973071e 0x2eac4a541b7809a)) (q (w 0x197c654822f1dd6 0x6cc4bd81b70bfe 0x5419d826d04a6 0x27ec02f843d009a) (w 0x1cb44c9838f0622 0xf0c497404d92e6 0x9b40d9832b12f6 0x25cc4c9838f0676)))) (q (q (q (w 0x3744497405f809a 0xf141e1894b121e 0x2cc455e41b38782 0xefc49788c11df6) (w 0x1340d9897b00be 0x251c4ff41b79326 0x6dc1e783d71296 0x13402f81b312f6)) (q (w 0xe3c4c989730e5a 0x260c20a8a14809b 0xcc435f8b470ee6 0x3b94055405f8292) (w 0x20c7098b2f1c7a 0xf541eb805f1632 0x52457182bf079e 0x17e1df838f0e66))) (q (q (w 0x20e47d8e3d1dc9 0x52457187730709 0x5cc595838f0e66 0x2ac0338b2505da) (w 0x5245d284131c26 0x25520d9c733071e 0x6cc1e881b78ee6 0x6ce1c78149164a)) (q (w 0x2f343038ef912e1 0x2b8c0d9893d1632 0x6ce1c787330292 0x2c940e087fb1305) (w 0x17c0d987730066 0xb42019c149071e 0x3e202fc9371eb6 0x21c202fc05f1a76))))) (q (q (q (q (w 0x3bf458c86071df2 0xf141e383c300be 0x2b8c01983950782 0xefc1c787330292) (w 0x181c77c88748067 0xe541e48c471242 0xe3c399814915c6 0xbb451a405f8066)) (q (w 0x104c4ce80ab00ce 0x25bc5d28b251c26 0x5241c7893f00be 0xcc69780330e66) (w 0x2c940cf4033877e 0x36240f185a50bc2 0x52428c802b01c2 0xae1c78f050b0e))) (q (q (w 0x13c0158e2d10e9 0x3b7c1388f050b12 0xcc44f18cff168e 0xe3c399814915c6) (w 0x2484042846480bf 0x1c6411782390082 0x262c4cb85ff0886 0x1064b783231322)) (q (w 0x106020867512b5 0xbb405d8467164a 0x279c5698275152a 0x5cc0198733172e) (w 0x17c49f80ff0b12 0x18c0bc85831322 0x1d4a042c149071e 0xe3c1bb8c5f14a6)))) (q (q (q (w 0x1041bf40e185da 0x266c05580bb01c2 0x155c3bb81df0a06 0xcc399804f08ce) (w 0x3fc2c4858702e6 0x160c4c8805f127e 0xce438a806302f2 0x52475f8901010a)) (q (w 0x185c4524041871e 0x1060a48041010b 0x29473b841b1db5 0x5e42c38041013e) (w 0x1060a4838f00c6 0x9d42c4804f0055 0x2f142aa8f0504e2 0x2b8c0208875067a))) (q (q (w 0xae1c787330292 0x1e842648059085d 0x1e3c3c18865101a 0x19f411c82350636) (w 0x1914553861f1c4e 0x20ac53887ad14c2 0x110c5dd85ff104a 0x294c4ce404180ca)) (q (w 0x2ce43b88b0d0ea2 0x104070c997071e 0x119c05687771336 0x161c0b881eb0156) (w 0x13c5de85570ab2 0x22ac0a481571316 0x155428c80cf130e 0x9d413882610e66)))))) (q (q (q (q (q (w 0x41c480838f178a 0x24fc015810b1322 0x12aa07cc04d00be 0x5c633b82a1084a) (w 0x8e411e823500f5 0x1f3c51b834d0686 0x191c430885d14fa 0x5c44cb865f0bfe)) (q (w 0x11bc4b785b70ade 0x2c94056820f0192 0x7b45698a950aa6 0x1b451385891406) (w 0x9d4480899101f2 0x1554083810b04c2 0xe3c19e8bc50a32 0x22ac01987330292))) (q (q (w 0x17c49f8065130e 0x1ee026802b01c6 0x3261c78a951001 0x1c542a881df0311) (w 0x1ccc0a480c913ce 0x289c01585890076 0x2ef2064c38f00c6 0x279c4648715009e)) (q (w 0x10207cc149071e 0x266c7f080e10306 0x149c41787770f9e 0x15b42db850512de) (w 0xbb41078bbd164a 0x2ac027865d015a 0x98413882750542 0x3e46688a9503ba)))) (q (q (q (w 0xcc0ab817b03da 0x18c07189871156 0x264408989010076 0x17c49f802b0236) (w 0x1ec43a80c91316 0xe3c399814915c6 0x110c5674033809a 0x119c4c581131202)) (q (w 0x17c49f80650192 0x1ec43a811b1322 0xe3c399814915c6 0xcc2c3802b01c6) (w 0x1ddc4cd80e1009a 0xcc2c3805f00c6 0x2b8c03d88750226 0xac1c787330292))) (q (q (w 0x275c4ce4041809a 0x29c432286c50ee2 0x1945dd85ff104a 0x38468e899681c3) (w 0xdfc4cd871304c2 0x119c020877713ce 0x262c0198587010a 0x46c48089910192)) (q (w 0x1ec43a81130076 0x2b8c02f893f0056 0x1341c787330292 0x83c73b402b8efa) (w 0x3c0c2a88dbd0baa 0x279c38a802b0b0e 0x1343998149071e 0x83c1bb8ad28067))))) (q (q (q (q (w 0x5241c78dbd19a2 0x1342c380330e66 0x17e107817a8083 0x13c626407b80ce) (w 0x2b4c0558a1d03d6 0x2e5c138827500f6 0xe3c2c380411e06 0xcc02687330292)) (q (w 0x1c041d1402b8056 0xfc56e4033873a 0x256c438404194de 0xe3c554804d8736) (w 0x1361c7804c810b 0xcec12380c31cf9 0x1fb44388a21071e 0xe3c4aa872d0c32))) (q (q (w 0x288455485c08187 0x23c06640c98c32 0x14045548b0d0192 0x19c10780830346) (w 0xcf40a08af91cfa 0x2554061826d10e2 0x285a041c77d071e 0x20a047c06d0b22)) (q (w 0x107427140838ee6 0x5cc01e81b70c72 0x1340428145040e 0x18643be838f1442) (w 0x20c12b80630016 0x1c543868a86809b 0x9c414b8a950a66 0x366c0be820f0156)))) (q (q (q (w 0x20e1c7877d0b1a 0x340418afd0a71 0x1df42c681790282 0x384c6cb4083871e) (w 0x1dac4a985330e1a 0xcec17f8e7d12aa 0x83c055808310e2 0x366c0be81410416)) (q (w 0x1df42c6838f02f2 0xfdc26a87548107 0x163429c892b08d2 0x3e9a042c06300da) (w 0xe3c3968df50fda 0x2143f540c384e2 0x30c4aa804d0efa 0x2e72042c08300c6))) (q (q (w 0x11a40de892b0972 0x82c0bb85391e52 0x18c036858d071e 0x8b47d68cee8187) (w 0x9c419d82430556 0x21c2064c0a5150a 0x30c04280c914e6 0x1b43be858d009a)) (q (w 0x5da042c08300c6 0x2140558145040e 0x16341c7808300ce 0x39f40db40838efa) (w 0x21c419d8067010b 0x30e041811b0216 0x1dac1fb875312a5 0x255405582ff1646))))))))) (q (q (q (q (q (q (q (q (w 0x1ec0bd8e7d040e 0x45c3be858d071e 0x46c08588710676 0x21203dc0c30106) (w 0x46c08588710676 0x16342fd40858106 0x1ec0b280850a02 0x2aa03dc77d0106)) (q (w 0x1d8c3b285d70da6 0x2554396877d1526 0x9843f640838ee6 0xd46a78ae310e2) (w 0xac1c780e302d2 0x1a4c3d88880806b 0x4b42a28b03106a 0x11c4469803502e6))) (q (q (w 0x29bc4a1855b0cc2 0x1c8c2ff80cd09ae 0x19a4554850100a2 0x141c4a7853b071e) (w 0x2554396802b1292 0x274026807b0ee6 0x1df4041820f00ce 0x74068875e806b)) (q (w 0x3b14445812d17da 0x29c19d837f12f2 0x27dc3968e7d1526 0xac1c78369134e) (w 0x221c53e887b1062 0xf2a026c0650e72 0x2a4c389837f017a 0xac29d838f1cfa)))) (q (q (q (w 0x13203dc2750c16 0x11c429a887b1aa2 0x59c0b68567115a 0xdfc233805d025a) (w 0x1ec3f68715155e 0x1d643968e7d1526 0x1b4032802b071e 0x17a026c06700c6)) (q (w 0xdf418280ab1cce 0x305c3058d4c80bf 0x245a041c46f00a2 0x173c2fb40859076) (w 0xcc41c68a2a814f 0x184c308852c817b 0x32627f80308187 0x2b32047c679011d))) (q (q (w 0x2aa456e80ab0192 0x7842d440c98cf2 0xd6c1be868a819b 0x1c5c05184c5033e) (w 0x1a4198872d1e4e 0x1a7470040698a2a 0x1a6c01740e18abe 0x19dc150402f8d2a)) (q (w 0x5162898d0081f3 0x2482058c0b10ae9 0xae44d289390ee6 0x35406b8d9704f6) (w 0x39ac4f28837122a 0x182c299853115b6 0x248206ac6c915d6 0x1de449b40d78efa))))) (q (q (q (q (w 0x196a0b6c92102d3 0x26d40b941719572 0xd7478c81410b26 0x20da0bcc38d1ed2) (w 0x5c40bc8f4700fe 0x37d473e8e2d00ce 0xac29d87731272 0xe3428f83311242)) (q (w 0x2b9203fc91b0d0a 0x24843b989390a9e 0x5047b48685071a 0x24e4396838d0706) (w 0x248434283310ee6 0x153c7b48ae482e3 0x1cb4342838d0fda 0x5e649087731272))) (q (q (w 0x5e43be859100bd 0x1dcc49c854f02e2 0x2484342838d00fe 0x163c78e405f9236) (w 0x87c49c407f9236 0x55413681718ee6 0xe2c46c8111024a 0x17e423a41798662)) (q (w 0x1c7c13a8f8482f7 0x9d40b841838e3a 0x10f44ca853482e3 0x1ce443e8ad1154e) (w 0x60c0b882dd0cbe 0x8bc12286051ed2 0xe2c0bc87d315b2 0x13ec2f841718662)))) (q (q (q (w 0x24b403f817082f3 0x1fe490891b00be 0x35606a877d0afd 0x1c7438f892f0a22) (w 0x1df42bf854c82e3 0x35639680d5009e 0x8a4547835912b1 0xcc400a800d0c1e)) (q (w 0x1a1c3148536801b 0x1d4c3a7800d09ce 0x36198872d0e2e 0x1fb206ac0d502ae) (w 0x153c1b18f6900d2 0x23641c6811d017a 0x1a6396833101aa 0xcc44f982750965))) (q (q (w 0x1d3c5688ea0817b 0x2f446c812910fa 0x24cc29b8665087a 0x1a4364827f09ce) (w 0xcc439687170bfa 0x24e2034c92702e2 0x1fc03480bd8ee6 0x248448d805f125a)) (q (w 0x4745ec84e680d3 0xcc41c58abb06c6 0x1fe28885150e1a 0x246c02f892d00d2) (w 0xaba02fc92102d2 0x17da034c7650b9e 0x1d8460586dd0362 0x1cb41fb82af0b9e)))))) (q (q (q (q (q (w 0x1df414687530e9e 0xd14490816d0ee6 0xde42ed40d580be 0x1ec18e8a1a82e3) (w 0x8bc0c441838cbe 0x6ce3bc8920833f 0x2fb47c7810102e1 0x21ec4438a7114fa)) (q (w 0x266423388ad172a 0x248c44e892708f2 0xc8c1a289211632 0x157429d805f123e) (w 0x35449686850056 0x260456441c19266 0x704036848100a2 0x1dcc49c872d1266))) (q (q (w 0x1a14015853b1242 0x133a0e0c0d5125a 0x1d0439f881f0892 0x3e3c2ff878f10e6) (w 0x29f451b8ad11616 0x221c43e822f046a 0x60c39c8b9510f6 0x194491889d00da)) (q (w 0x17c19185071626 0x60e342802b0aba 0x199439c85b50805 0x7040c1892708f2) (w 0x24e4015853b0aba 0x35449687730d0a 0xd1444e891f1632 0x356490805f00ca)))) (q (q (q (w 0x60e15986a30c7d 0xc9419380290999 0xa61a38d8d102e 0x39c49483251ac9) (w 0x191c17982668383 0xabc3a741e18c86 0x1cb420a8068843f 0x1dcc3be828d0e9e)) (q (w 0x6cc49b80d51242 0x15fc69e405f80be 0x984634827480d3 0x8a619d8e8e81ab) (w 0x1bca129c5010bed 0xcb405442678c2e 0x73c17882688153 0xc8409b8bd70ed2))) (q (q (w 0x1da446c427b94da 0x24742bf858d125e 0x2934680428380be 0x24bc28881b3126e) (w 0x6ce23f85590ace 0x35c2c68145043d 0x24cc0b6847f0c32 0xb0a0b6c16d149a)) (q (w 0x126406f8837044e 0x1cac2d487f9009e 0x5b423f85990bb2 0x87e289846300be) (w 0x24745eb83ff0ec9 0x25f444b428980be 0x89c1448a6d10f6 0x1c843078717063e))))) (q (q (q (q (w 0x17c48e816d11b2 0x29b443d897c844f 0x1c5c19482890136 0x20dc0cc80df123e) (w 0x11fc23c8721044e 0x24bc28985cf0b52 0x5b446c8ac70afe 0x25f206fc05f123a)) (q (w 0x66602f891d0e42 0x19440cc828310f5 0x2364563821f01be 0x276206fc46302da) (w 0x57c5a8850f00aa 0x20c43cd87d10a8a 0x21ec44388850266 0x1fc413182650332))) (q (q (w 0x198c497813708e2 0x248c44e86510e56 0x4ce02f891d0e42 0x4dc2388ee712f9) (w 0x2bcc6d6892f0b86 0x26c307804f106e 0x23640d9847f0e42 0x144c02f891d02da)) (q (w 0x24bc3e089208333 0x49c13c8151034e 0x20dc48f83351236 0x66438b80d91342) (w 0x37c071852f0266 0x24740b688d90366 0x144c231843d00be 0x1dac526893681b3)))) (q (q (q (w 0x3c342438f8281bf 0x37c49c4127877e 0x36622e80d901bf 0x1b3c4be876910f5) (w 0x1ddc034892f08f2 0x11fc3908a4d126e 0x17c48e816d11b2 0x340206cc0df01b2)) (q (w 0x248206fc5110afe 0x4ce02f891d0d5a 0x4cc49780d701bd 0x4a443d8a6d08fe) (w 0x236439080d91266 0x35e02f891d02da 0x35c48f81270ea5 0x24cc094888714fa))) (q (q (w 0x5b446c872101b2 0x268206bc05f123a 0x2a9a06ccf250226 0x249a093c65f1ae2) (w 0x157439c85b5011e 0x1a14184892f00a2 0x17c48e8721113a 0x17e00d865f0eb2)) (q (w 0x35c26f858b124d 0x1aa42e7805f125a 0x2934499874f055e 0x2c0d0405f817a) (w 0x17e3be805e817b 0x35e1c8806d01f1 0x3e608e83910ce1 0xdc202fc05f02d1))))))) (q (q (q (q (q (q (w 0x1a0433f4133880e 0x5a62c584b682a3 0x5b6288857f0a65 0x202a02fc05f1241) (w 0x7942ef41998e06 0x3ec1c441a18b4a 0x4a443e8a370afa 0x6ce34988d4834f)) (q (w 0x8a20f2c2390c4d 0x72c4cb421f8e66 0x2ccc4c98561149a 0x29344cb41cb8646) (w 0x72c47082278986 0x24fc1f6896f077e 0x89c4b741cb87e6 0x1d4c1f9893f07da))) (q (q (w 0x32d43a7422780be 0x45c2c68ac70507 0x1d4c0e5822711c2 0xdd20e5c99100be) (w 0x10f424e8559024e 0x8e40328b87158e 0xfcc49f8a4d132e 0x1d3c65a851304f2)) (q (w 0x1b5a113c771133a 0x23842bd8e1d0cbe 0x8e41138117093e 0x29343a789970d26) (w 0x24fc1df8771133a 0x6e440a422787e6 0x2b1c65a4279844e 0x89c3a7858b04f2)))) (q (q (q (w 0x72c4c887531316 0x36c29b41cb80be 0x9e63dd813c844f 0x5aa144c4fb06cd) (w 0x16c4292416b840a 0x3324450428d8a12 0x1a5c51b86650886 0xbd47ab42958d3e)) (q (w 0x15140e989648557 0x1f6c2878099055f 0xbcc02481e11252 0x26638e84710c86) (w 0x204a0f0c66511d1 0x23b215cc6970d3e 0x29ea168c8eb0afe 0x1dcc2da42dd8afe))) (q (q (w 0x17fc43d8a710092 0x2b4434b8b5a85db 0x1ce431f887d0d8e 0x13bc41088050ee6) (w 0x17fc38e86650882 0xbc618685670efa 0xbd62b3871d024d 0xae4635850d0f11)) (q (w 0x110421687a10f46 0x4d44c643118d2e 0x11c43c485470a1a 0xc9c2e282b8864f) (w 0x1b1c082805910d2 0x2d6c24786970622 0x11c4188ad10fa2 0x18fc43d887d110a))))) (q (q (q (q (w 0xbc43b987390566 0xbd42168441088e 0x159c2ff871d0cca 0x1512082c30d08e2) (w 0x1e1402c81310442 0x242202cc0430f46 0x19944e0805918d6 0x10b423885670e3a)) (q (w 0x1e3202cc0430882 0x151c28787850276 0x11c42b3871d12ca 0xdc4203878c8443) (w 0x1c1c287853d0f0a 0x5443ff85448567 0x10c02c82210566 0x11c438e864314da))) (q (q (w 0x29c42168bd50132 0x159c456887b1062 0x208a021c6650bfe 0x13bc0ea81d31f12) (w 0x10c24787990442 0x159c21684410132 0x1f444188a6d08e2 0x29c40248bd5110a)) (q (w 0x199438e88ad10f6 0x21f4568861f0bfe 0x8ec11982c9115a 0x17fc332830d020a) (w 0xabc3cc40438efa 0x12247a1869f1382 0x1f4402486430c3e 0x22144188a7115a2)))) (q (q (q (w 0x1c74332887b10fa 0x1ce423885670bfe 0xbcc11985670efa 0x199438e85ff0c86) (w 0x22b2024cbd508e2 0x1245a887d1110a 0x72423885670cca 0x1262b3871d024e)) (q (w 0x1c74024823b024d 0x2dc0b040498ace 0x221c3cd8057091e 0x334a02cc8850fa2) (w 0x219c42f409997d2 0x2de5658a8b1ed6 0x10ca082ceb700bd 0x17a0a8c0e90b76))) (q (q (w 0x124c2f841c99882 0x34f439585d314f6 0x8864da800083a7 0x9f2157c779127d) (w 0x94402f427d962e 0xace3928d5a84a3 0xae6476801f13d9 0x23c2164c427098d)) (q (w 0x5c21b42f1803e 0x31ca17ac019001e 0x141c09b8bd70abe 0x4dc2af815e861b) (w 0xc9e01a893a8623 0x882184c5d30611 0x1c745e8422189f6 0xcb607687368657)))))) (q (q (q (q (q (w 0xd821a1c76909b9 0xca1a6c35f01b6 0x29b43fb8ad705de 0x1ad402f435b8812) (w 0xd867e1805e86bf 0x6a1b3c77911c1 0x30c402f43758ba6 0xde635b8ec286ef)) (q (w 0xde21bdca3d1d85 0x109c76686af0d52 0xde423c840286f3 0xd9c47a437988fe) (w 0x26dc475437986f2 0x8e402488e511da 0x17a1bec47f009e 0xde41be837f95e2))) (q (q (w 0xd9c47a88e10efa 0x387411c805e86fb 0x1a4c35c89b1077e 0x23ac3a789b70ea6) (w 0x13c331837d0886 0x23843be847f06f2 0x23c21bec36711ea 0xd9c47a837d149a)) (q (w 0x145c5aa85a886fb 0x23b43b28fc71b12 0x3b0c02485cf1932 0x1ae435486b700be) (w 0x11fc1bc804f0e9e 0xdf446d8a4d11e2 0xd9c47a88e10efa 0xb6c00643858e5a)))) (q (q (q (w 0x1d3c4db86a90d6e 0x23c41c2844311d6 0x1df41be88db149a 0x13c1b388f511c2) (w 0x14216dc47f06f2 0x3b0a1b3c4ab0b0a 0x210c26984fb0cde 0x19444f485d30b9e)) (q (w 0x3b2a1bcc01b0c2e 0xde4397437d84aa 0xde6470877311ee 0x2ea42ac817911cd) (w 0x1cfc0c243858e72 0xb04224839f0066 0x2d6c30f82630476 0x200c568836f0856))) (q (q (w 0x221c43e8a6d0fee 0x197c2ff838510f6 0x238c3be83790b9e 0x1dcc47b8721112a) (w 0x23841e183290802 0x1b145aa8766830b 0x18fc1f983e7095e 0x162c16888db11ce)) (q (w 0x137c60585ff0022 0xefc39085cf0036 0x23c435c805f0d26 0x3b0c47585130d62) (w 0x237a160c6a90d6e 0xfcc1f388d7030a 0xb0400d801111b6 0x1dcc47b877d0b9e))))) (q (q (q (q (w 0x3b0c34983bf11c2 0x1ae402f86a90d6e 0x29a0c2c6b111e2 0x239c0c284fb03da) (w 0x28dc56888d711de 0xe1446d887d07e6 0x173c00d865f0022 0x23dc390889511c6)) (q (w 0x3b0c34983bf0ee6 0x1ae402f86a90d6e 0x6163be86b111e2 0x23dc0c2877d0581) (w 0x13d446241858ee6 0xb462e7837a8583 0xb443b086db0e9d 0x23740c288e085a3))) (q (q (w 0x1cb43a7875306f3 0xde2168c84705a2 0x173c36e87610e5a 0xde635b86a91d86) (w 0x12946ee803115c9 0x5ac060805114a6 0x2a4c20e858b0b0a 0x1d843b288e70da6)) (q (w 0x61446e872d05b6 0x6c35c8a4d05a2 0xde447085f1014e 0x1adc3548ec30b9e) (w 0x30f2018c7530e9e 0x23820c2c52b146e 0xb4601888f70ee6 0x392a16dc5cd0be9)))) (q (q (q (w 0x115457b4379866a 0xe16065894886f7 0x178a1cec5cf02f1 0x20542f88ac7040e) (w 0xe8e27d8591023a 0x24041e0c14b1315 0xf16200840c8787 0x243a1e3c11d02d9)) (q (w 0x266a1ebc8d7026e 0xac402f43f78506 0x100e01589568563 0x148a170c2e100bd) (w 0xab402f44098cee 0x9ac15a822c855b 0x16ec40d426b8c2a 0x1d343da89890b5e))) (q (q (w 0xe8415482c501a6 0x8dc1a4873b073e 0x14ca069c3470462 0xad62c6811d15b2) (w 0x25da162c71313e5 0x1945f483a19466 0x21ec31e8738881b 0x1c8418686410fea)) (q (w 0x25d2186c5070aba 0xafc1fc44138e56 0xff615f83fc87f3 0x17a1f7c3ef00bd) (w 0x93402f43e987d2 0xc6618c805e849b 0x17a18bc31700bd 0x90c02f425984b2)))))))) (q (q (q (q (q (q (w 0x93e127805e8487 0x17a1f1c3e300bd 0x1aec02f44258d72 0x10be355805e885b) (w 0x17a1fdc2bf07f5 0xb8c02f42e985d2 0x97e15f825e85c7 0xaea172c2e500bd)) (q (w 0xafc04642bb857e 0xfd61fa805e811b 0x1b0a043c08700bd 0xc4c02f4441857e) (w 0x206040805e8627 0x17a223cc0300bd 0x315402f4455950a 0x11ae71a805e88cb))) (q (q (w 0x17a236c69100bd 0xafc7384475905a 0x121e15f8b0e8903 0x17a247c2bf1631) (w 0x2bec02f44998cd6 0x89615f8224893b 0x17a24fcf3100bd 0x13dc02f44a795ea)) (q (w 0x12ce2f9805e8963 0x17a25bc59f00bd 0x31dc02f44bb8c12 0x132e27c805e8993) (w 0x17a266c9ab00bd 0x121402f42498492 0x1c615f8070890b 0x17a140c28100bd)))) (q (q (q (w 0x2402f42ff85fe 0x133e15f862a8013 0x17a0cec2bf0339 0x234402f44d192ba) (w 0x137644f805e89a7 0x17a271cc4500bd 0x230c02f425b84b6 0x13de520805e89df)) (q (w 0x17a27cca4500bd 0x28bc02f408b8116 0x140e4ef805e89ff 0x72a061c2bf0185) (w 0xafc06441cb857e 0x17e507805e8193 0x265a0d7c1af0115 0xbec17042bf85e2))) (q (q (w 0x9644c242f18602 0xc060aa887884b3 0xd92284c017001e 0x14dc124c24904b2) (w 0xafc4f84259917a 0x258400f88dc857f 0xf8c4b7450d92ae 0x142c07685268a1f)) (q (w 0x19409488e08a33 0x2be39080ae8a47 0x1422296c6750c19 0x1046ee45098032) (w 0x10604e818d14de 0x2c2297c0f313b9 0xa7a058c5690a0e 0x5ac129427d84fa))))) (q (q (q (q (w 0x1d843b286d31512 0x239c00f89c684a7 0x128c0308ddc8a6b 0x7c4fa40618952) (w 0x1a743ca453d91ea 0x4ce09d81328a9b 0x17ea070c3e101c1 0x12e427a80951a56)) (q (w 0x4ee2988e6b08d2 0x1502298c60b0e69 0x2b44014454f8632 0x25f423a455594fa) (w 0x156e27a85c088eb 0x39609880e502b9 0x17ec2fb85cd0b2d 0x15861c689c48263))) (q (q (w 0x15b65b4874f122d 0x2efc2e784e1120d 0x1aa435b8cab070e 0x2da448b801f11ae) (w 0x21f456887731232 0x15b434989011472 0xe441f3868889c3 0x24043be84e08adb)) (q (w 0x13418b829689c3 0x61c3a0839e809b 0x9a4049835b05de 0xc8c032840106de) (w 0x1ea049c7f714da 0x23f413a838f009a 0x1c3e487db0126 0x3e3c11782350636)))) (q (q (q (w 0x221c53e8d1516ba 0x235c48c8a3910f6 0x24044b6801f0ee6 0xefc27089031132) (w 0x1d4c47f8323068a 0x244c4b68498800f 0x1d4c2708345000e 0x20c12280c2800f)) (q (w 0x5042ae871f10be 0x9d40158e2d0292 0xe34485809f13c6 0x1d0c04284e10662) (w 0x1dcc48c801f11ae 0x1d4c00388fb107a 0x13651c887b1062 0x1b411784bf120d))) (q (q (w 0x1abc13982990d26 0xb0c48983910c2e 0x107c270872f05f6 0xdbc130872f0da2) (w 0x23f439084010652 0x28e443d8a6d009a 0x7c46b88ff09c2 0x23ec41e87731232)) (q (w 0x1aba003c753000e 0x1363b98919084a 0x221c53e84e1072e 0x235c2b688fb1472) (w 0x240400f8007072a 0x8bc655873080f7 0x244c24c83cf068e 0x15b447d832100f6)))))) (q (q (q (w 0x1384480801f11ae 0x221c53e8007072a 0x19445b7407b9472 0x246420a872e8107) (w 0x1ec47e84e10ee6 0x5f2003c901000e 0x2daa03dc11900c6 0x75c5514007800e)) (q (w 0x24e2fc806d02f6 0x37a042c7790109 0xf5c28886570efa 0xdc40968007121a) (w 0xca451c887b14da 0x2462061c7210802 0x163c53184790592 0x47456c89410a66))) (w 0xdbc13089630186 0x1c8451c887b14da 0x243430b84010652 0xc3800e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,999917878492004448),(2,318055458698229378802318810305425890917779585531691012),(3,10469679132),(4,8080520683829603762220),(6,42374274345176637183996676862337286247),(7,128657491853445),(8,32644797613770723289374765),(9,302086991478316143573893308441),(11,128657491853459),(12,128657491853475),(13,17114579046),(15,5704785945),(18,810733699196231725),(20,59156893052108737706391653046831841286),(21,12282175574),(22,257522057164194992526507319301),(23,20771398466877199747995272954974978054),(24,1148557003401723928),(25,11584834534455803985946),(26,824257698123489332),(32,564564738399055912224601522321),(33,255046176679795873351557554192),(36,31133566489232894897692717),(37,15638241382),(38,9334755118918358368284),(39,13423403111),(40,14362927207),(44,933438224939442465862746030097),(45,1188989885118226436),(46,900820541056540744),(47,8560118009299960111148),(48,4807505549160415973274240935313553),(50,974901),(52,118211795779680),(55,4612154439521435623449),(56,9408974484757889261593),(58,76776124642979724198789223),(59,3726625148993857298457),(60,2080894),(61,7969822201690503454853),(62,56825417187140972093513861),(63,117112149827765),(64,86321394720812),(65,135800155848732),(66,6973684497161033973788),(67,86321126219820),(69,8043622675589278883884),(70,918813498284212269),(71,110514207400032),(72,122060287385696),(73,74356907868123967842713702),(74,122060287877216),(75,8412688193342863409352),(76,1387210943368503321),(77,15369789542),(80,1053967672365301863),(81,1053967672365326439),(83,1148538315462672480),(84,11437512780695071793171),(85,11678236816),(87,31435318328784587556536345),(88,250090185208498719257721511942),(91,7859159753297432379420),(92,8560194582591139094669),(94,981886983952621701),(97,5131905246367978818315685068202012),(100,4624887101376990863017353046720557),(101,14228562004),(102,999919527893655703),(104,103367511405016790553763859),(105,284378443963218003460043724587975063337800819850543110),(106,108205613116006305171832933),(107,8449514108801690927257),(108,76472638606801127431446681),(109,117109062541376),(112,309521885785477477703784570905),(114,84628054391811776824156179),(115,1387141674135920659),(119,30528955996465790372315142),(124,959377233696522393),(130,139104060137516),(147,4353895527688316682276),(148,1693418337855938585),(151,130855172620390),(152,66196510980246884559552608),(153,93696104843584061894443039),(157,628942456698648540786579800160),(158,6288235307460345269194200354848786),(159,66195256380948201331654803),(162,9335079442423094091976),(163,8191327264457341788313),(165,110511455936608),(166,65289853400927772966289544),(168,20771236202649517957442891528949252100),(169,35667148997762394196836372),(170,729663412841750553),(180,1031444725486919776),(181,95668317429856),(182,118211795386464),(184,487301465269685994468750149284188641083396),(188,122060287844448),(192,8560320674031970852967),(193,160630393045894718059925197096458960125956),(194,31133234452349765158469652),(196,905324692453490846),(198,129755862401169),(204,484582861833043451326195039580858118881284),(206,77078097654304170830954541),(207,905324692453441573),(208,122609909063777),(211,35667296630261778424963097),(212,138548934615068),(215,56826413405898193851539500),(217,7221124666861663936595375818186788),(219,139650056855604),(224,6247145584145779942067509968183300),(227,138550545227828),(228,1044961020786016300),(229,1139497023025184813),(230,129208187396277),(231,1396146124611698710),(232,8376927351593282970459234346778646),(233,9408812373323179171936),(240,13134536697924534247429),(242,107598382910851808959569965),(248,20771662145633012813227876524625338397),(249,130857253314761),(253,116560715481153),(255,28412966877252668214403097),(256,55617339931267281554931848),(258,88521357631584),(259,88521357598816),(261,88521223381088),(262,88521223315552),(263,88520954880096),(265,725166411895406689),(266,963858841145106578),(269,881484945238682047069211500617),(270,1044949474571837542),(271,1031442526262190243),(272,8191327256759149731936),(273,125906363785364),(274,131403116503085),(275,959382182505521216),(276,1108011416508883107),(277,254427431736997729691716607450118816051065502713298948),(288,170159296342070068353503555246717845684228),(289,11074297900),(292,64383085267254356678443052),(294,12148056108),(295,11074052140),(296,15369281580),(297,9408947485158545793120),(300,7859195784293474533420),(301,125906229420076),(303,8412526036265064235053),(307,130855843790950),(309,1058443780712333475),(311,986380137414033510),(313,1044936280364875878),(314,12282290278),(315,7010591510958125113494),(316,7951472123122296508295468504252434),(317,8377363152123470751386303740526617),(318,70124486759219518130684007),(319,1108011416508842086),(320,125908041465900),(321,16980328512),(322,125909249630341),(323,8781695128561794490470),(324,954878033189175392),(325,9335119983066211385372),(326,12544195846072802246685),(328,860289795624386721),(330,69288220313027234383694908344546598918),(338,1058473471150522470),(341,108203214755541699262930991),(342,102816082649132),(343,12080619572),(344,7969952811029311496236),(345,562187348295793579882683085095202246246438),(346,959367887847628896),(347,1108009767576969363),(348,963886878691082305),(349,1053944579064422445),(351,125358553890916),(352,1071986467444867168),(354,1022416631484268646),(355,1148553157460344976),(359,12913288357932669026327),(360,139098422247448),(363,217903743264660562530653118484),(364,1387164214527172653),(365,986407080079655008),(366,9076798001594171441248),(367,846786653429897556466059370521),(368,6936768498718703976492),(369,8707709976289287110700),(370,8707655929794820931628),(371,13208332681419566948390),(372,8707709976288884260908),(374,62642262883220053145554774862628200513),(376,7047503009105268801580),(378,128657491853511),(383,6789226067477725773868),(384,729666712316706881),(385,128657491853439),(387,76468911977138637335240724),(388,140202162200672),(390,302088502635604172658975326233),(392,84628017489329074265554952),(393,11879702572),(396,1450028),(403,810732049928732724),(405,1612349146651205702),(406,148379895306603288717191989463518229348356),(407,1108014165824995506),(417,9408303396187145691161),(422,7859159753297432559680),(424,564566249999106342468864475232),(426,959355790870741057),(427,30528070440149266311970841),(431,15906676780),(432,16980025388),(435,574467049787523849988632010848),(438,1396149973036613654),(442,140202161782880),(443,130855642210348),(444,1031427680908894356),(445,9335079438574065098949),(446,8560320698774472695989),(447,2072620),(450,14227767348),(451,1053962173263609884),(452,841834894010688850359902347284),(459,11363649248705267540013),(461,1044961019913592985),(462,1148538315999879264),(464,1391677163023540249),(465,76774685711369733978398816),(468,549710364511261551708943384731),(476,9408825884121054494872),(477,17047715904),(480,707149260579733568),(481,689103524378181660),(482,139642205069367),(483,968391030020972640),(485,824254399589310608),(486,138550947848245),(492,4612149944718035689517),(497,103916399665196),(500,103916399468588),(501,125906229338259),(503,103915996815404),(504,959382179619700832),(506,139100905775148),(507,14630748224),(508,1135011022429913133),(509,1135011022429716525),(510,1135011022027063341),(513,84118411411510),(514,1031425481885745288),(516,1031441426146336871),(517,14610105065593773359110),(518,3837305605739063255065),(519,311980235037580650697946431494),(521,140203706212448),(528,1076465326785544294),(529,11437373172956055117849),(530,16980484140),(531,17114718310),(532,100617461858437),(534,15906480172),(535,15906725932),(536,9076870068534930620518),(537,30529029805961730265759748),(538,108312768168068),(539,109412279795844),(540,116009349562500),(541,124805442584708),(544,9298226494919463764013),(547,6936682920978861400108),(550,11953868503918762827780),(551,8634121187518869840077),(553,1044961021390299300),(554,11879563308),(558,1053968221517553861),(559,959355791340642368),(562,855787295844098092),(563,900820541056557159),(564,1026932878649892996),(565,130306758639660),(566,102815277228076),(569,125909316288644),(570,13872982932620336005145),(571,118210990497894),(572,14362935495),(573,9076870068534930358374),(574,100067035111527),(576,138542559174701),(578,7859155248047396642860),(579,1135006066506440749),(581,103366375415956),(583,837768491099988013),(584,9297978736455878959163),(586,140203705983159),(589,119311374540937),(590,110513066549292),(591,16979828780),(592,1693418338057379913),(595,56826413405898194254200876),(598,968391031362732128),(599,68916630976877347308986464),(600,125908377215020),(601,15369535532),(602,124824837894019089818902553),(603,1058473471150161964),(605,103366375415852),(606,9076798001593970114583),(607,4353918045686252249124),(608,120407396073604),(609,3726571098101277630489),(611,1071984267951915110),(612,6936818041063384121388),(613,4158364442789934287311841025556524),(614,846776247694557228),(615,1135037413527871533),(616,7859159740101682044972),(617,130857722232876),(619,125358554259597),(620,309515538445246090846027489305),(622,102815276777516),(623,77078356120409078895386720),(625,8670825501388973514796),(626,941364485729419361),(627,9076757450503478329493),(628,16980475965),(629,13909984572028655796244),(631,959369537114906668),(632,12544348970109601751060),(633,936859234150260876),(634,14027432032),(635,140203571068972),(636,100617461481516),(637,14027399264),(638,7969930285883476680800),(639,1071986467646193708),(640,14026940512),(641,102816485113900),(644,1053962173263577153),(646,116560447602742),(647,851279839670779948),(652,12544200349672429297683),(654,1855547924642701337),(656,107598235323379625314517013),(657,13872636146103179804725),(662,15772459172),(663,309511609399357786510797807641),(664,15772082278),(666,954873082366459969),(670,1135023664531472449),(672,129755862401120),(673,2028404384470501588559092529545220),(676,8080651303615517114519),(678,309515538445300130192728293405),(679,129755861745708),(681,9076770979995400216723),(682,71952923294185351015167006252420333574),(685,1044961021390094432),(688,6752323570481449033864),(690,84628386433217747979804692),(696,93393098625440303915671572),(703,119311441764448),(706,119311441666144),(707,119311441272928),(709,119311307448416),(710,119311307055200),(712,119310501748832),(713,977398781112287329),(714,977398781111894113),(716,977398780306587745),(718,1071984268153323665),(729,70126147132839679772483746),(730,513166747051290671220402105835452795265030),(734,9076626847213997326438),(739,1107983375740846212),(740,12913288357932669026334),(741,12913288357382577635358),(742,122610245099616),(743,140202699612256),(744,122610244640864),(745,140202699579488),(746,122609976205408),(747,140202699120736),(754,117111478493317),(755,13909259411126936436756),(757,122610110832736),(758,122610110439520),(759,119311038685280),(760,122060287901792),(762,122060287508576),(763,122059750637664),(764,15638012006),(765,118761215754336),(768,139651466797159),(773,16577388646),(774,129208187396260),(779,1908838),(784,881476783329044065650706522148),(790,118761551470745),(797,1144045712696664167),(799,4353927053985891147849),(804,131406874861670),(805,16577650790),(806,131404995551334),(807,60755311576133101323255960),(808,17114783846),(809,31435797948633004120645677),(810,16040452198),(812,1071974922304405606),(819,1148532267679088742),(822,100617461874790),(829,35667038317299051652522004),(835,1067478471247413351),(838,14757962765303624187934),(839,125359560679527),(849,33550126707739511895506948),(850,8560320698775345209508),(854,11437373174605591011353),(862,93091014735465544235196441),(864,968391030155190375),(867,1648386740300103726),(870,1032474637598514425730978979908),(871,140203102093414),(874,851279839670779932),(875,17114095718),(876,309517654213071936775535353876),(880,16912474176),(882,8449626715836416032900),(893,1108009768114151602),(900,15938536383717355175986),(908,2109620692288900978903601092263956),(916,139103590449254),(919,17114316902),(920,129757741351014),(923,2211032737889233837254991509766148),(933,4612140928723895885849),(957,1032479775680763189848315240468),(959,93393873420218248523849798),(960,1751958535203815490),(961,14499438098204019703812),(962,14647012050793696116740),(964,103366958029716727928602697),(965,1806001730732261442),(967,15089733908562725355524),(968,139100704637084),(969,31435797948646748888268820),(971,3514709),(973,3547417),(974,846818388839539144148914872342),(978,71335183677961896250147016),(979,140202632347720),(980,15385134061506068627506),(981,1765436344710070278),(983,1805968741356404742),(987,3219733),(988,129207046316134),(990,1139514621720789050),(993,3514649),(995,7785372775353125339282),(998,11363649248705133256724),(999,3547421),(1000,3514697),(1001,100617461989524),(1003,14362771575),(1006,1148557008972677321),(1007,3547437),(1009,2531609),(1010,228706338275416),(1014,9076626847212990832787),(1015,1053962173867958469),(1016,31435871731112846156939289),(1017,1071986469257158752),(1019,3383611),(1024,905324691983728793),(1025,3547457),(1028,7416419867933875011680),(1031,118761014427744),(1032,2190757759251544668352068463411268),(1033,1769972933713297474),(1034,117111478550624),(1036,135804183290004),(1038,1107989974287311011),(1043,292185284737256998297772924948),(1044,3449173),(1048,3383639),(1052,855785096552513638),(1058,8191318255606269411424),(1059,2072811),(1061,3514721),(1062,15237582615918338859061),(1064,468424944620576788),(1065,20771662145633012960815346511126167597),(1066,11363487113620989648921),(1069,3088695),(1073,13422813256),(1078,1108005919353659590),(1082,89070240825408),(1092,1134996176338190460),(1093,954852191243370580),(1094,3416445),(1095,12617996332616766644249),(1096,14610114067294798987270),(1097,93394020850040255082283034),(1101,140202430218336),(1107,76168230300974483495166005),(1108,100063544926272),(1110,206715098947657),(1111,959355791005073540),(1113,35667148984234000980934681),(1114,8634058128326919790688),(1115,1053962173800874068),(1116,1396149973036736534),(1117,13135221299495800971300),(1118,117111143162004),(1119,2656538328690782707716),(1125,11363464594522804264965),(1126,828762947354427494),(1138,463926292661215268),(1143,7221379650771432484256134839115782),(1145,4612077878327770497053),(1148,130307497607301),(1154,14362271847),(1156,463922444504809545),(1160,810737553594581141),(1176,3837319117088104030244),(1178,1148553159809179792),(1184,118211795427476),(1186,163424709612943488351884935172),(1187,76473634730983857935630489),(1190,6287802012729674287392267459231748),(1192,977389983072723046),(1197,8560320675682781962373),(1199,95668116070537),(1202,103367511472574634396368969),(1204,3657657088960268556605002278588695866428170308),(1206,851282596235280429),(1211,1693418338057363481),(1214,1693418337990156313),(1218,117112149655684),(1233,579426064126848921316006887557),(1236,1108014716319056050),(1238,8191327264458147430550),(1240,117661167190105),(1242,95668317397088),(1243,1148536116775272544),(1244,25691703047370651400871958),(1249,419238843394637224309994887797141682569220),(1253,262470491963644302907209203716),(1255,855785096552530022),(1258,462800802524104501441175937416931626360838),(1260,163421989087109479419942584324),(1264,855784546662498406),(1265,824258249557721190),(1268,9408884435314927984736),(1269,76168304069934186304077908),(1271,8560194570494498078865),(1276,140202162503776),(1278,1108016365787439206),(1282,855784546460942438),(1283,11363649242107862163485),(1284,972888033585070176),(1285,1108014716520284262),(1288,999917875270656096),(1289,1022435876964573286),(1292,1139541012484096084),(1293,824255499100815462),(1295,267425577109543161499457191961),(1298,84628054247696038992486420),(1300,140202900766822),(1301,1031425481885761684),(1304,3416373),(1305,3088693),(1307,3416405),(1308,25234210844),(1309,16913072200),(1310,2072781),(1311,999917328736526432),(1313,815249400096039060),(1315,105015844192401),(1316,11363649245956354228269),(1317,14228119636),(1318,2072805),(1322,11437841596249796960306),(1323,1387141674270367764),(1324,11363757329598631878676),(1327,11363757329598631878681),(1328,3481957),(1332,124258102992998),(1334,3383607),(1335,110514207752337),(1336,3383655),(1338,118761551241363),(1339,1134996176338190401),(1340,1148553159809360016),(1342,3547445),(1343,6936818042712450351248),(1344,1108009767845666994),(1345,9076798002144061595798),(1347,9076653868811560362128),(1348,140200551866512),(1353,140200551833744),(1354,12819243169),(1355,2393542229418190908026593388707860),(1356,64382716314358482300223624),(1358,12544222866020157857812),(1361,70125667436400930001584260),(1362,69218973125745250625945748),(1364,1450142),(1365,101715093749812),(1369,7969952822024025161860),(1370,11878793260),(1371,187474652233816),(1373,116010624786578),(1375,65289927187899670227787924),(1376,12544177830023884120084),(1377,1531271707766587412),(1379,120411020501140),(1381,103366442524835),(1383,35667149038294789903327252),(1384,3416421),(1385,74355727132375418508853392),(1388,959382731456159892),(1390,905324691849511070),(1391,905324691111264392),(1393,1107986675685154966),(1394,905324142563459230),(1395,13135108657825653981220),(1397,972894631594573981),(1399,8449581680389965390002),(1406,108312969625746),(1408,2072685),(1410,118211795656857),(1418,855784546460967014),(1421,11363649242107526488084),(1424,124809067012244),(1427,16980074653),(1429,139648446242844),(1441,1062977070777671843),(1445,140203303501999),(1449,103367511432038939215175702),(1453,1603340847884836900),(1454,1387144423317872676),(1455,6653284013773808845578436851466244),(1459,1531332181040472084),(1460,10470006812),(1461,16912711708),(1467,959382182840967301),(1468,129208187396292),(1470,120411020501188),(1475,120410819035284),(1477,1031443076219551949),(1481,11363577188362316185625),(1482,3837319117087701352484),(1486,119859250946199),(1492,206715098931273),(1497,139103590695093),(1499,7221379649562506678158901750562836),(1500,102762421346442267177754649),(1503,13134568225872584286281),(1511,31435797948630255207292957),(1513,217895582757038166813528195080),(1515,11437373172956055093273),(1516,9076761955752708694168),(1517,7932955736791659724959),(1520,267426484283635823224025587732),(1523,118211795820692),(1524,1387141124380139545),(1526,1387144423317872660),(1529,1067482319874031792),(1530,972895731307806868),(1533,227807566732857313112256561172),(1536,14351864145614343290884),(1541,122060489269402),(1542,999868390804242486),(1544,9297888682611179692156),(1547,103367511405016791560798230),(1561,14362787959),(1564,7564011834922329342085),(1565,1112493574183149738),(1569,140204243247294),(1575,1148547661311639727),(1581,74355948502314252198355094),(1585,117659959255191),(1591,70126147164364328548991108),(1602,94904624722236330264117290),(1603,128657491853376),(1606,120410617667743),(1610,1053962173263970376),(1612,16980025501),(1613,12544222869320035377172),(1618,100067638698036),(1619,11363577188362718978073),(1620,74355727132375418844512392),(1621,1139541008322428956),(1626,139104127500352),(1627,11437512782895235981337),(1631,84628054328761381772492817),(1638,116561655046169),(1639,12544348970109601751108),(1641,102258474131485),(1644,13134568228071808999492),(1647,12544182333623511719955),(1653,28412966877252667945926681),(1655,1022435876964696212),(1666,8412688192243150454984),(1667,972894631594533017),(1668,1531274456680013844),(1672,855787295844049043),(1673,9076761955202818662552),(1675,3247009800328629886995),(1679,118761551454356),(1684,2393557092557860895820887300947988),(1686,2190757759251544686370865824809028),(1687,103366240968768),(1692,1022571721747150195846537592854),(1694,118761685950660),(1695,103367511432038939215175750),(1697,207996898847158477818741964804),(1698,1044936280431190025),(1700,1044936279761002629),(1706,103366957998189880329822233),(1712,15975276702193544249352),(1713,900816142943199364),(1717,1032479775680781205898776838204),(1718,226506308231241),(1720,196270745256024),(1721,35667296643782474791059492),(1722,130855843995824),(1727,846776246755074196),(1729,103370499912668569821438037),(1731,12544240881519320178708),(1734,881506399096678750456002289700),(1738,3984965149813752881188),(1741,7969822189595405746312),(1743,7969817686545936883848),(1746,3837377677628094578708),(1748,3837337146331765317661),(1749,3837319117087835594788),(1754,138542559174685),(1755,954846687443263509),(1756,109413689352324),(1757,1026937276964839561),(1761,117658147291287),(1762,7563885732483294240901),(1765,963819254229499929),(1773,100617327509568),(1775,3837359664329901973529),(1778,1044949476518174896),(1781,982944340424173133789904551940),(1785,1044936280432230533),(1793,1148553160883134647),(1794,9076626847213796245663),(1795,4381456082568430915963916080717860),(1805,1112518865903722660),(1806,32644834507274264206811172),(1809,1062977070777917636),(1814,99517748945029),(1816,74659729681894429093560452),(1817,999919528229429405),(1819,130307497607292),(1821,16980467900),(1824,8191327264456200888467),(1831,107606942218116409842016276),(1834,130857454641328),(1835,1031441424669900933),(1836,846779546632364180),(1838,1031443076219478164),(1845,118761551708293),(1847,138548934582325),(1851,7010591510956984156304),(1855,1139541563179376841),(1868,1053962173935091798),(1876,1148520721598955670),(1885,1053967671761666148),(1891,16912228416),(1892,2064481),(1903,815240603264786496),(1905,56826413320329801267052684),(1911,99516876472384),(1924,8449581680390435315910),(1925,118760746303633),(1929,972894629648547993),(1932,7969817698090406273160),(1936,13134545706773861965860),(1937,7220993435544912735908521325641796),(1940,125357748953229),(1945,1135006066506440733),(1955,828761848245592211),(1962,10404346509172259651611),(1966,999917878961954963),(1968,116561655931021),(1969,1135008823070654518),(1974,59155351846500615702434801537751228514),(1975,12618036868861838139465),(1977,102762421305909871135793181),(1978,1135006622973837436),(1980,8560118013149794566307),(1989,968374536876777616),(1991,1387155418501259283),(2001,7859128216003466666008),(2011,15200513451097743081492),(2015,11363577188362316259333),(2018,11437373172956323569689),(2019,16980074677),(2033,9076653868811761893526),(2043,579417600612967842296559280261),(2048,1139539363216670806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480438 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c509854b0935 0x16f40f3842108f6 0xcc44e7827513c6 0xfec06188fd0c16) (w 0x2dc042861711fe 0x2164808007121a 0x2dc04283e70351 0x216003890d1202)) (q (w 0x44409281551f45 0x140c26e80b7823a 0x1c43b789188187 0x235c3a98071922e) (w 0x5b206fc38b0722 0x23fc356890f0efa 0x29b4003890d07ce 0x37c0388a3910f6))) (q (q (w 0xe441c588d711fa 0x214003890d016e 0xd845b540719202 0x1b5c595407180e2) (w 0x1c64808071010b 0x1cc2042c0851201 0x13448b40df86be 0x1ca2026c90116d2)) (q (w 0x243413f898508c6 0xd1c18f8083000e 0x29f40128779122e 0x20e47d8a39110e) (w 0x18941c3843d170d 0x243434986b70d52 0x20c3a78913000e 0x1c140718779122e)))) (q (q (q (w 0x221c53e8347069e 0x9451c887d15a2 0x32ac0d4402591f6 0x8e4489822f0e62) (w 0x1344808085004a 0x245a012c07111f6 0x1364808779149a 0x1c63a786a90515)) (q (w 0x26dc2bf81d3009d 0x21668980b68107 0x23f4362872d0ec1 0x235c48383430c7e) (w 0x173c26f858d0b16 0x1d3c0418071121e 0x1c4868779122e 0x942ff871d1202))) (q (q (w 0x24043be804d1226 0x1672003c9011656 0x197c21340258cf2 0x27fc7e28982809b) (w 0x19c1e5407191ea 0x5de4da817d02ee 0x5ee1ed81cb000d 0x194a049c64b0125)) (q (w 0xf3c0bd417d8cca 0x6a60d9874e82f7 0x14e40b5803f05e1 0x2614090808709a2) (w 0x11b41f482b115d6 0x6ce13189c2807f 0x39ba08bc117000d 0x1a0e9c3cd007e))))) (q (q (q (q (w 0x3fc58d41d78416 0x9fe3b986e084d3 0x2d7c4ab846f14d1 0x1e0c1df87a102fa) (w 0x4042fe86030eae 0x7945db86230d26 0x2b443e88cdf1e42 0x8e443e8885146e)) (q (w 0x110c33288ab130e 0x17f42ff8a688203 0x199408087388517 0x1940ab814b1316) (w 0x406003877304fe 0x11dc049886d1345 0x1b433c87b90c96 0x1dc408040938b12))) (q (q (w 0x15cc1e0410180f2 0x1dcc00381010ade 0x19946d2410180f2 0x264a0a5c2391316) (w 0x24c2c88a0916ce 0x21f439c865f0ee2 0x2c6c3f48a310f2e 0x3fc0a5806500da)) (q (w 0x28cc58d42b18ee6 0x17fc21e87188587 0x24c19084ab0cbe 0x264c201867900da) (w 0x15642b7855d09f6 0x3fc1ed814b0562 0x8e403c87730202 0x52e11c854c8203)))) (q (q (q (w 0xac6381861b0a51 0x199a164c89b00f1 0xa5447742ef89f6 0x12a41bd8dba852b) (w 0xcb431142f18946 0x110c477830703c2 0x1ce443e8ad1146e 0x7420f0c55d0e3e)) (q (w 0x48c00341d188e2 0xc5e12784c88247 0x1e218dc0651949 0x1c3c3ba82c7858e) (w 0xabe1578952865b 0x824593832d1d8d 0x2832196c2030416 0x93c170435b8ef2))) (q (q (w 0xecc771824f88aa 0x21c089832d0376 0xebc03e41bb87d2 0x1e9203eca89074e) (w 0xb86389863108c2 0xb821bdc47f0785 0x5f44cb88f90cea 0xb864c5851f0ae6)) (q (w 0x1e21c3c58d15d5 0x264417085cf0ed6 0x1c540d1837b070e 0x1ddc4cd848112ae) (w 0xce449f8b271336 0x6ee0dd833f0666 0x36461c8e3b001d 0x366196811307da)))))) (q (q (q (q (q (w 0x6ec170c77300f1 0xe3633a8634870f 0x2246e283ad0389 0x1df462185cf001e) (w 0xe1c03e81bb0e1e 0x1d92044c113065a 0x6ee387807d80fa 0x1c3c3b9807d00f1)) (q (w 0x1f6044832d0226 0x22403e81bb0775 0x1f606c8113065a 0xd0403e877910e9) (w 0x2c9c4444089867e 0x1f41a0833f0112 0x141c36c8bfa80fb 0x23d2044c0fb0abe))) (q (q (w 0x86c3a740d98ef2 0x2ea443e8ad1149a 0xb020ddc4130036 0x104c4238e990d6e) (w 0x264a10dc5cf0bae 0xb062c882b98572 0xcb620985cf2001 0x104c19682c102f1)) (q (w 0xb0628f84fb0fba 0xb044e4821b0375 0x7ec4c841bb8826 0x86e221804883f7) (w 0x262a160c5351315 0x6c42c8800703c2 0x2bc2cd85a905a2 0x1d4c4c98c87084a)))) (q (q (q (w 0x1cac3ae8a3d0de2 0x17dc49a8a950e1a 0x29344cb85ff0cbe 0x22ac4b789570652) (w 0x6c2ac8847130e 0xcb65498a8907fe 0x3aec3d7859b0d19 0x200c099842b061e)) (q (w 0x242443d888714da 0x231c4bf83290e72 0x141c32e821b12ce 0x6ec379842507aa) (w 0x28f437882eb000e 0x2a54148820b0eba 0x29342fb81ed126a 0xffc2ac88470eb2))) (q (q (w 0x16443d38a931512 0x7c1688587120a 0x1422148c01b065a 0x8440d881cb1816) (w 0xdfc2fb86b703ba 0x7ec3a9874f0b1a 0x72e4238a890522 0x162c289800d12d9)) (q (w 0x291c0fd87530106 0x1d4c1d58c0a801b 0x258400882be8107 0x105404180cb1292) (w 0x5ac00383d5001a 0x1adc2128509014e 0x6c42386930d62 0x29e3a781cb013e))))) (q (q (q (q (w 0x29c148c20f0bed 0xa4416840a78396 0x29e0e580a7003e 0x1442cb838b0081) (w 0xea42d44291813e 0xa442c28517009e 0x103449f874f196a 0x197c04e8a4712de)) (q (w 0xc400d8a4d132e 0x2532148c51f000e 0x19144c5836b00aa 0x6ec4c986c50b0a) (w 0x1e6c0ae8163026e 0x21ec4438a6d14e2 0xa4420a850d0e72 0xffc2ac851f01ea))) (q (q (w 0x17fc38e8987015a 0x6c52689970cbe 0x3202ac0070062 0x26441bf83f70106) (w 0x83c54a816b00aa 0x27c05385f703da 0x3600d87430396 0x262c0608ad11ed9)) (q (w 0x1ce431f80ab10fa 0x1a4c36d85a903b2 0x1d3c2ff865f190e 0x265c4c985f7147a) (w 0x1444828847149a 0x1b4c362870d0036 0x14346db82d680ab 0x20e065894913da)))) (q (q (q (w 0x29e1f384af0335 0x20c053839304f9 0x1b6c1df801f0b52 0x1d4c00380310a12) (w 0x3045268a3d0e9e 0x7b40b589b5018e 0x1cb4386801b108e 0x1d943b380550da6)) (q (w 0x2742ac800d13f2 0x16a428440318bee 0x17dc4da81d9147a 0x1b4c02a80310156) (w 0x27e43b287670e1a 0x362ac8847001a 0xc63a98c99014d 0xe4c0da8df306a1))) (q (q (w 0x2ac182803112da 0x1d9c544803183c6 0x144c36e86eb0dce 0x1d4c3a7837f1816) (w 0x293428085ef108a 0x3427a88470a12 0x13d442385090772 0x6c00684fb009e)) (q (w 0x18fc1dc899280ab 0x321c4c588a90bfe 0x13d44238055132e 0x293400d84fb009e) (w 0xc43a94055801a 0x16a428483f68063 0xdfc37586e70062 0x21143868a890e9e))))))) (q (q (q (q (q (q (w 0x1b1420987610ece 0x17bc423874300aa 0x34526850109ea 0x1563968a788063) (w 0x1d9c041c6dd0e9d 0x6d610d8eba813b 0x17fc33084431021 0x111421f89ca8397)) (q (w 0x122409c82630552 0x1f441b8836f0066 0x21ec4428a6d0fee 0x166c2d4817f115a) (w 0xca43318471036a 0x231c4d9897f132e 0xefc23881cb12ce 0x1d4c0dd8693084a))) (q (q (w 0x211c386875d0e9e 0xce1ff8a4d0036 0x7ec01980830ec1 0x1e9c482809d1512) (w 0x154018858d0b0e 0x13b427a850109f6 0x362ac801b001a 0x325450c81b51451)) (q (w 0x10ec21b85910b1a 0x3c00b8e990a12 0x1adc2128cb50032 0x174c2e78a4d0e9e) (w 0x28a2006c847001a 0x3c00b843b086e 0x211c00d85cf0032 0x1c746b940318d6e)))) (q (q (q (w 0x2a2401989348107 0x2734276803380aa 0x17d4048809d13e2 0x173c26f81790be2) (w 0x1ac400688471d76 0x197c04140558d6e 0x1c7434980550107 0xc244f641398062)) (q (w 0xb443d385670ae6 0x6d600684df199a 0x173c74c85671929 0x1adc42381b50ba6) (w 0x157445a88b6836b 0x3c00b8e990872 0x5e42e985cf0032 0x1adc0068847036a))) (q (q (w 0x142421b808e836b 0xe7400c800f002e 0x2efc3d341bb908e 0x72e2e78145070a) (w 0x32541aa8bbf1115 0x72c00c800f002e 0x1ce443e8ad10376 0x3442381390472)) (q (w 0x109435b86b10d26 0x1c740da80550cbe 0xcc04e40558062 0x2444c8898b09da) (w 0x137c0bc85f10bea 0x6d402a8c870b9e 0x211c35b80310e3a 0x5ea006c74f001a))))) (q (q (q (q (w 0x15ac70e8d951166 0x13aa018c2390e3e 0x2ea2019c97701f6 0x15607f8a571466) (w 0x3ec1a587e30621 0x265a04ec2390642 0x161c55f41398ee6 0x28f418141b5936a)) (q (w 0x6ee0068079108e 0x187c0e5c23b0e6d 0x261c2ff865f15ce 0x2b4414a41e39156) (w 0x203a10dc573146e 0x2a5a13ec4f509fa 0xa4609b83c50652 0x7b454a89e112ae))) (q (q (w 0x7fa14ac0790e36 0xca405741ff878a 0x29410842bf878a 0x36dc16b899285d7) (w 0x262c60580070b0a 0x2aa40be81d9040a 0x265c49f89570632 0x6ec52681ed0ee6)) (q (w 0x1564006807905a2 0x316c1c143038bda 0x16a438a870d0613 0x2aa454a81d903b6) (w 0xefc0dd85ed0606 0x17c4375874e8607 0xc0c55481df0623 0x24fc00889568607)))) (q (q (q (w 0x1ba409c877308f6 0x1c3c3a783390d26 0xc42196ca4d0e26 0x1e419683bd0b4a) (w 0xc461df81bb001a 0x1dcc49f81011321 0xc442c6832d8272 0xbdc17e82f912da)) (q (w 0xc0c4da820b0626 0x2a540068079149a 0xbe618a89b485ef 0x1e439e83c50025) (w 0x4c7f189568027 0x1ef44c982950bfe 0x4e4065877301ea 0x141438685170ab2))) (q (q (w 0x16a42f88c0b0e2a 0x8440ec81db03be 0x1c37582f905a2 0x293417b8c990e9e) (w 0x2a5400680790376 0x2aa2009c753018e 0x1d3c37585f70ba2 0x272a009c1bb0026)) (q (w 0x69416a82a70552 0x3dcc29280fd01da 0x215c3ef87971586 0x110c2b9862710b2) (w 0x193414f40c78a0e 0x13ec047806d0de6 0x199406340ed8c2e 0x3b2063c8ab130e)))))) (q (q (q (q (q (w 0x31c4c5808f00a2 0xd84009859b1326 0x1d3c3498c99000e 0x6ec3a987bd077e) (w 0x66a063c3451556 0x39042d485f503b2 0x6962e685170b0e 0x9ba0f0c5ff03c1)) (q (w 0x185c150829900c6 0x20044c5866503c2 0x264c063822f1e8e 0x261c4558aab034a) (w 0x166c09c87730196 0x4c0068079149a 0x1c7e38361068a 0x31e16881bb1932))) (q (q (w 0x16341e383a30275 0x3416880c70a26 0xaea063c1bb149a 0x1c2c11682971ac6) (w 0x4942608bd904da 0x1314117838b0fa6 0x35c4310413b8662 0x199415f89570276)) (q (w 0x1c6c3de89931316 0x1e40ab89b10a26 0x1e409c80790ee6 0xd641ae864e8277) (w 0x162c2f88ac70ba2 0x12bc09d84fb102a 0x3452684b90a26 0x32647e383610026)))) (q (q (q (w 0x6ec3a9874f0d26 0x262a09dc0c702ae 0x2b446c38621033e 0x39da0cfc38b146e) (w 0x19e430086f30c76 0x278c5f0898b09f6 0x2d4c237812d0516 0x13140cf88331a7e)) (q (w 0x3d42bb80130e36 0xcc42e88c99000e 0x1dcc4c985a30716 0x31c09d81390196) (w 0x293403c874f0d26 0x1bca0cfc00d0376 0x262c21081a589f6 0x197432f86651072))) (q (q (w 0x3f1c009838b033e 0x1e409c87730ba2 0x67e00681bb149a 0x278c03a860105d5) (w 0x1d627d83310cf2 0xc1c694898b025a 0x15dc09c80130e36 0x141c64c800701ea)) (q (w 0x255c0cf884503da 0x1d4c3de899303fe 0x3403c80cb0ee6 0x31c0ab813b149a) (w 0x370c28d85a8833f 0x1d44c541e1842a 0x278c32f85ff17c2 0x4e43a786930026))))) (q (q (q (q (w 0x264c64c800701ea 0x3403c80cb0ee6 0x4ec42281e1149a 0x31c0ab819f0b86) (w 0x143203ac3310376 0x21140f680750522 0x1ef44c9819f0b86 0x32c3b9857701ea)) (q (w 0x3403c871b0276 0x55c64c80070ea6 0xc1c4c54075818e 0x15dc07a85850277) (w 0x4e406580910ee6 0x1c6c0ec80a70422 0x29e0ab80070ea6 0x32c3b980f50275))) (q (q (w 0x15642bf85850272 0x1c6c25c80a705b6 0x145c2d48c99000e 0x293406380750b9a) (w 0x1d600680790376 0x218a053c1b7127d 0x4e40538239143e 0x842063c0790ab2)) (q (w 0x31a065c5f50122 0x25b40cb80cb0b0a 0x1d4c3498425077e 0x1d40068a4d0e9e) (w 0x6ec2e685170b52 0x1dc4c540c782ae 0x4e40538a4b0ee6 0x1d4a03bc58500f2)))) (q (q (q (w 0x145c2d485f50362 0x69a053c1bb0b9a 0x1d5c49f898b0d26 0x4e40fd83bf091e) (w 0x29c2bf858500ee 0x2934063849f0326 0x1d400680790e36 0x6ec2e685170b52)) (q (w 0x5242c3855080ef 0x145c399807705a2 0x19ea03bc1bb0b9a 0x264c4c580ff0aba) (w 0x4e43b9893f1322 0x13ec00380a7828a 0x29342fa85f10416 0x3403c871b0376))) (q (q (w 0x32e168807700ea 0x1e438d8a4d014d 0x4ee1968078814f 0x5940b782770981) (w 0x1e445638e6b0822 0x1d3c212813b14ea 0x29c27d85fb136a 0x1d40068a4d000e)) (q (w 0x32c2d182d100ee 0x341c09d40a78376 0x32c2d180a7093e 0x340dd8a4d05a2) (w 0x69c4c540a780ea 0x4e438d8773127e 0x4ee33280308197 0x32c4a489ed138e)))))))) (q (q (q (q (q (q (q (w 0x197c10e40cb8272 0xc449f41658cba 0x5ac3b9899302ca 0x4c06584fb0bf6) (w 0x4e4053807700ea 0x5be0068079149a 0x19744188d8300c1 0x264c13480310fc2)) (q (w 0x1c6c3b98577127e 0x292c34980cb0272 0x17440b780070422 0x13ec2f885fb0b86) (w 0x29343a786930196 0x1d400680790376 0xdfc053815700ee 0x197413a829a80c3))) (q (q (w 0x8e42b58031024e 0x1dcc4cb893f1326 0x2444108825f0182 0x10f42f881b90ba2) (w 0x1a4c21284fb102a 0x5145be8ac71cd6 0x184289874f0ea6 0x4c38d80a702ae)) (q (w 0x2934006807900ea 0xb82030c0770376 0x4ec4c540a7801a 0x29c4cb893f1326) (w 0x162c349842505a2 0x293403a874f0b1a 0x8aa053c06100ee 0x1c240558325015a)))) (q (q (q (w 0x34fc502875b03ba 0x12944b7846f0672 0xac421e844b109a 0x1f0c3cb80e51582) (w 0x1fa453e80531062 0xf6c1348bd30fc2 0x7b40f0816b000e 0x261c2ac871b108a)) (q (w 0x3ec11c85071156 0x13ec0b2865d08fe 0x197c00980610b2e 0x264c3a786930062) (w 0x264408082d100ee 0x29c09c8075127e 0x3403c81bb149a 0x19246dc86fa815b))) (q (q (w 0x27bc26b80b9006e 0x17442f680ab09e6 0x1bcc3058275015a 0xc432e81650cbe) (w 0x165c3a784fb0d26 0x184009810105a2 0x1e40dd8a4d0272 0x264403a893f001a)) (q (w 0xdfc03b8993014e 0xc600680790ee6 0xf2465383c51125 0x127c0bf896f0e7a) (w 0x145c06385a91c66 0x255c19089910b9a 0x6ec0188773127e 0xde03a800d00f2))))) (q (q (q (q (w 0x8e404e8d451371 0x262c3a78679084a 0xdc4c981370162 0x4e400982d10726) (w 0x255c4c8893f1156 0x1e452680750ee6 0xdfa01bc031001a 0x24fc4c880370202)) (q (w 0x1e403a81390ee6 0x2b7201bca4d001a 0x26d42e880db0726 0x20540b285f1158e) (w 0x19944c584fb0b16 0xd1c3f38a610352 0x24fc4ab82390642 0x293403a8013132e))) (q (q (w 0x1d3c21285130062 0x6ec01b8753077e 0x3600680790ee6 0x2e4a009c6650941) (w 0x173451f40318742 0x175c20e8766806f 0x1d629e899a80c3 0xd2403bc0e302d9)) (q (w 0x221c2aa887c813b 0x28ec2bd800c814f 0x2c600689d0815b 0x2e632a8305098d) (w 0xfc2063c1c5000d 0x347c12440cb8a26 0x174c03c41018a66 0xab461d87648273)))) (q (q (q (w 0xc04268816b0bda 0x11b41f4803f1a22 0x113c3888b8a807f 0x19cc7848b7905ea) (w 0x5a42c5845709f6 0x1de400689f48277 0xdd423c41658efa 0xf94003416f8d9e)) (q (w 0x13ec4f4801a82ff 0xfa4003401b8e5e 0x65e6f588908327 0xdba0cfc47d05c9) (w 0x73c45141a78802 0xd1a022c045008e 0x11e7df8f8f1bd6 0x6a607a81f90359))) (q (q (w 0x67639684150339 0x3fda0d6c4f51bc9 0x22220d8c4cb09c6 0x6ba0dbc121021e) (w 0xc5c05541af8682 0x21c0e184d103b2 0x14f40db81af1112 0xec40d841b988da)) (q (w 0x6dc0d788890766 0x70c0ec824f08da 0x6bc444808709a2 0xf4c1df853d036e) (w 0xf4400383cd08da 0x304422341b1879e 0xab412741bb88da 0x62c44480ab010e)))))) (q (q (q (q (q (w 0x6ec253846d031e 0x11b40d88c1100fa 0xf4c1e783bf079a 0x1c24f83d1000e) (w 0x130203ec3cf07a2 0x11b4004810f0242 0x27fc2e981788013 0x15ac05680878ef2)) (q (w 0xbba0d8c5590afa 0x4a439c89d10cbe 0x1b1402680d48377 0x4b43968e031d52) (w 0x295c04c815d12d6 0x221c5388a7d0f36 0x6c418c81bb10f6 0x7dc079807d00ca))) (q (q (w 0x343b980790ef2 0x18455440d58efa 0x1ce40dd896b009a 0x162c043856b05ae) (w 0x28c443e812913a2 0x1e400680d50f9a 0x1943bc877d0ee6 0x3cc00f816500fa)) (q (w 0x32026c35b03ee 0x13602680618efa 0x1de43be800d1419 0x11542358c4e81ab) (w 0x20542eb85cf02d6 0x6c62c584fb02f2 0x26dc4ff827b0305 0x4a443d85ff009e)))) (q (q (q (w 0x1e0c3ec806513a2 0x13da0c1c8cf1376 0x39c0c1889b08d6 0x8f411a888714fa) (w 0x6c44e883570252 0x59403e80650646 0xdfc0268007003e 0xfa0c1c77905c2)) (q (w 0x2224268816b082e 0x11b400481b70116 0x55c0c1898307d2 0x134003801f02ca) (w 0x1df43bc82e106fe 0x17542a8400981aa 0xa201fc733029e 0x125432f86c50c7e))) (q (q (w 0x1dcc03c84150e5e 0x233c11c801f00ca 0xb644c1839712d6 0x1c143be800d0ef2) (w 0x1f400480d51492 0x2742014c87d15a2 0x188c0938665095a 0x27fc2bf8539087a)) (q (w 0x19443e8ad10052 0x7c0b282390ef2 0x1f34071877d001a 0x2406a8a490e0a) (w 0x6c03c400980fa 0x1dcc4e8865d0cbe 0x19400481290e72 0x3543be800d0ef2))))) (q (q (q (q (w 0x20545a5816a8013 0x274432e807909f6 0x21f409487390ee6 0x1de403280091462) (w 0x134003801f02ca 0x2606a877d001a 0x15ac4e8808705c1 0x3400485590afa)) (q (w 0x2b2004c7790efa 0x5942be857b0276 0x1e200dc009003e 0x1f446540298b9e) (w 0x13440d788ae809b 0x21e23683e9036e 0x21544c1819d12d5 0xd141fe807917d2))) (q (q (w 0x1de403080070ee6 0x21f44be816e8117 0x4ec4e8808b1462 0x7c0b280650efa) (w 0x1843b980790012 0x11d44e8408b8ef2 0x7c0b2877d0276 0x58c0118542824f)) (q (w 0x1e6c073834f0692 0x22c093888714fa 0x19400380f303ee 0x6c004861900fa) (w 0x1de403089bb119e 0x21c10681b88047 0x7c0b2815707d2 0x37c07b8170810f)))) (q (q (q (w 0x2fb404e822f13fe 0x21c4c1832316ba 0x59430c813b13a2 0x8c4dd88cf003e) (w 0x29f4073887b14e2 0x1de40308127110e 0x1df403e80650012 0x2f5c20381b2810f)) (q (w 0x151417987070382 0x6c03e81d11a72 0x29b433189bb119e 0x29f4026887b1062) (w 0x2744032897d110e 0x594004877d0276 0x21c0308779003e 0x10ac15589c28117))) (q (q (w 0xd240cb82310e0a 0x56c0ac8135069e 0x198c4dd88cf0116 0x39c401887b14e2) (w 0x221c53e804d00fa 0x15c043806512fa 0x243be813b13a2 0x1843bc801f02ca)) (q (w 0x295c10f896a809b 0x14442bf807715d6 0x11c4026848c80ef 0x29f43e8807713fe) (w 0x25f43318887110a 0x8c00d807d00ca 0x243be813b13a2 0x1843bc801f02ca))))))) (q (q (q (q (q (q (w 0x6c0b782e08037 0x594004877d0276 0xe3200dc43d003e 0x6dc1a7860f045e) (w 0x594004807d01c6 0x8c0308779003e 0x2d744c1404d8036 0x170c31b8253045e)) (q (w 0x141428989651c6e 0x1cb402685370e22 0x221c4b5883114fa 0x5bc4be834310f6) (w 0x1a44ff877300f2 0x1df409d89d10036 0x243bc80610046 0x2600f816500ca))) (q (q (w 0x290a00dc16b000d 0x17ac68240238e1e 0x19dc1be404d8e1a 0x1de006899a80d3) (w 0x2642043c43d1411 0x15f4056408b82ca 0x2b619889e0813b 0x114a06fc1250851)) (q (w 0x261455940e78ce6 0x49618e818c81ef 0x9ca093c3190501 0x19d40e641358c2e) (w 0x12e02582a4829f 0xe6a06bc25501ad 0xe4403d41598cea 0x9618e802480f7)))) (q (q (q (w 0x25f20adc33b0b65 0xe2c2de416b8e3a 0x5c628a84ae82df 0x8820c0c6750301) (w 0xe3c0bb41838b22 0x4ce393813282ef 0x6a20c6c329034d 0x229c73741978b6e)) (q (w 0x69e2be8a1e833b 0x18fa0d4c617050d 0xc3c02141af8e46 0x6c624081d28087) (w 0x2ba0d9c72303a1 0x15cc1c440af8ad6 0x6e61f081f0836f 0xbb20ddc7230b69))) (q (q (w 0xc7402041c18e46 0xce03280328083 0x2a0a001c0030009 0x1cb403c40058b02) (w 0x71639580788387 0x1e20e6c65100f1 0x109c03c41cf882a 0x74e365807883a3)) (q (w 0x1e20ecc6d300f1 0x176403c41e18bba 0x7ee20e807883e3 0x1e20ffc41b00f1) (w 0x105c03c420b8832 0x8762eb8078842b 0x1e210fc76700f1 0x1d9403c42218ec6))))) (q (q (q (q (w 0x1e63b080788457 0x1a0c7c18f000d 0x62c00341918322 0x45608a80068317) (w 0x1a086c10d000d 0x41c003410f821e 0x8b61f98006820f 0x1a124c3ed000d)) (q (w 0x47c00342098412 0x4860908006823f 0x1a089c113000d 0x80c00340818102) (w 0x83610680068407 0x1a102c205000d 0xfbc003424f87ea 0x6fe0df800684a7))) (q (q (w 0x66a003c1bd000d 0x68c095419b8346 0x6f60d182108257 0xfea108c1a30425) (w 0x68c4b642138346 0x34e19180d28347 0x238212fc1d10dd9 0x162c2c6898b09b2)) (q (w 0x264a134c3dd0ab2 0x1fba137c6c5035e 0x77c0148aa917e6 0x13ec40a86790be2) (w 0x9de0ec80aa84e7 0x1b140e885ff035d 0xa060ec822084f7 0x13fa143cab70a49)))) (q (q (q (w 0x2aa46ba4291885e 0xa5e30b8430852b 0x2aa433c81ad14dd 0x1ac0d68366853f) (w 0x13ec0558aa9053e 0xc344c9429f8cf2 0x4194873b0b0a 0x82c0ee895712de)) (q (w 0x17da152c3ff03f6 0x13ec51f42a7841a 0xac610280aa8553 0x21d215dc5f50122) (w 0x264a083c113020e 0x44e2e181391ede 0x11bc23b82df1325 0x21d215fc4771b96))) (q (q (w 0x8aa16ac11f021a 0x1b1410f42d78b86 0xb7e5fa899285b7 0x14e20d0c1a10455) (w 0x73c11042e1822e 0x43c090887485d7 0x48608b8940821f 0x15742fa81391325)) (q (w 0x16fc6d442ed8ab2 0x7442fc87f285df 0x162402842f78ed6 0x4e400289ac85f3) (w 0xbf6288857f038a 0x984181c1d1025d 0x29b425a836d08e2 0x262c23c812910f6)))))) (q (q (q (q (q (w 0x264c2b581370e42 0x1dc400686e0860f 0x2b8c0b38ca8861b 0x376c1c780db0386) (w 0xc3422f826d0236 0x59e45d8b868237 0x5e00b8195027d 0x2df2066c1e90199)) (q (w 0x10c209fc493092e 0x70c03c419585ea 0xc3e2848c8683d3 0xc4630b82750531) (w 0x65616481cd0329 0x2a92189c47318dd 0x18c189858d023a 0x19d415088011e8e))) (q (q (w 0xc4e19480ae8543 0xb72175c1c305d5 0x264c16ec139038a 0x4e40e28078862f) (w 0x1c7c2838286864b 0xe142218d2c850f 0xcb637b86f900ca 0x88219fc0d5132d)) (q (w 0xa521a0c1c303fe 0x1d43bc88e1054a 0x197437982fb0306 0x22c10f84fb001a) (w 0x59600f816480eb 0x19942b9821b0fc9 0x6fe0c781be8437 0x3de217dc17f06c9)))) (q (q (q (w 0x2b2c05b4343848a 0x31e79480c6868f 0x4021a5c465016d 0x140a080c12304a6) (w 0x14543e3434b8696 0x9243a943518e2a 0xd5606382e08493 0x882156c2ad0769)) (q (w 0xc9423c435783a2 0x10044cd435b8862 0x252a038c0711306 0x71a1aec9930012) (w 0x2ba0e3c0610012 0x27444ff84010cca 0x1df406a857f12d6 0x18400f808b0ef2))) (q (q (w 0x1c547358331063e 0x2dc45e84591cae 0x71c19a83370602 0x35600f808b02ae) (w 0x1de406a80611305 0x260a030c1c70666 0xcac0e840d58922 0xb7410f846f0d8a)) (q (w 0xf8c1a541c78272 0x28dc0e581b68657 0x1ce40a9887d0a16 0x110c33285b10f26) (w 0x274450685730436 0x26ec46788010542 0x4744fa811501c6 0x27fa0e5c1091eea))))) (q (q (q (q (w 0x54c2fa85070b0e 0xa862b984430cca 0xa8450684730dc9 0x874103818313a2) (w 0x38c0e58aa9062a 0x3dd408e89f50232 0x8740a341098212 0x1df408441198b0e)) (q (w 0x25aa084c7730722 0x51e38f87210056 0x4260a381091335 0x62e0c9818b076d) (w 0x62a0e5c2150559 0xffc195418b8416 0x8961128380840f 0x97a150c1ff0701))) (q (q (w 0x73c1c142ad8c2e 0xffc115432b8386 0x8840e980a0866f 0x170c16d40a18e2e) (w 0xb6e1ff85471a72 0x4dc39c885b06e5 0x25a1a5c7210ad6 0x25e2bf8139012a)) (q (w 0x31a1b3c1231cb1 0x48c08082590b16 0x72e19981ca818f 0xd52018c0650061) (w 0x212cc58d022e 0x9840d943558926 0x73c1958381025a 0xbf20d9c1c30672)))) (q (q (q (w 0x8740c141498292 0xdd61398a0886d7 0x17da1bec54f00da 0x8541404381843a) (w 0x72c0c580aa8503 0x1f5411f418b84a6 0x9c30189d50f02 0x393c313861f19b2)) (q (w 0x9e2b984430cca 0x72e3eb81490635 0xa40c980bd000d 0x9647948469043a) (w 0x75c40a880f0bea 0x2f62c682e1022e 0xd7211fc22d0ea5 0xc941ff89570846))) (q (q (w 0x744536822105d6 0x20c43d83cd039a 0x262c04e8523034e 0x321a0d3c34511c2) (w 0x76414884ff085a 0x8342f880ab0052 0x205427d858b040a 0x87402682c68637)) (q (w 0x203c2fd85f50a02 0xb1e0ff821e809b 0x23d208fc11f0601 0x2941b542d185a2) (w 0xa441bb830e814b 0xc060e983248523 0x3342fa80910379 0x15fc04a8301061e))))))))) (q (q (q (q (q (q (q (q (w 0x24609c82fd0a22 0xc3c3f7842d09b5 0xa405d829103a6 0x205427d81df037a) (w 0x214c37e8d2c812b 0xb1a05dc69d0886 0x8941de40cd83b2 0x77e0e182eb039e)) (q (w 0x17c2112c1fb0155 0x13fc163c46b0052 0x274427d80a50603 0x3419289ff0ace) (w 0xd144988cd2868b 0x20544e8435d85d6 0x340ec827b136a 0xdde34186c686d7))) (q (q (w 0x162c56387ef0a71 0xa4401481e8870b 0x7fc0fd80ab0a02 0x9c2dd8d6a8523) (w 0x110c51b8ccf15a2 0x2b446678d8d005e 0x221c43e8a7d146e 0x199422187391a2e)) (q (w 0x75c1e1819d05da 0x1943a189871156 0xa9c15885f6805f 0x10b40ec8c870052) (w 0x13ec2a786f3085e 0x1d2c153c98b0cf2 0x22c49f802f11c2 0x4546bf402f956a)))) (q (q (q (w 0x333c2dd80268563 0x199451b8ad10d9a 0x1d2419640278886 0x15dc013887d12ee) (w 0x261c45587470cca 0x93412982b111c2 0x13e44ab42ed8116 0xcb64bb816b0e42)) (q (w 0x54a0c5c3330315 0xe947aa818701d2 0x15dc3908329196e 0x3a425d895681d3) (w 0x2040c5896f0e76 0xb8c17487cb0546 0x1a4c34a869b0f16 0x1fdc51b8027199e))) (q (q (w 0xcb443d887d14da 0x22ac332844305da 0xac44708577130e 0xa9c045824d04a6) (w 0xbe19f8ab5005e 0x1943328573104d 0x1bc0c188e08103 0x744643865f0052)) (q (w 0x1bcc217842d03b2 0x262c27d86790a9e 0xf7c07f8ab50102 0x22c01785bf067e) (w 0x204c10c827880df 0x1c1c07e85210482 0xa3428c86950d36 0x2b4401385250a56))))) (q (q (q (q (w 0x21ec43e8a6d146e 0x55c20187210e72 0x110c14389871156 0x9e33285bf0ae6) (w 0x238407a85e70659 0x19942218573004e 0x16144c940278b7e 0x197c01488510be2)) (q (w 0x23840e88c8701ea 0x1274379842f085a 0x262c33c84fb0a9e 0x16fc19f8ab5004e) (w 0x1bc49f808b005e 0xbe13a8302804f 0x1be38f87210805 0x2060da81d90649))) (q (q (w 0x4ba074c0bd004d 0xffc130821f0f3a 0x2f5c1a5813701fb 0x8820a9c0650642) (w 0x54c4ab81c30522 0x25c4c9847904f6 0x4a443d8a6d1062 0xc6c4c5809d0cca)) (q (w 0x19419f80e911c2 0xa82074c027127e 0x6944c5415384e2 0x197432f866503a2) (w 0x187c2ff8296830f 0x14e4590870d087a 0x1ea20c5c27b0a66 0x1a543a2861d0332)))) (q (q (q (w 0x8f452c80e30316 0xf7c1908dab046a 0x21f4568888714fa 0x62e03285670e72) (w 0x255c08d834102ed 0x264c23c827b0316 0x9c2c6847f012e 0x24fc0748ab5030e)) (q (w 0x262a0c5c33f1156 0x9c2c6818b06fa 0x321c14f898a8317 0x9ec0e8821d0052) (w 0x73c140822b03a6 0x297c4ab81c305d6 0x1ce44438a7d0132 0x2440c389930ad6))) (q (q (w 0x3a40c588e1156a 0x9c19f893f00ca 0x199419b80ae80cb 0x255c18f870f0bda) (w 0x31c47089931316 0x15fc2c587d306ca 0x40409182530b1a 0x1941268027067e)) (q (w 0x47468f83628133 0xc1a057c58d0722 0x121443a846507fe 0x9344b7850f09de) (w 0x3f41a540c788fe 0x4dc063832917ae 0x1ce443d883114da 0x264c13d871f0ad6)))))) (q (q (q (q (q (w 0x21d2063c47f08f2 0x1f4c0e18d130222 0x2542f840e981be 0x31c4c5858b09f6) (w 0x2440c380e912ae 0xcfc05788e1156a 0x264032824d004e 0x984054402780ee)) (q (w 0x185c2fe843312d2 0x2efc30f85bb0046 0x1f4408a81b7199e 0x29b451b8ad10d9a) (w 0x21f4442893f1556 0x8bc11c823b10f6 0x110c2b984bf0e72 0x1a7403788ab0cca))) (q (q (w 0x1502011c3c3067e 0x2aa40d681d30882 0x13ec0528a09052a 0x262c2c8806d0cf2) (w 0x1d0c01185bf0436 0x9c4c388ab067e 0x255c045807700de 0x19613a812e8047)) (q (w 0x199439c81bb04f6 0xcfc455898b08f2 0x62204ac55d0a76 0x24fc78c80a51dde) (w 0x1644036837b0296 0x1bc013833f012a 0x8c015855d071e 0x321a011c0770116)))) (q (q (q (w 0x185c0e88a0b1caa 0x1bfc05d4099839a 0x2a62df83e10372 0x71a04bc0970045) (w 0x29b453888b907fe 0x24fc1908a070fc2 0x2be4c982fd025a 0x2bc05dc2b50045)) (q (w 0x25e04b8992818f 0xefc789817d127d 0x75c08b82591a3e 0x3f64c5858d067e) (w 0x2f3c49f8aab0175 0x199404b856701fa 0x8c013833f1316 0xd54170409792ae))) (q (q (w 0x2ba05dc58d03ae 0xb7405d80c70722 0x9c19f89930272 0x2be04b89570046) (w 0x1c04680bf0bf5 0x17940ba845118c6 0x16340eb811705c2 0x21c0f2408d80da)) (q (w 0x1b42c680770d3a 0xc8450387e714c2 0x2bc29d808d12ae 0x2aac0138023012e) (w 0x29414a4087867e 0x197c27d81d1011b 0x25c19f8087015f 0x29455480ec810f))))) (q (q (q (q (w 0x255c006899b07b2 0x24fc08e814c8177 0x21c036858d0176 0x8c013833f012e) (w 0x7fc68f8a86810f 0x70c08d8177013e 0x8e011858d010e 0x1b3430f823b02a1)) (q (w 0x1a7466784bf036e 0x28dc22186650aee 0x21e094887d15a2 0xaa204bc8ab00ee) (w 0x61c28e40bb8272 0x8744478aa91062 0xa5205fc7210b86 0x2114102820d04ee))) (q (q (w 0x2ec4c984fb017e 0x1c8404580971316 0x9c01188e112ae 0x135464340bb867e) (w 0x133c50581a9094a 0x73417b82bf03a2 0x25dc33c84fb0cbe 0x3d43bd883310fa)) (q (w 0x15dc4cd869d0176 0x1c8404580971316 0x9c01188e112ae 0xa5204bc00d067e) (w 0x74440a84fb040a 0x8e41ec81a70177 0x26205fc99b0d3a 0xa42a38aa908e2)))) (q (q (q (w 0x4ba04cc5c3043a 0x12d41b6847104c2 0x20c404c821f07fe 0x4a413d887b14da) (w 0x15ac390898b08f2 0x3da04cc993026e 0x11643f780ab04d6 0x81410685151576)) (q (w 0x2b1c29985391a3e 0x5b404c858b102a 0xcfc05f893f0246 0x8c4ab88e1004e) (w 0x49205fc00d012e 0x8740de806b06ea 0x162c27d88150be2 0x238419f80910132))) (q (q (w 0x2fc04b802312ae 0x81410e884480d7 0x74414f8440812f 0xa542a081d303b2) (w 0x25427d80971552 0x8c01389930e3e 0xaea04ac08b00d6 0x744097854b03fe)) (q (w 0x24fc13a866d015a 0x22ac043874b0e3a 0x262a043c1390116 0x25409c80870552) (w 0x8c4708027067e 0x54a043c99b00d6 0x7ec5ed40958386 0x21e0068086812f))))))) (q (q (q (q (q (q (w 0x8e40d380830175 0xab204cc99b0d3a 0x11a404184f509aa 0x14cc29b822f0b16) (w 0x48c06f807f01d2 0x264c2b58099127e 0x21c035802311c2 0xcfc013899b0d3a)) (q (w 0x15fc06682ba8133 0x21c03580990272 0x370c1954087801a 0x1cec4b7809983be) (w 0x24fc198899301c2 0x2ee47085770296 0x16145728f5d1ddd 0x2aa40c380a91316))) (q (q (w 0xe2c05d8139012e 0x15dc0a5893f0662 0xcfc045807711c2 0x21c0358023004e) (w 0xc5413e84408153 0x61c29884fb04be 0x3874041898b0cba 0x238411c826909b2)) (q (w 0x1a74054806b0046 0x21c4cd83e1067e 0x26410940bb804e 0x24fc198838b069a) (w 0x9c4c9856b0176 0x21c035802311c2 0x21c01180910152 0x11aa011c00d0152)))) (q (q (q (w 0x9ec0e084d30592 0x1994013c7390aba 0xb1c2a0406b93a2 0x21e18c859109f6) (w 0x1de44ff855d00d6 0x1c7c013406b9866 0x21c4e886650aba 0x22c035802b0ef2)) (q (w 0x1ae3bc82d0804f 0x9c04cc08b003e 0x2a61078a10804f 0x744055804f0231) (w 0x21c19280a903b2 0x9c3bc85870272 0x7c035833f0046 0x99a00fc0230116))) (q (q (w 0x13ec046402783a2 0x2a63bc8022811b 0x5f432980af13a1 0x2be4b582af090e) (w 0x10c42fe87131e45 0x734568827b0c2e 0x11e439c804910fa 0x157423f86650886)) (q (w 0x76414a40bb93fe 0x20246cd89b509f6 0x2ec4e8859100da 0x51c05783910212) (w 0x19205dc9ff0aba 0x11fc472827b08f2 0x29402888cc80cb 0x1944e8806d011e))))) (q (q (q (q (w 0xe3c4ff80350472 0x1fb41628a68806b 0x110c23c804904ea 0x2222032c38f08fe) (w 0x1ec78c8d9f15be 0x1944e8859100da 0xd41988095136a 0x27fc05d81c3071e)) (q (w 0xd619f80230152 0x2bc1c881090101 0x19629d802b0ae6 0x2a4032817913a1) (w 0xcfc01a81390b0e 0x26400f808b0046 0x133200fc00d0046 0x3eda01ac2530246))) (q (q (w 0x140c23880e3096a 0x15a409b80c3040e 0x282c72a832e80cb 0xb240e681d10c2e) (w 0x20605e801e80f7 0xc0204cc8190441 0x85410580ab0a02 0xddc64240998132)) (q (w 0x17fc13281af0d8e 0x3540c682610606 0x1e3c43780991306 0x29f41a480e301d6) (w 0x8d411e8a6d0fee 0x1ce46d5887b110e 0x27fc23c856704f6 0xc8403e872106d2)))) (q (q (q (w 0x274433288cf1376 0xc9402781d08133 0x204043809905ba 0x8c19f80a912a6) (w 0x962040c01f0b1a 0x75c40a804d07f2 0x71a026c01f0b1a 0x26639082fd14aa)) (q (w 0xdac046c08d13a1 0x2bc04c89ff0ace 0x1f845368a710ef2 0x20415783970642) (w 0x8c1b4801f067e 0x7c2c6862c8103 0x5dc68f80948133 0x2961c7858d022e))) (q (q (w 0xb9c0d780eb0d45 0x29c453e831117da 0x221c1178235047a 0x334c39c835d10f6) (w 0xd1417586650516 0x21c1b589d108f2 0xac0a480a50632 0x2a44dd896b071e)) (q (w 0x7c0e5858d067e 0x264040832700fa 0x4c046407d8046 0x334c16c8a3110fa) (w 0x25ac015836b05d6 0xc9c03e804d0ef2 0xcfc04c81cb0102 0x14ca026c01f0046)))))) (q (q (q (q (q (w 0xd1c245407d8246 0x13406c40818716 0x8742f8404d8046 0x21e27d81d1052a) (w 0x2444ff806500e1 0x2744094887b14da 0x254c01a81f70e42 0xd60ab80610012)) (q (w 0x162c27d82c70a9d 0x2a400f833f006a 0x5c201ac023009a 0x3dd414782931caa) (w 0x1c40bf836706ca 0x4a413d887b14da 0x48c0b689ff0e42 0x184054800912a6))) (q (q (w 0x8c00f804d02ae 0x9cc3764065867e 0x19e427d853903a6 0x1944e8858b070a) (w 0x2405489530246 0x19600f8023009a 0x10e185804300f5 0x88410f879d0399)) (q (w 0x200c021842b07fe 0x9ec43d88871062 0x1844e884790252 0x27fc09b856b0e42) (w 0x221c0298d608087 0x197c02887390952 0x162c33c84fb010e 0x27fc2b581370086)))) (q (q (q (w 0x1941ea81f70122 0x7c39080a9006a 0x8c0268157067e 0x70c04287d2806b) (w 0x12e45ce866c8087 0x11a44e88049000e 0x162c4ff843d1e52 0x5fc00d816d0a6e)) (q (w 0xcfc091825300fa 0x1e040807f01be 0xbfc06280c10001 0x15fc01f8f8b016e) (w 0x10c3e9813905fa 0x25403f8157049a 0x3741de400180c2 0x2b440e868f0876))) (q (q (w 0x84c0e7832b0e2e 0x20404a80070002 0x3d8c0e180df00fe 0xd4054895312d6) (w 0x8c026800900c2 0xb7a000c00d003e 0x2a02003c5590ac6 0x7e3548cb50146)) (q (w 0x47a011c24f0ea5 0x17e473f4035821a 0x7341ab403f83a2 0x1360f8830e8093) (w 0x2032cec70001 0x19603280718efa 0x1ee10482030155 0x1fba03ec37f00c9))))) (q (q (q (q (w 0x20608b858f158e 0x20c6d5869309d1 0xb62042c2390cbe 0x2e44b7846f0efe) (w 0x170c0f580ab042a 0x24c01280791326 0x2140e681d10092 0x22ac077898b0cf2)) (q (w 0x21e2b7823900de 0x9b419d8e0515bd 0x1240fd88cc811b 0x7ec0ff80c88123) (w 0x804064409380fa 0x24c11081d900f6 0x234083809100a2 0x70c038807d00da))) (q (q (w 0x381c017407b871e 0x1ec4c584790b26 0x255c201838f0a76 0x8e40328001010e) (w 0xcfc03e8071127e 0x1edc3d0402f8116 0x11c40688b5f0206 0x254441887d10e32)) (q (w 0x255c42788570516 0x74332817d02ce 0x204234898b08f2 0xc8c5c38ac7087a) (w 0x25bc65a86b70d52 0x1bc0ab82490e9e 0x5ec08b833f0472 0x158c49f807d0a3e)))) (q (q (q (w 0x19401781211326 0x34ba017c00100e2 0x194038802f045a 0x1e43dc804c805f) (w 0x7340e8803f1326 0x15ec35e80850ae2 0x22ac077898b01f6 0xca01fc8e10472)) (q (w 0xce32f80830d26 0x12401283410449 0xfc4ab803303a2 0x15ec45580ef1316) (w 0x2e2019c8e10472 0x323414a80ab027e 0x185c0e88049004a 0x130c04185131316))) (q (q (w 0x1d3c4b78693196a 0x15ec019808b0492 0x1f419f88e10472 0x4017807100ca) (w 0xbc11f893e805f 0x1292017c06500e2 0x842019c4ab05f2 0x7740b9403f824a)) (q (w 0xd4c050404d83ce 0x7ec4af4065848a 0xcc40b78b15012a 0x100a03dc1cd0722) (w 0x8e40088e1d0ac6 0xbc1ed8b010cbe 0x403e8071127e 0x68c3a94011867e)))))))) (q (q (q (q (q (w 0x1e40f580ab042a 0x7340e88049004a 0x3b1c017807d0022 0x10d2008c0710002) (w 0x1c0a18b7715be 0x47454c85111b36 0x15bc2b1808b1326 0x1e1c8806d0ab2)) (q (w 0x1e14130840b06dd 0x8bc119823b053a 0x19e40fe8b0116b6 0x2b4443d8a6d00da) (w 0x21f451b85b70a32 0x206194865f0e72 0xdcc09e853f0bd1 0x9843dd84ed0c8e))) (q (q (w 0x10f414e87830066 0x187c11782330476 0x17fc036815716b6 0x2b4443d8a7114da) (w 0x1ce4442884b10fa 0xca40408b010cbe 0x28dc2db85190cf2 0xce32f873910fa)) (q (w 0x1040a08ad30ac1 0x38b404a80510b8e 0x70c198808d0a76 0x147c01989570806) (w 0x22ac017807d067e 0xe44037806d130e 0x1c40038d2f0f7a 0x32d401f40078002)))) (q (q (q (w 0x3e42c78ac71b36 0xce1c8806d023a 0x1c401980070115 0x3b1c0088001005e) (w 0x107a003c0710002 0x7344a38049009a 0x4d44fe8edf1d8e 0x1c0e681d100f6)) (q (w 0x403680110722 0x29a003c67900e2 0x8e41ed87390062 0x17a2008c71d0cbe) (w 0x20fc02d85cb016a 0x98c00140318f42 0xc43c188130466 0x14642938c9b0e0e))) (q (q (w 0x28dc4258163144a 0x11242258a710f36 0x221c43e88851106 0x377c567895710f6) (w 0x261c1c580038e72 0x24fc38e865f03f2 0x16dc455857b0022 0x22ac001403181ea)) (q (w 0x197c0fc857b130e 0x238407a85b70e3a 0x49434382b68007 0x62405583431dde) (w 0x19e403880971552 0xce19880950386 0x21242f481fb05ad 0x3c2c41484ed0156))))) (q (q (q (w 0x16540288d0905e2 0xcc404a80331326 0x3d401880030386 0x7e433c851f0b6e) (w 0x42bd8011127e 0x22ac23f800711c2 0x1c419f807d005e 0xb4c34f8d428007)) (q (w 0x17a42d0839903c6 0x15ec455833f0356 0x221c3ef87cf03f2 0x2214425887d15a2) (w 0x16e422681e28063 0x2d440380310b5a 0x22fc60080730166 0x58415580f104c6))) (q (q (w 0xc4c2b2834b01ca 0x7e44c388ab026e 0x1e6c53883290bfe 0x32dc43e8ad1110e) (w 0x197c39c887b14da 0xc638e833f0af6 0x1201fc35917cd 0x2aa40b081e1025a)) (w 0x19e414e829900a6 0x5838a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15301853280),(1,9335079432521448742997),(2,381151978274488751783375133274627037724697),(3,125357815701630),(4,4362510361),(6,2072672),(7,128657491853445),(8,2089338279663082301866073733144582),(9,1693418337856053321),(11,70729687520766035332595859),(12,128657491853475),(13,95668316930076),(15,5132058767860468511182883339952192),(17,16978903068),(18,15973556369),(19,114361021481062),(20,122610244370528),(21,12282175574),(22,257522057164194992526507319301),(23,15301853212),(24,20827546952387106335173272157029650242705339686937),(25,564565645093357572252278702183),(26,6678451021395375169564),(27,986406529854414944),(31,7933059328929340793013),(33,529902718866360809340783280193),(34,170436516552711),(35,8052879209406021859830114300567558),(36,12751716454),(37,129207985897574),(39,13423403111),(40,14362927207),(42,31132976130364993710759965),(44,933438224939442465862746030097),(46,900820541056540744),(47,8560118009299960111148),(48,12013019161),(50,4990037326631841201492265568026727),(52,1031448573240746165),(53,83569326694424),(55,10268631104),(56,15301853249),(58,589326561905154402825410502752),(59,8322285632),(60,135255903944830),(62,15301853228),(63,117112149827765),(68,309517654213067433175907999769),(69,1736788),(71,110514207400032),(74,828762948696924286),(75,7932928714643803988094),(77,15369789542),(78,13422501913),(85,11678236816),(88,109959485063240),(92,1044943978020331622),(101,986405426651365472),(102,122058073038974),(105,34714165522853760187993618724118049721102719188998),(106,9297996782744185086015),(107,1031434827734581401),(109,117109062541376),(114,84628054391811776824156179),(115,125907840344228),(116,529902718866360809340783280192),(130,139104060137516),(131,729667262273290268),(132,9297974248804807835693),(134,99515802738716),(135,959355791071510556),(137,846818389134687053726179991616),(139,117108257234972),(141,959367336212734016),(145,117110136283164),(146,15839338641),(147,15369633836),(148,1693418337855938585),(149,7822230217109191819293),(152,66196510980246884559552608),(153,11437373174605322534943),(156,122609975935072),(157,125908377215072),(159,986405430409896135),(162,9335079442423094091976),(167,15772459189),(170,729663412841750553),(172,125906363637913),(173,8560320694926718722227),(178,14227611673),(180,1031444725486919776),(181,206715098832921),(182,118211795386464),(183,1107986125794902118),(187,7969817694242115584096),(191,103916399665180),(192,1031423830738903143),(193,999909629873037408),(194,31133234452349765158469652),(199,102814740275228),(200,120406926319644),(201,103916398542876),(202,589330189420595642534363709536),(203,85837312243827926678839308),(205,837756402512576541),(206,9297879673206928285749),(207,584362711161498060632718368812),(208,9076761959049364226145),(209,851282596234371101),(215,495452590436966473),(216,9298131907773557350453),(217,68625188548609412263343565637392457801),(223,6936818032815973228572),(225,16577388670),(226,16577650814),(228,1044961020786016300),(230,16576921702),(231,105015911309438),(232,16040050790),(235,88520954478620),(236,16040452222),(239,56524071293059637711978541),(244,130856783372414),(248,122610245099646),(249,130857253314761),(253,105015642677374),(255,105015642808446),(256,55617339931267281554931848),(262,88520417607708),(266,105015911243902),(269,2393574424927262883269366618759174),(270,122606217838688),(273,125906363785364),(274,860288145819828350),(275,959382182505521216),(276,1108011416508883107),(277,135254829940862),(278,139100905971740),(289,11074297900),(296,15369281580),(301,125906229420076),(311,8818507494184849055808),(319,2064511),(321,16980328512),(322,125909249630341),(324,954878033189175392),(330,130855843995806),(338,2475665865366905117545393299915207881049767961),(341,108203214755541699262930991),(343,16912908340),(345,562187348295793579882683085095202246246438),(348,117661972496470),(352,116561655562312),(353,13909299924279444611092),(359,12913288357932669026327),(360,83571205996568),(362,815240602995654684),(365,562203297206085942140315048015481297952790),(366,968391031161602144),(370,8707655929794820931628),(372,8707709976288884260908),(373,130854434562174),(375,4612154440623094931485),(378,128657491853511),(381,6899897532967468302364),(388,9076653868811560558742),(390,1040448),(391,128657491853464),(393,3837314614587988303897),(395,7859204757402164052032),(396,1450028),(402,130856313143392),(405,6899911046516069023870),(415,1867876),(424,959382731724595348),(429,609138438974981339362901147744),(431,15906676780),(432,16980025388),(444,1031427680908894356),(448,936836694094626912),(501,125906229338259),(514,1031425481885745288),(516,1031441426146336871),(519,311980235037580650697946431494),(538,108312768168068),(558,1053968221517553861),(563,900820541056557159),(569,125909316288644),(576,138542559174701),(579,1135006066506440749),(600,125908377215020),(601,15369535532),(602,124824837894019089818902553),(603,1058473471150161964),(606,9076798001593970114583),(608,120407396073604),(626,941364485729419361),(627,9076757450503478329493),(632,12544348970109601751060),(634,14027432032),(637,14027399264),(640,14026940512),(657,13872636146103179804725),(662,15772459172),(663,309511609399357786510797807641),(672,129755862401120),(676,8080651303615517114519),(679,129755861745708),(681,9076770979995400216723),(685,1044961021390094432),(706,119311441666144),(707,119311441272928),(709,119311307448416),(710,119311307055200),(712,119310501748832),(713,977398781112287329),(716,977398780306587745),(740,12913288357932669026334),(744,122610244640864),(760,122060287901792),(762,122060287508576),(763,122059750637664),(774,129208187396260),(779,1908838),(812,1071974922304405606),(850,8560320698775345209508),(864,968391030155190375),(874,851279839670779932),(957,1032479775680763189848315240468),(961,14499438098204019703812),(964,103366958029716727928602697),(973,3547417),(981,1765436344710070278),(990,1139514621720789050),(999,3547421),(1000,3514697),(1001,100617461989524),(1016,31435871731112846156939289),(1019,3383611),(1033,1769972933713297474),(1048,3383639),(1058,8191318255606269411424),(1064,468424944620576788),(1082,89070240825408),(1092,1134996176338190460),(1094,3416445),(1110,206715098947657),(1145,4612077878327770497053),(1148,130307497607301),(1156,463922444504809545),(1186,163424709612943488351884935172),(1190,6287802012729674287392267459231748),(1197,8560320675682781962373),(1199,95668116070537),(1211,1693418338057363481),(1218,117112149655684),(1236,1108014716319056050),(1242,95668317397088),(1260,163421989087109479419942584324),(1269,76168304069934186304077908),(1284,972888033585070176),(1293,824255499100815462),(1301,1031425481885761684),(1304,3416373),(1307,3416405),(1310,2072781),(1315,105015844192401),(1318,2072805),(1323,1387141674270367764),(1324,11363757329598631878676),(1328,3481957),(1334,3383607),(1336,3383655),(1339,1134996176338190401),(1342,3547445),(1343,6936818042712450351248),(1347,9076653868811560362128),(1358,12544222866020157857812),(1361,70125667436400930001584260),(1364,1450142),(1379,120411020501140),(1384,3416421),(1388,959382731456159892),(1393,1107986675685154966),(1399,8449581680389965390002),(1406,108312969625746),(1408,2072685),(1410,118211795656857),(1441,1062977070777671843),(1453,1603340847884836900),(1455,6653284013773808845578436851466244),(1477,1031443076219551949),(1482,3837319117087701352484),(1492,206715098931273),(1497,139103590695093),(1500,102762421346442267177754649),(1511,31435797948630255207292957),(1523,118211795820692),(1524,1387141124380139545),(1526,1387144423317872660),(1536,14351864145614343290884),(1542,999868390804242486),(1547,103367511405016791560798230),(1591,70126147164364328548991108),(1619,11363577188362718978073),(1626,139104127500352),(1631,84628054328761381772492817),(1653,28412966877252667945926681),(1655,1022435876964696212),(1694,118761685950660),(1695,103367511432038939215175750),(1700,1044936279761002629),(1706,103366957998189880329822233),(1718,226506308231241),(1741,7969822189595405746312),(1749,3837319117087835594788),(1754,138542559174685),(1773,100617327509568),(1805,1112518865903722660),(1809,1062977070777917636),(1816,74659729681894429093560452),(1819,130307497607292),(1834,130857454641328),(1838,1031443076219478164),(1891,16912228416),(1892,2064481),(1936,13134545706773861965860),(1945,1135006066506440733),(1968,116561655931021),(1991,1387155418501259283),(2019,16980074677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480438 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xfc00280db17cd 0x14442c082b304c2 0x1e6c0188993038a 0xca439c887b110e) (w 0x197c2ff81f912ae 0x1d4c3de83bf0e3a 0x4449f80030116 0x1c47080010af6)) (q (w 0x1f401788ab08fe 0x892002c071067e 0x7c04a8065024a 0xe2c019807f01d2) (w 0x1d4c00281c30662 0x4449f80030116 0x1c47080010af6 0x1f401788ab08fe))) (q (q (w 0x47638071067e 0x33ac045400380e2 0x196409f83291326 0x2e465a895712de) (w 0x1bbc0ff8215060a 0x170c55480ab052a 0x9403c83ff03d6 0x7440e686790092)) (q (w 0x1c47080031d8e 0x10d2001c0710002 0x16dc10d4005866a 0xbc03e8001067e) (w 0xc4c589871156 0x77a003c07100de 0x1b0419c81cf0342 0x36ac4ab81c3071e)))) (q (q (q (w 0xefc49f81a30472 0x187c21e85368023 0x21f4009401f8bfe 0x1bc332801f15a2) (w 0x2c041c8811d15b2 0x1d4c0088b051326 0xbc03e80070116 0x262c2bc833f0cca)) (q (w 0x1e00080710006 0x291c5e78fc7127d 0x13940338a1b12ae 0x7ac55480271caa) (w 0x73430b81d100f2 0x1ddc4cd80070092 0xcfc332802f00fa 0x1c4001898b0af2))) (q (q (w 0xb0c29140078002 0x65a008c8e101e6 0x3c8430f82cd0596 0x20bc41587cf14c2) (w 0x4e2ff8bb90886 0x15c4a282ab1299 0x7c071816302ba 0x221c5368a710f36)) (q (w 0x261c194873910f6 0x14443de802d0e3a 0x19942ff8b5b0466 0x34f42a48cb4803f) (w 0x444571819b0e9e 0xe2c04b87d309ce 0x10f400f89570662 0x19945ad861f045e))))) (q (q (q (q (w 0x7143a983e70bfe 0x21f4094401f8a22 0x1c74470801f15a2 0xa0a00fc011127e) (w 0x7e400f8599028a 0x266c47080130116 0x433285790eee 0xbc001898b000e)) (q (w 0x2c04038833f00fa 0x1c400087771336 0x5bc7e3841e8027 0x395427280c5013e) (w 0x1e40f58aa9004e 0x74430b81cd0092 0x4449f80131d8e 0xcfc017807d000e))) (q (q (w 0x403880031316 0x1da001c7710003 0x1dac00180010ee6 0x75c0ce40018002) (w 0x29fc0c781548007 0x460068952800f 0x2009c2550001 0xd7c000401f8cea)) (q (w 0x9e3078000804b 0x2016c6390001 0x118c000402f8c66 0xce31780008063) (w 0x201fc6290001 0x116c00040418d66 0x13633980008093 0x202bc24b0001)))) (q (q (q (w 0x95c000405b84ba 0x19e123800080cb 0x2037c6350001 0x26a400040718d4e) (w 0x1ee0e4800080e7 0x203eca4d0001 0x386c000407f9766 0x20e71180008103)) (q (w 0x2042ce310001 0x31bc000408788ba 0x2465a18000811b 0x2049c60d0001) (w 0x12c4000409795de 0x27e25980008133 0x2050c15b0001 0x7cc00040a3896e))) (q (q (w 0x29e0938000814b 0x2054c4050001 0x23e400040ad8446 0x2ce72e8000815f) (w 0x204dc09b0001 0x256c00040b58812 0x2e612d8000816f 0x205dc2850001)) (q (w 0x53c00040bd87d6 0x12e0258000817f 0x2060c6a50001 0x60400040c382d2) (w 0x31e06b8000818b 0x2064c1590001 0x1a400040d18452 0x35e128800080d3)))))) (q (q (q (q (q (w 0x206cc55b0001 0xde400040db9456 0x37e296800081bb 0x2070ce370001) (w 0x2e2c00040eb8276 0x39e073800081db 0x16a2000c4730001 0x13042cc819103e2)) (q (w 0xba2077c985158e 0xb203dc07b1ec2 0x1f476440f1887a 0x26c0e8835a81ef) (w 0x12c0ca40f9839a 0x185c07c84fb014a 0x6fa025c09b03a2 0xd416a409b821a))) (q (q (w 0x3dc13f804a806b 0x305a025c0f7001a 0x48c05940a5859e 0xec09540b38b16) (w 0x9c121802e8077 0x3e60fa8cbe804f 0x1c1417586c5035d 0x40600689fe81fb)) (q (w 0x14da052c0a51a7d 0x3741a8836515fa 0x26e19981230136 0x16413281d5081d) (w 0x4dc3f884b50a8e 0xc4c09b82da81bb 0x20c4331871d08e2 0x1dcc18641038096)))) (q (q (q (w 0x44609182fa821b 0x15c02d820d000d 0x184088817f0136 0xd440198536800f) (w 0x8b409183650eaa 0x64401485a88067 0x43c388800101de 0x9c0178031010e)) (q (w 0x35c04f80990146 0xc6012810d003e 0xb940ec81930579 0x9c7b086ef00f6) (w 0xc64018854f0146 0x43400f80d7013e 0x8c4cd8777004a 0xb7413786ee8047))) (q (q (w 0x17f403e899b0eee 0x264017804f1316 0x35c00f8025021a 0x25ba013c04b0632) (w 0x41453e893f17d2 0x2a744cd882f06c2 0xc607a80250eee 0x153c2df81850581)) (q (w 0x15dc07a803100ee 0x27c013843d0116 0x12c011802511c2 0x9e03e8ec68047) (w 0x1c74455810301b9 0x21ec41884710cc6 0xb2018c04b02d6 0xe0202bc083044e))))) (q (q (q (q (w 0x16e18a8aa90036 0x10f424484ed0dea 0x264c238866300ae 0x3ac4c5804f05ba) (w 0xfc29b40578096 0x2840688717021e 0x104038830f0a26 0x3ac04e801f00ae)) (q (w 0x1f4408681c311c2 0xc44ab816b110a 0x262c02782dd1326 0x238401380eb013a) (w 0x25ba01fc04b021a 0x3cc5f4834901fa 0x12c0b5888714fa 0x43400980e880af))) (q (q (w 0xfc1f08057127e 0xb744c9803112ae 0x3ac027809d1316 0x43403e899b004e) (w 0xc6025802311c2 0xa401b801b1089 0x1bcc038830f03b2 0x13ec02d86f501b2)) (q (w 0x329c606403f821a 0x20c453e811314ae 0xb045d4887b110e 0x24fc24080fb007e) (w 0x434006808b11c2 0x12f415c40578096 0x1b540d7832906e2 0x2b41b286c512ae)))) (q (q (q (w 0x8ac01a807907fe 0x2442fe87110e26 0x1c74086802f0102 0x2ea443d8a6d0026) (w 0x4c2017c04b0116 0x4340ec86dd0036 0x255c6aa82b88037 0xc3c00d81e9064a)) (q (w 0x20c4089802f0082 0xb040278ba910f6 0x7c02b80bf007e 0xc4045802311c2) (w 0x6e025810d004e 0x255c18f81c30611 0x76c15c852f11e6 0x17c42fb858503da))) (q (q (w 0x15dc554821d054a 0x13ec08688e10116 0xae2017c04b127e 0x1c41878089006e) (w 0xbc37a80d90d26 0x22c2df88e1127e 0x8aa017c4fb009a 0x15040408aa9054a)) (q (w 0xd602584fb009a 0x1b7c054838b12ad 0x57403a8053026e 0xae40f6897702c6) (w 0xdc2fb87bf10fa 0xa401a86930ef6 0x2fc00980e7061e 0x4342bb871d005e))))))) (q (q (q (q (q (q (w 0xf84470808b01ea 0x1eaa014c04b09f6 0x7bc321864705e6 0x4b40af815d0906) (w 0x141438188130aae 0x13c429386a10d32 0x71409c80f90a56 0x29c43cd8a370ef6)) (q (w 0x21ec443887d0572 0x13c3318ba910a2 0x3d42df80290582 0x15dc01380770036) (w 0x43401180310116 0x1c7447088ab130e 0x162c04b401b8096 0x9e3bc801a8047))) (q (q (w 0x42014c77d0035 0xa400d82d10012 0x1aa004c01b0ef2 0xc4a008c1650efa) (w 0x2b44c1896b01aa 0x9c4e889ff0cc6 0x2cc003803302da 0x18401480090246)) (q (w 0x2762003c04b0036 0x99420380e50042 0x5840ae805904c6 0x4dc3f884b50f36) (w 0x26ec4b5887b110e 0x198c0b58471119e 0x7dc0588101001a 0x13c16e80430096)))) (q (q (q (w 0x2408680130046 0x1c01380610052 0xbd2003c04b0036 0x144416e80ed00e6) (w 0xc3a004c10d038a 0x27fc51e874f0d52 0x2742b580c30012 0x18401380070ab2)) (q (w 0xa403580290036 0x4400d40078036 0x260ab8007800e 0x2d7c11b8021069d) (w 0x262a008c009091a 0x6e003804b016a 0x406d800500dd 0x314009801f0722))) (q (q (w 0x160258007017a 0x21c6774021823a 0x32c2c680df0182 0xc5a011c00701ee) (w 0x198c6d5876b0ace 0x266c05a804f0036 0x3dc2c6822f0362 0x252013c04b000e)) (q (w 0x376c0bb838f0ed6 0x266c032802712ae 0x9e00380f70b1a 0x9c011c01f0045) (w 0x22b44c94027927e 0x1dac51882dd10fa 0x45c08d895714b2 0x3dc4cd802701c6))))) (q (q (q (q (w 0x2d4027801b127e 0x6e03e80070096 0x261429940278ef2 0x1634011806700ca) (w 0x27fa011c00701ee 0x28c416e887d115a 0x3244b58a570ee6 0x147c01389eb0162)) (q (w 0x6c799810b01c6 0x3ac0278023022e 0xabc003804b01ee 0x1c01080f7001a) (w 0xa6a00dc08b001b 0x35c0318039033e 0x29a010c0070096 0x3b2401080238512))) (q (q (w 0x9400f8319013e 0x10d2010c07d001a 0x27c1c780c900be 0x84003801f0632) (w 0x16440248a088043 0x292012c00700c6 0x3c4c9859b08e2 0x17d442084f50b0e)) (q (w 0x29f408980470bee 0x21ec44381d71062 0x262c2b98ba900aa 0x1943b58093004a) (w 0xc8445589870e3a 0x1c025801b12ae 0x17c409c8050801f 0x12c27d8591011e)))) (q (q (q (w 0x1dac0468027800e 0x3c000887500ce 0x343bb8021003e 0x8415784811336) (w 0x1b40128aa2801f 0x35b2012c0070b22 0x6c02288b114da 0x4e42fa40298096)) (q (w 0xbe00381d70b0e 0x10f42cd80af0059 0x27fc2388011014a 0x2104600879f005e) (w 0x29f43e880471f1e 0x221c44282311062 0x740328dab10f6 0x15cc5d480550642))) (q (q (w 0x26ec4b588890cc6 0x9401487790162 0x7c3b984810e3a 0x3c200ec04b0036) (w 0x1e7c2cd801101c2 0x1e244208c010b92 0x3e3c28384710266 0x29f43e889ff008e)) (q (w 0xbc11b8a6d1062 0x36ac43d8887110a 0x198c2b98ba900aa 0x26ec4b580b10642) (w 0x19c01380290ef2 0x120400f801d042e 0x1df400d804b0ee6 0x7601082af001e)))))) (q (q (q (q (q (w 0x2a1c2c987130175 0x2aa418e81fb1b36 0x21d40e18063016e 0xe3c064853b0eda) (w 0x266c00e801f0056 0x802010c007001a 0x2dc18a8aa9136a 0xe3c064887500c6)) (q (w 0x740108007003e 0x5cc0318a768043 0x33460b89b5025a 0x11c443d85c31062) (w 0x119c02e87391212 0x32401385070aba 0x1dcc38e802b071e 0x12c00d80070efa))) (q (q (w 0x8603e801d0042 0x2aa437589b50701 0x2dc3b5802d04e2 0x21d401d803d1a92) (w 0x7c1c780c9020e 0x3c763899b0042 0xa007c00d000e 0x260a001c0071b6a)) (q (w 0x6cc53e877917da 0x17439c887b110e 0xe3c013855d08ce 0x12c00d871d0056) (w 0xabc3b98025800e 0x38c007877d003a 0x27a007c07d0042 0x2aa00ec00d0046)))) (q (q (q (w 0x76428084f5002e 0x44c38980790bee 0x20c4042808d01be 0x75c083887b045e) (w 0x15cc02a8ba91b56 0x1dac013898b0cc6 0x3c00a800b12ae 0x6c003801f127e)) (q (w 0x34a00ac00d0096 0x22341c1896f07fe 0x70c19587f714fa 0x1dac43d888710fa) (w 0x261c38e82ef0e72 0x6c004855d1156 0x23c233801d0096 0xac1c7853b00a2))) (q (q (w 0xc00a8141067a 0x24fc007800b1d8e 0xe02580071336 0x1c2c381c50aa5) (w 0x3c005801c8013 0xb2005c0030efa 0x29421e859b01c2 0x1e0c3cf883f0022)) (q (w 0x20c453e87d11802 0x22141178231046e 0x11c45ca887b110e 0xc8433185731752) (w 0x26ec4b580b113fe 0x13c3bc80290012 0x33c38e801f004e 0xabc025801b0ee6))))) (q (q (q (w 0x1df4007800b090e 0x257c0b940098006 0x2541c181d703f6 0x941c780e301fe) (w 0x1dcc00d80070386 0x240a0833d055e 0x1c00780030efa 0x34046400380fa)) (q (w 0x2e05e80068013 0x3600380c50095 0x1a007c0c7000d 0x42400340118306) (w 0x27c0068434800f 0x56001800b0172 0x2aa400c85d10021 0x1a421a8777062a))) (q (w 0x240378007001e 0x34002800100fe 0x2c009801f01be 0x150006) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h84 h96 h110 h120 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z4146,Z777,Z777⟩,Z1554,(R u57 Z2493 57)⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,(R u84 Z999 84),Z1820,(R u37 Z2714 37)⟩,⟨⟨Z460,(R Z3965 u96 96),Z460,Z460⟩,(R u71 Z1169 71),(R u120 Z2057 120),(R u57 Z2925 57)⟩,⟨⟨Z602,Z4060,Z602,Z602⟩,Z1389,Z2251,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z845 65),(R Z1603 u96 96),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3904,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1022 84),Z1859,Z2773⟩,⟨⟨Z484,(R Z4002 u96 96),Z484,Z484⟩,(R u57 Z1239 57),Z2126,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z651 u69 69),Z4080,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1470,(R u37 Z2291 37),Z3352⟩⟩,⟨⟨⟨Z87,Z3753,Z87,Z87⟩,(R Z887 u20 20),Z1724,Z2610⟩,⟨⟨(R u71 Z365 71),Z3924,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1077,(R u101 Z1898 101),Z2799⟩,⟨⟨Z522,Z4021,Z522,Z522⟩,(R u121 Z1280 121),Z2191,(R u57 Z3124 57)⟩,⟨⟨(R Z702 u110 110),Z4102,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1501,Z2353,Z3434⟩⟩,⟨⟨⟨Z180,Z3792,Z180,Z180⟩,Z917,Z1757,Z2650⟩,⟨⟨Z436,(R Z3945 u96 96),Z436,Z436⟩,Z1123,(R u37 (R u7 Z1973 7) 37),(R u120 Z2891 120)⟩,⟨⟨(R Z571 u28 28),Z4041,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1337 u122 122),Z2228,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4122,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1520,Z2432,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,Z4152,Z795,Z795⟩,Z1564,(R u57 Z2506 57)⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,(R u84 Z1003 84),Z1839,(R u101 Z2736 101)⟩,⟨⟨Z469,Z3969,Z469,Z469⟩,(R u71 Z1175 71),(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z626,(R Z4066 u96 96),Z626,Z626⟩,Z1393,Z2258,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z853 65),(R u64 Z1622 64),Z2573⟩,⟨⟨(R u71 Z332 71),Z3908,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1032,Z1869,(R u120 Z2781 120)⟩,⟨⟨Z490,Z4006,Z490,Z490⟩,(R u57 Z1248 57),(R Z2141 u58 58),(R u121 Z3036 121)⟩,⟨⟨Z675,Z4086,Z675,Z675⟩,Z1475,(R (R Z2325 u110 110) u125 125),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z895,Z1729,Z2632⟩,⟨⟨(R u71 Z369 71),Z3928,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1089,(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨⟨Z529,Z4025,Z529,Z529⟩,(R (R Z1311 u28 28) u58 58),Z2203,(R u64 Z3174 64)⟩,⟨⟨(R u7 Z713 7),Z4106,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1505,Z2406,Z3445⟩⟩,⟨⟨⟨Z185,Z3820,Z185,Z185⟩,(R Z940 u20 20),Z1761,Z2676⟩,⟨⟨Z444,Z3949,Z444,Z444⟩,Z1128,(R u101 (R u71 Z1999 71) 101),(R u120 Z2898 120)⟩,⟨⟨Z576,Z4045,Z576,Z576⟩,Z1341,Z2232,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z749 71),Z4130,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1534,Z2457,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z805 u96 96),Z4160,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1590,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1008 84),Z1844,(R Z2748 u125 125)⟩,⟨⟨Z476,Z3973,Z476,Z476⟩,(R u84 Z1209 84),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨Z632,(R Z4070 u96 96),Z632,Z632⟩,(R u84 Z1434 84),Z2267,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,Z869,(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3915,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u37 Z1880 37),(R u120 Z2790 120)⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,(R u121 Z1265 121),(R (R Z2164 u110 110) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z681,Z4090,Z681,Z681⟩,Z1487,Z2336,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z903 84),Z1749,Z2641⟩,⟨⟨(R u1 Z389 1),Z3936,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1098,(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨⟨Z540,Z4029,Z540,Z540⟩,Z1315,Z2219,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4112,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1512,Z2412,Z3465⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,(R u84 Z948 84),Z1773,(R u84 Z2683 84)⟩,⟨⟨Z451,Z3954,Z451,Z451⟩,(R u7 Z1146 7),Z2048,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z587,Z4052,Z587,Z587⟩,(R Z1364 u28 28),Z2236,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z761,Z4134,Z761,Z761⟩,Z1544,(R (R Z2482 u110 110) u128 128),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z814 1),Z1595,Z2541⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3897,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1018 84),Z1851,Z2762⟩,⟨⟨Z480,Z3979,Z480,Z480⟩,(R u120 (R u84 Z1221 84) 120),(R u121 Z2106 121),Z2999⟩,⟨⟨Z644,(R Z4074 u96 96),Z644,Z644⟩,Z1461,(R Z2274 u124 124),Z3338⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z361 71),Z3920,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1072 u69 69),(R u101 Z1891 101),(R u120 Z2794 120)⟩,⟨⟨Z509,Z4016,Z509,Z509⟩,(R u121 Z1274 121),(R (R Z2169 u110 110) u122 122),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z690,Z4094,Z690,Z690⟩,(R Z1497 u125 125),Z2344,Z3417⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3783,(R Z162 u20 20),(R Z162 u20 20)⟩,Z907,Z1753,Z2645⟩,⟨⟨(R u65 Z421 65),Z3941,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,(R u101 Z1941 101),Z2858⟩,⟨⟨Z548,Z4037,Z548,Z548⟩,Z1326,Z2223,Z3211⟩,⟨⟨(R u71 Z733 71),Z4116,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1516,Z2420,Z3500⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3854,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,Z1813,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z455,Z3961,Z455,Z455⟩,(R u71 Z1161 71),(R u120 Z2053 120),(R u57 Z2921 57)⟩,⟨⟨Z596,Z4056,Z596,Z596⟩,Z1379,(R u60 Z2240 60),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z771,Z4140,Z771,Z771⟩,(R Z1548 u96 96),(R Z2486 u128 128),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z785,Z4147,Z785,Z785⟩,Z1555,(R u57 Z2497 57)⟩,⟨⟨Z288,Z3862,Z288,Z288⟩,(R u84 Z1000 84),Z1822,(R u37 Z2716 37)⟩,⟨⟨Z462,Z3966,Z462,Z462⟩,(R u71 Z1171 71),Z2059,(R u57 Z2926 57)⟩,⟨⟨Z605,Z4063,Z605,Z605⟩,Z1390,Z2253,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z847 65),(R Z1604 u96 96),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3905,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,Z1865,(R Z2776 u56 56)⟩,⟨⟨Z485,Z4003,Z485,Z485⟩,(R u57 Z1242 57),Z2135,(R u57 Z3013 57)⟩,⟨⟨Z652,Z4081,Z652,Z652⟩,Z1471,(R u101 Z2313 101),Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z891 84),Z1726,Z2615⟩,⟨⟨(R u71 Z366 71),Z3925,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1080,(R u101 Z1899 101),Z2804⟩,⟨⟨Z523,Z4022,Z523,Z523⟩,Z1282,Z2193,Z3158⟩,⟨⟨(R Z703 u110 110),Z4103,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1502,Z2382,Z3437⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3810,(R u84 Z181 84),(R u84 Z181 84)⟩,Z932,Z1758,(R u60 Z2655 60)⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,Z1124,(R u37 (R u7 Z1974 7) 37),(R u120 Z2892 120)⟩,⟨⟨(R Z572 u28 28),Z4042,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1338 u122 122),(R u60 Z2229 60),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4123,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1531,Z2434,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,Z4153,Z797,Z797⟩,Z1565,(R u121 Z2516 121)⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,(R u84 Z1004 84),Z1840,(R u101 Z2738 101)⟩,⟨⟨Z470,Z3970,Z470,Z470⟩,Z1182,(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨⟨Z628,(R Z4067 u96 96),Z628,Z628⟩,(R u84 Z1422 84),Z2260,Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z856 65),(R Z1627 u28 28),Z2577⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3909 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1050,Z1870,(R u120 Z2783 120)⟩,⟨⟨Z491,Z4007,Z491,Z491⟩,(R u57 Z1250 57),(R Z2143 u58 58),(R u121 Z3037 121)⟩,⟨⟨Z676,Z4087,Z676,Z676⟩,Z1476,Z2330,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z899,Z1732,Z2637⟩,⟨⟨(R u71 Z370 71),Z3929,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1094,(R u37 Z1910 37),(R u120 Z2834 120)⟩,⟨⟨Z531,Z4026,Z531,Z531⟩,(R (R Z1312 u28 28) u58 58),Z2205,Z3178⟩,⟨⟨(R u7 Z714 7),Z4107,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1506,Z2408,Z3446⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3823,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z944 84),Z1762,(R u84 Z2677 84)⟩,⟨⟨Z446,Z3951,Z446,Z446⟩,Z1129,(R u101 (R u71 Z2000 71) 101),(R u120 Z2901 120)⟩,⟨⟨Z578,Z4048,Z578,Z578⟩,Z1355,(R u60 Z2233 60),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u71 Z751 71),Z4131,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1535,Z2466,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z808 u96 96),Z4161,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1591,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1011 84),Z1845,Z2753⟩,⟨⟨Z477,Z3974,Z477,Z477⟩,(R u120 Z1212 120),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z635,(R Z4071 u96 96),Z635,Z635⟩,(R (R Z1443 u96 96) u124 124),(R Z2270 u124 124),Z3331⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,Z871,(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3916,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120)⟩,⟨⟨Z499,Z4011,Z499,Z499⟩,(R u121 Z1268 121),(R (R Z2166 u110 110) u122 122),(R u121 Z3041 121)⟩,⟨⟨Z683,Z4091,Z683,Z683⟩,Z1490,Z2340,Z3390⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,(R u84 Z904 84),Z1750,Z2642⟩,⟨⟨(R u1 Z392 1),Z3937,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1100,(R u101 Z1934 101),(R u120 Z2841 120)⟩,⟨⟨Z541,Z4032,Z541,Z541⟩,Z1319,Z2220,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4113,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1513,Z2414,Z3483⟩⟩,⟨⟨⟨Z261,Z3833,Z261,Z261⟩,(R u84 Z950 84),Z1788,(R u120 Z2685 120)⟩,⟨⟨Z452,Z3955,Z452,Z452⟩,(R u7 Z1148 7),(R u120 Z2049 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z593,Z4053,Z593,Z593⟩,(R Z1365 u28 28),(R u60 Z2237 60),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z764,Z4135,Z764,Z764⟩,Z1545,(R Z2483 u110 110),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z830 1),Z1597,Z2544⟩,⟨⟨(R u71 Z319 71),Z3898,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1019 84),Z1853,Z2770⟩,⟨⟨Z481,Z3999,Z481,Z481⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z646 u69 69),(R Z4077 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1463,Z2276,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,(R u101 (R u65 Z1704 65) 101),Z2594⟩,⟨⟨(R u71 Z362 71),Z3921,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1073 u69 69),(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R u121 Z1276 121),Z2170,(R u57 Z3112 57)⟩,⟨⟨Z699,Z4099,Z699,Z699⟩,(R Z1498 u125 125),Z2346,Z3424⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,Z908,Z1754,Z2646⟩,⟨⟨(R u65 Z422 65),Z3942,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1113,(R Z1957 u110 110),(R u120 Z2886 120)⟩,⟨⟨Z551,Z4038,Z551,Z551⟩,Z1328,Z2225,(R u64 Z3214 64)⟩,⟨⟨(R u71 Z736 71),Z4118,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1517,Z2424,Z3505⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3858,(R Z270 u5 5),(R Z270 u5 5)⟩,Z961,Z1814,Z2700⟩,⟨⟨Z456,Z3962,Z456,Z456⟩,(R u71 Z1163 71),(R u120 Z2054 120),(R u57 Z2922 57)⟩,⟨⟨Z597,Z4057,Z597,Z597⟩,Z1381,(R u60 Z2242 60),(R u64 Z3280 64)⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,(R Z1550 u96 96),(R (R Z2487 u110 110) u128 128),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,Z4148,Z788,Z788⟩,Z1558,(R u57 Z2499 57)⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,(R u84 Z1001 84),Z1828,(R u101 Z2729 101)⟩,⟨⟨Z465,Z3967,Z465,Z465⟩,(R u71 Z1172 71),Z2064,(R u57 Z2927 57)⟩,⟨⟨Z609,Z4064,Z609,Z609⟩,Z1391,Z2254,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),(R u64 Z1610 64),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z330 71),Z3906,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,Z1867,(R Z2777 u56 56)⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,(R u57 Z1244 57),(R Z2138 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z670,Z4083,Z670,Z670⟩,Z1472,(R u101 Z2317 101),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z892 84),Z1727,Z2616⟩,⟨⟨(R u71 Z367 71),Z3926,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1083,(R u101 Z1901 101),Z2806⟩,⟨⟨Z525,Z4023,Z525,Z525⟩,Z1288,Z2194,(R u64 Z3160 64)⟩,⟨⟨(R Z704 u110 110),Z4104,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1503,Z2395,Z3439⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3813,(R u84 Z183 84),(R u84 Z183 84)⟩,Z935,Z1759,(R u60 Z2661 60)⟩,⟨⟨Z441,Z3947,Z441,Z441⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u120 Z2895 120)⟩,⟨⟨Z573,Z4043,Z573,Z573⟩,(R Z1339 u122 122),Z2230,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4128,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1532,Z2435,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,Z4156,Z799,Z799⟩,Z1566,(R u121 Z2519 121)⟩,⟨⟨(R Z296 u69 69),Z3874,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1005 84),Z1842,(R u101 Z2742 101)⟩,⟨⟨Z472,Z3971,Z472,Z472⟩,Z1184,(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨Z629,(R Z4068 u96 96),Z629,Z629⟩,Z1423,Z2262,Z3325⟩⟩,⟨⟨⟨Z61,Z3713,Z61,Z61⟩,Z859,(R u37 (R u1 Z1666 1) 37),Z2583⟩,⟨⟨Z334,(R Z3910 u96 96),Z334,Z334⟩,Z1051,(R u37 Z1873 37),Z2786⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R u57 Z1251 57),Z2145,(R u121 Z3038 121)⟩,⟨⟨Z678,Z4088,Z678,Z678⟩,Z1479,Z2333,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z901 84),Z1734,Z2639⟩,⟨⟨Z386,Z3930,Z386,Z386⟩,Z1095,(R u37 Z1911 37),(R u120 Z2836 120)⟩,⟨⟨Z535,Z4027,Z535,Z535⟩,(R Z1313 u58 58),Z2217,(R Z3183 u58 58)⟩,⟨⟨(R u7 Z716 7),Z4108,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1507,Z2409,Z3452⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3824,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z945 84),Z1763,(R u120 Z2679 120)⟩,⟨⟨Z447,Z3952,Z447,Z447⟩,(R u7 Z1135 7),Z2011,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z581,Z4049,Z581,Z581⟩,(R Z1362 u28 28),Z2234,(R u64 Z3267 64)⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,Z1536,Z2468,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z809 u96 96),Z4167,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1592,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z315 7),Z3895,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1012 84),Z1846,Z2758⟩,⟨⟨Z478,Z3975,Z478,Z478⟩,(R u120 (R u84 Z1215 84) 120),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z638,(R Z4072 u96 96),Z638,Z638⟩,Z1447,(R Z2272 u124 124),Z3333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,Z873,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3917,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1062,(R u101 Z1889 101),(R u120 Z2792 120)⟩,⟨⟨Z500,Z4012,Z500,Z500⟩,(R u121 Z1270 121),(R Z2167 u122 122),(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z684,Z4092,Z684,Z684⟩,(R Z1495 u125 125),Z2341,Z3412⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,(R u84 Z905 84),Z1751,Z2643⟩,⟨⟨(R u65 Z415 65),Z3938,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1101,(R u101 Z1937 101),Z2843⟩,⟨⟨Z545,Z4033,Z545,Z545⟩,Z1320,Z2221,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z725 7),Z4114,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1514,Z2415,Z3488⟩⟩,⟨⟨⟨Z264,Z3835,Z264,Z264⟩,(R u84 Z952 84),Z1791,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z453,Z3958,Z453,Z453⟩,(R u7 Z1149 7),(R u120 Z2051 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z594,Z4054,Z594,Z594⟩,(R Z1366 u28 28),Z2238,(R u64 Z3274 64)⟩,⟨⟨Z769,Z4138,Z769,Z769⟩,Z1546,(R (R Z2484 u110 110) u128 128),Z3579⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,Z833,Z1598,Z2548⟩,⟨⟨(R u71 Z320 71),Z3901,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1020 84),Z1855,Z2771⟩,⟨⟨Z482,Z4000,Z482,Z482⟩,(R u120 (R u84 Z1227 84) 120),Z2112,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z647 u69 69),(R Z4078 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1468,(R u37 Z2278 37),Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,Z1712,Z2597⟩,⟨⟨(R u71 Z363 71),Z3922,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1075 u69 69),(R u101 Z1895 101),Z2796⟩,⟨⟨Z515,Z4018,Z515,Z515⟩,(R u121 Z1277 121),Z2183,(R u57 Z3118 57)⟩,⟨⟨(R Z700 u110 110),Z4100,(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1499 u125 125),Z2347,Z3432⟩⟩,⟨⟨⟨Z178,Z3786,Z178,Z178⟩,Z910,Z1755,Z2647⟩,⟨⟨(R u65 Z424 65),Z3943,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1120,(R u37 (R u7 Z1962 7) 37),(R u120 Z2888 120)⟩,⟨⟨(R Z569 u28 28),Z4039,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1331,(R u60 Z2226 60),Z3255⟩,⟨⟨(R u71 Z739 71),Z4120,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1518,Z2427,Z3531⟩⟩,⟨⟨⟨Z284,Z3859,Z284,Z284⟩,Z969,Z1817,(R u37 Z2703 37)⟩,⟨⟨Z458,Z3963,Z458,Z458⟩,(R u71 Z1165 71),Z2055,(R u57 Z2923 57)⟩,⟨⟨Z598,Z4058,Z598,Z598⟩,Z1384,(R u60 Z2243 60),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z773,Z4142,Z773,Z773⟩,(R Z1552 u96 96),Z2488,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z791,Z4151,Z791,Z791⟩,Z1559,(R u57 Z2503 57)⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,(R u84 Z1002 84),Z1834,(R u101 Z2732 101)⟩,⟨⟨Z467,Z3968,Z467,Z467⟩,(R u71 Z1174 71),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),(R Z4065 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1392,Z2256,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z851 65),(R u64 Z1616 64),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z331 71),Z3907,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1028,Z1868,(R u120 Z2780 120)⟩,⟨⟨Z487,Z4005,Z487,Z487⟩,(R u57 Z1245 57),(R Z2140 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z673,Z4085,Z673,Z673⟩,Z1474,(R u101 Z2320 101),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z894 84),Z1728,Z2618⟩,⟨⟨(R u71 Z368 71),Z3927,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1088,(R u101 (R Z1904 u69 69) 101),(R Z2830 u56 56)⟩,⟨⟨Z526,Z4024,Z526,Z526⟩,(R (R Z1310 u28 28) u58 58),Z2195,(R u64 Z3173 64)⟩,⟨⟨Z705,Z4105,Z705,Z705⟩,Z1504,Z2404,Z3443⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3818,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z938 u20 20),Z1760,(R u120 Z2674 120)⟩,⟨⟨Z443,Z3948,Z443,Z443⟩,Z1127,(R u101 (R u71 Z1997 71) 101),(R u120 Z2897 120)⟩,⟨⟨Z574,Z4044,Z574,Z574⟩,(R Z1340 u122 122),(R u60 Z2231 60),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4129,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1533,Z2439,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z802,Z4157,Z802,Z802⟩,Z1577,(R u121 Z2523 121)⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1007 84),Z1843,(R u101 Z2745 101)⟩,⟨⟨Z473,Z3972,Z473,Z473⟩,Z1196,(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨Z631,(R Z4069 u96 96),Z631,Z631⟩,(R u84 Z1428 84),Z2264,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,(R u37 (R u1 Z1672 1) 37),Z2586⟩,⟨⟨(R u7 Z335 7),Z3914,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1054,(R u37 Z1879 37),Z2788⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R u57 Z1253 57),Z2158,(R u121 Z3039 121)⟩,⟨⟨Z679,Z4089,Z679,Z679⟩,Z1485,Z2335,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z902 84),Z1735,Z2640⟩,⟨⟨Z387,Z3935,Z387,Z387⟩,Z1097,(R u37 Z1913 37),(R u120 Z2837 120)⟩,⟨⟨Z538,Z4028,Z538,Z538⟩,(R (R Z1314 u28 28) u58 58),Z2218,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4109,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1511,Z2411,Z3458⟩⟩,⟨⟨⟨Z189,Z3825,Z189,Z189⟩,(R u84 Z947 84),Z1765,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z450,Z3953,Z450,Z450⟩,(R u7 Z1141 7),(R Z2035 u56 56),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z584,(R Z4050 u96 96),Z584,Z584⟩,(R Z1363 u28 28),(R u60 Z2235 60),(R u64 Z3268 64)⟩,⟨⟨Z759,Z4133,Z759,Z759⟩,Z1543,Z2479,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,Z1594,Z2537⟩,⟨⟨(R u7 Z316 7),Z3896,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1017 84),Z1849,Z2760⟩,⟨⟨Z479,Z3978,Z479,Z479⟩,(R u84 Z1220 84),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z641,(R Z4073 u96 96),Z641,Z641⟩,Z1459,(R Z2273 u124 124),Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3919,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1067,(R u101 Z1890 101),(R u120 Z2793 120)⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,(R u121 Z1271 121),(R (R Z2168 u110 110) u122 122),(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z686,Z4093,Z686,Z686⟩,(R Z1496 u125 125),Z2342,Z3413⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,(R u84 Z906 84),Z1752,Z2644⟩,⟨⟨(R u65 Z418 65),Z3939,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1102,(R u101 Z1938 101),Z2850⟩,⟨⟨Z546,(R Z4035 u96 96),Z546,Z546⟩,Z1325,Z2222,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z728,Z4115,Z728,Z728⟩,Z1515,Z2418,Z3495⟩⟩,⟨⟨⟨Z267,Z3841,Z267,Z267⟩,Z954,Z1799,(R u84 Z2689 84)⟩,⟨⟨Z454,Z3959,Z454,Z454⟩,(R u71 Z1158 71),Z2052,(R u57 Z2920 57)⟩,⟨⟨Z595,Z4055,Z595,Z595⟩,Z1378,(R u60 Z2239 60),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z770,Z4139,Z770,Z770⟩,(R Z1547 u96 96),(R (R Z2485 u110 110) u128 128),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z840 65),(R Z1600 u96 96),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z321 71),Z3902,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1021 84),Z1858,Z2772⟩,⟨⟨Z483,Z4001,Z483,Z483⟩,Z1235,Z2117,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z649 u69 69),Z4079,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1469,(R u37 Z2287 37),Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z885 u20 20),Z1723,Z2604⟩,⟨⟨(R u71 Z364 71),Z3923,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1076,(R u101 Z1896 101),Z2797⟩,⟨⟨Z520,(R Z4019 u96 96),Z520,Z520⟩,(R u121 Z1279 121),Z2188,(R u57 Z3123 57)⟩,⟨⟨(R Z701 u110 110),Z4101,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1500,Z2348,Z3433⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3789,(R u84 Z179 84),(R u84 Z179 84)⟩,Z915,Z1756,(R u60 Z2649 60)⟩,⟨⟨(R u65 Z430 65),Z3944,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1121,(R u37 (R u7 Z1971 7) 37),(R u120 Z2889 120)⟩,⟨⟨(R Z570 u28 28),Z4040,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1336 u122 122),Z2227,Z3257⟩,⟨⟨(R u71 Z740 71),Z4121,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1519,Z2430,Z3534⟩⟩,⟨⟨⟨Z285,Z3860,Z285,Z285⟩,(R u84 Z997 84),Z1818,(R u37 Z2712 37)⟩,⟨⟨Z459,Z3964,Z459,Z459⟩,(R u71 Z1167 71),(R u120 Z2056 120),(R u57 Z2924 57)⟩,⟨⟨Z599,Z4059,Z599,Z599⟩,Z1388,Z2250,Z3317⟩,⟨⟨Z775,Z4145,Z775,Z775⟩,Z1553,(R u57 Z2490 57),Z3615⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
