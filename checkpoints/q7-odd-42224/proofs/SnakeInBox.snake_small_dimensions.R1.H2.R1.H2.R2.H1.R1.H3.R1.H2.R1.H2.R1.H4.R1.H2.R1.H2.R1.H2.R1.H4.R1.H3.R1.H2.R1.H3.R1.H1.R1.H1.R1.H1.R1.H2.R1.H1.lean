import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2462620 : Store4 := (node (node (node (node (node (lf 286739) (lf 1126004373065261226) (lf 1843297) (lf 3482023)) (node (lf 2080563219) (lf 15369609413) (lf 132506789388489) (lf 3375425)) (node (lf 270365) (lf 132505178579089) (lf 140203907735787) (lf 3506535)) (node (lf 90673421184014633310388236) (lf 14832853147) (lf 8255266875) (lf 90673421184014633310388236))) (node (node (lf 1155085) (lf 12685107373) (lf 9445746396616225063072) (lf 3277077)) (node (lf 32437673631771) (lf 1477224663142154248) (lf 16040943787) (lf 3457353)) (node (lf 2885984291) (lf 1744981) (lf 132507192107241) (lf 3539313)) (node (lf 7449468971) (lf 53332555767837) (lf 1711436585126035516) (lf 7449468971))) (node (node (lf 1433759) (lf 8523341855) (lf 1603336999258325028) (lf 3440925)) (node (lf 85837127663781805736280076) (lf 7315529805) (lf 59930162339885) (lf 3473749)) (node (lf 6912598055) (lf 52232641470487) (lf 1007715) (lf 3408255)) (node (lf 401455) (lf 123709890928845) (lf 14093884496544365527102) (lf 401455))) (node (node (lf 14027202705) (lf 175926021586976) (lf 13208400238163494748198) (lf 3375405)) (node (lf 6375858207) (lf 1712209) (lf 130307497500845) (lf 3342687)) (node (lf 58827831877675) (lf 9076798002144061472918) (lf 8523800663) (lf 131955623329876)) (node (lf 3959840803) (lf 69825498701855) (lf 141304358904033) (lf 3959840803)))) (node (node (node (lf 1613961) (lf 1548349) (lf 1585320401457250336) (lf 3195149)) (node (lf 1252047977422446610) (lf 179226167279687) (lf 131957033566408) (lf 3506497)) (node (lf 6509830173) (lf 132506252353681) (lf 140203773485231) (lf 3506539)) (node (lf 103915728511117) (lf 14698569883) (lf 16980599003) (lf 103915728511117))) (node (node (lf 1207006484530069517) (lf 139100906021037) (lf 6778806307) (lf 3326231)) (node (lf 10404369013426501148690) (lf 8560262142083443769540) (lf 68727060930667) (lf 3195211)) (node (lf 3422904355) (lf 1531274456545771588) (lf 141303419314385) (lf 3449251)) (node (lf 91277957943850287122169894) (lf 68725718556749) (lf 141304224653501) (lf 91277957943850287122169894))) (node (node (lf 5435957261) (lf 12819325087) (lf 130307497681093) (lf 3227943)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 132507057873069) (lf 3408215)) (node (lf 2617548809) (lf 12618104422856248672326) (lf 811059) (lf 117658213859356)) (node (lf 7583703085) (lf 123709890863261) (lf 140204578824415) (lf 7583703085))) (node (node (lf 3422740499) (lf 55531042054213) (lf 131407277777063) (lf 3522861)) (node (lf 14966595743) (lf 53331750395921) (lf 1957999) (lf 3473761)) (node (lf 10994736881380318601250) (lf 123709622509769) (lf 2089207) (lf 1835104)) (node (lf 12684927125) (lf 12913288357932669026334) (lf 141304157569248) (lf 12684927125)))) (node (node (node (lf 1613989) (lf 33539064438813) (lf 123710025179345) (lf 3211535)) (node (lf 2214780937) (lf 14362935495) (lf 7449960547) (lf 3227973)) (node (lf 6509830161) (lf 6107603027) (lf 1974385) (lf 3309935)) (node (lf 8707709974640019669132) (lf 53332555817045) (lf 17114816699) (lf 8707709974640019669132))) (node (node (lf 112710479126669) (lf 16980091037) (lf 15504023779) (lf 3473689)) (node (lf 119857371906203) (lf 8560262142083443769480) (lf 68726792478765) (lf 3342667)) (node (lf 6778298403) (lf 119311307530437) (lf 8892402629997261095088) (lf 3391869)) (node (lf 11745452199) (lf 105180088500219139439820828) (lf 1139548160517701820) (lf 11745452199))) (node (node (lf 5436088337) (lf 17114325151) (lf 1062977070778040484) (lf 3408169)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 139104396091621) (lf 3359067)) (node (lf 162730942447652) (lf 12618104422856248573974) (lf 2023651) (lf 125355869110316)) (node (lf 7583703057) (lf 139103053717661) (lf 9445881521099734106334) (lf 7583703057))) (node (node (lf 5704425491) (lf 117111747322053) (lf 9076870068535266394278) (lf 3359035)) (node (lf 14966579351) (lf 62128917192721) (lf 62129856897071) (lf 3375461)) (node (lf 128654538801323) (lf 123159866687688) (lf 2056315) (lf 2064508)) (node (lf 12819161239) (lf 140202833862871) (lf 3227907) (lf 12819161239)))) (node (node (node (lf 4899086345) (lf 8389107757) (lf 8302034753247350751392) (lf 3326223)) (node (lf 153933104447496) (lf 44535120453701) (lf 15906726115) (lf 3342663)) (node (lf 123156108132508) (lf 14430150867) (lf 13577312605488510795824) (lf 3441009)) (node (lf 3288719399) (lf 51133398294557) (lf 1711436586065690716) (lf 3288719399))) (node (node (lf 385041) (lf 4228341807) (lf 1876069) (lf 3244315)) (node (lf 51129237020685) (lf 15705260236) (lf 68727060930637) (lf 3342673)) (node (lf 15369347237) (lf 972894631594852500) (lf 1007735) (lf 3506557)) (node (lf 16040452263) (lf 123709890977949) (lf 69826438225983) (lf 16040452263))) (node (node (lf 11879456909) (lf 1441185969645944864) (lf 1892455) (lf 3522857)) (node (lf 2080595991) (lf 15906611405) (lf 139104396091565) (lf 3211615)) (node (lf 1400875) (lf 9076798002144061571270) (lf 1859795) (lf 1523770)) (node (lf 97318457409680) (lf 53332690034775) (lf 9445881518900173848766) (lf 97318457409680))) (node (node (lf 14295474325) (lf 14295834821) (lf 9076870067985174806694) (lf 3326269)) (node (lf 2214846493) (lf 123709085556937) (lf 69826438291503) (lf 3506533)) (node (lf 33538393350181) (lf 104576584825608357357961242) (lf 8389615675) (lf 33538393350181)) (node (lf 94905178124558541550665754) (lf 140202699579551) (lf 3293443) (lf 94905178124558541550665754))))) (node (node (node (node (lf 17314365458) (lf 1126004373065261210) (lf 53332690051153) (lf 3514795)) (node (lf 5838659603) (lf 15369674949) (lf 131957033582820) (lf 3408193)) (node (lf 6509830173) (lf 132506252353737) (lf 140203907735783) (lf 3539303)) (node (lf 90673421238059478307651596) (lf 14967070931) (lf 8255135803) (lf 90673421238059478307651596))) (node (node (lf 24740957921293) (lf 12685107357) (lf 1859683) (lf 3211543)) (node (lf 32437539397651) (lf 1477224663142137864) (lf 9224444023324234498218) (lf 3490121)) (node (lf 3422855203) (lf 51132995624981) (lf 141303419363565) (lf 3359091)) (node (lf 4228243495) (lf 68725987057741) (lf 141304224768237) (lf 4228243495))) (node (node (lf 11678236816) (lf 69823216705583) (lf 13134568224772871192612) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 5436448781) (lf 68726792233005) (lf 3490133)) (node (lf 1324114368627269666) (lf 47834326425623) (lf 1007699) (lf 3441023)) (node (lf 7583703087) (lf 139103322218709) (lf 14093884494345342271550) (lf 7583703087))) (node (node (lf 7674638256168252833928) (lf 175925887369248) (lf 13208400242012120989734) (lf 3391789)) (node (lf 10805829787) (lf 53331750395977) (lf 139104127393965) (lf 3375457)) (node (lf 58827831894059) (lf 9076798001593970114710) (lf 7986798679) (lf 1736788)) (node (lf 3959840787) (lf 69825364451415) (lf 141304224686305) (lf 3959840787)))) (node (node (node (lf 1220749) (lf 4094124077) (lf 1585320401323032608) (lf 3244301)) (node (lf 14429708439) (lf 179227241021511) (lf 1925227) (lf 3522881)) (node (lf 270353) (lf 1008921229187940496) (lf 1080995317913796782) (lf 3539307)) (node (lf 8707709976289488486564) (lf 16846119067) (lf 16980598971) (lf 8707709976289488486564))) (node (node (lf 10537279629) (lf 139100906021021) (lf 7181492323) (lf 3375385)) (node (lf 102815008792731) (lf 7969930299079227113608) (lf 62129722712109) (lf 3244363)) (node (lf 87650737709102135901454371) (lf 1531274456545771540) (lf 141303419314353) (lf 3187075)) (node (lf 11879702695) (lf 51132995575837) (lf 1153060609606910172) (lf 11879702695))) (node (node (lf 2214731785) (lf 17114325179) (lf 130307497681061) (lf 3309863)) (node (lf 8117414157133615939732) (lf 7315496973) (lf 139104127639781) (lf 3424599)) (node (lf 3288653833) (lf 12617996332616565440534) (lf 679987) (lf 125354795368476)) (node (lf 7583703085) (lf 139103322218653) (lf 140204578824383) (lf 7583703085))) (node (node (lf 82814444134824463330082835) (lf 55531042086981) (lf 131407143526567) (lf 3359023)) (node (lf 10671579287) (lf 62128917192777) (lf 62129856929895) (lf 3490145)) (node (lf 102816082665643) (lf 123709622493385) (lf 16577781975) (lf 1867876)) (node (lf 12617810068) (lf 12913288357382577635358) (lf 3162371) (lf 12617810068)))) (node (node (node (lf 882795696851353736) (lf 68723570860077) (lf 141302345441489) (lf 3244303)) (node (lf 2214764553) (lf 15436677319) (lf 7449960491) (lf 3162439)) (node (lf 123705863954589) (lf 5704933395) (lf 62129856946257) (lf 3342703)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 16846250171) (lf 8707709976289488437388))) (node (node (lf 11611119757) (lf 139100905906333) (lf 15772459235) (lf 3490073)) (node (lf 119859250970779) (lf 876621) (lf 68727060930661) (lf 3178833)) (node (lf 6778363941) (lf 119311307415701) (lf 9445818464107209818288) (lf 3416479)) (node (lf 12819226795) (lf 105181121531399715726917660) (lf 1153060608667254972) (lf 12819226795))) (node (node (lf 5436219409) (lf 4228358193) (lf 1044961022799544484) (lf 3424553)) (node (lf 1302559) (lf 14832738501) (lf 132507057823949) (lf 3391835)) (node (lf 162730271342600) (lf 119311441748119) (lf 2023635) (lf 1409068)) (node (lf 7583703057) (lf 139103053652125) (lf 9445881521099734106302) (lf 7583703057))) (node (node (lf 5704491029) (lf 125907840344261) (lf 8781695141208057757862) (lf 3391803)) (node (lf 14966841503) (lf 12396644407632368042000) (lf 69826572574767) (lf 3391845)) (node (lf 128655344124075) (lf 123159866671304) (lf 8523849851) (lf 2080894)) (node (lf 135252682260630) (lf 140202833862815) (lf 3252619) (lf 135252682260630)))) (node (node (node (lf 598025) (lf 8389107741) (lf 9445746397716005191840) (lf 3490065)) (node (lf 153933775552520) (lf 44535120437257) (lf 16846266603) (lf 3375433)) (node (lf 123156108132496) (lf 14698586323) (lf 13577312605488510795824) (lf 3457393)) (node (lf 4228259887) (lf 68725718605853) (lf 1711436586065690684) (lf 4228259887))) (node (node (lf 148437157003280) (lf 4228341791) (lf 59930162274341) (lf 3277083)) (node (lf 85835946946058649289785356) (lf 1679437) (lf 68727060930605) (lf 3375445)) (node (lf 1876133) (lf 990909030104334484) (lf 974947) (lf 3539325)) (node (lf 16040583343) (lf 139103053766869) (lf 14093884496544902529118) (lf 16040583343))) (node (node (lf 10805715081) (lf 175926021685296) (lf 61029808136231) (lf 3162411)) (node (lf 4228112411) (lf 14832738445) (lf 132507057627309) (lf 3244383)) (node (lf 25841543503907) (lf 8191327264458147414166) (lf 137455464104146) (lf 138550948364346)) (node (lf 131953275027628) (lf 69825498701915) (lf 9408965512754617893054) (lf 131953275027628))) (node (node (lf 14295474325) (lf 15369576645) (lf 132506789404901) (lf 3277119)) (node (lf 270367) (lf 132505178579145) (lf 13503521126143666995246) (lf 3539301)) (node (lf 59926672416781) (lf 14967087323) (lf 8523833451) (lf 59926672416781)) (node (lf 94905178124558541550600218) (lf 1008928926708973726) (lf 3326211) (lf 94905178124558541550600218))))) (node (node (node (node (lf 1220745) (lf 1126003273486385306) (lf 1585320401457348688) (lf 3547567)) (node (lf 5838725143) (lf 1630279) (lf 128108541542600) (lf 3440961)) (node (lf 2214830097) (lf 123709085524113) (lf 140203907735727) (lf 3359083)) (node (lf 90673421238059478307602444) (lf 16846151899) (lf 17114833147) (lf 90673421238059478307602444))) (node (node (lf 42334217805837) (lf 16980091067) (lf 6913040483) (lf 3227927)) (node (lf 50031738724379) (lf 119311039013063) (lf 1941613) (lf 3539273)) (node (lf 2886000675) (lf 46734814781461) (lf 132507192107217) (lf 3391859)) (node (lf 7449468967) (lf 53332555702301) (lf 139105067180221) (lf 7449468967))) (node (node (lf 1187857) (lf 11732696719070832476190) (lf 1603340847750348836) (lf 3359011)) (node (lf 121506840682651) (lf 6241755205) (lf 132507057873125) (lf 3539285)) (node (lf 15503581351) (lf 52232641372183) (lf 1007667) (lf 3506559)) (node (lf 401453) (lf 123709890928797) (lf 115457101795695841518534718) (lf 401453))) (node (node (lf 1543675923) (lf 1613893) (lf 108203214782563297027211302) (lf 3440941)) (node (lf 10805829783) (lf 62127843418185) (lf 8855504637150434525356) (lf 3408225)) (node (lf 58827831861283) (lf 123709622509781) (lf 17114783975) (lf 1753174)) (node (lf 1378133375235407890) (lf 69825364418591) (lf 141304291885280) (lf 1378133375235407890)))) (node (node (node (lf 1351821) (lf 4094124061) (lf 123710025212121) (lf 3326221)) (node (lf 14362591383) (lf 179227241136199) (lf 7449976939) (lf 3547567)) (node (lf 6509830161) (lf 1728595) (lf 1144046262788374702) (lf 3211631)) (node (lf 8707655931444491223180) (lf 9224371956933029675162) (lf 17114816747) (lf 8707655931444491223180))) (node (node (lf 11611021453) (lf 12684992669) (lf 6913024035) (lf 3408153)) (node (lf 120409073885339) (lf 8560226109437932765320) (lf 68726792478821) (lf 3260747)) (node (lf 1351717) (lf 1531270608053633044) (lf 9445818464107210014928) (lf 3219847)) (node (lf 12819243183) (lf 68725718556701) (lf 1153060609606910140) (lf 12819243183))) (node (node (lf 3288473609) (lf 140200551866543) (lf 130307766132933) (lf 3326247)) (node (lf 8117414157133615939724) (lf 14027432133) (lf 130307900350637) (lf 3490135)) (node (lf 3288637449) (lf 12618104422856248672278) (lf 13651140118577370775602) (lf 1277980)) (node (lf 401425) (lf 139103053717709) (lf 140204578693311) (lf 401425))) (node (node (lf 1220629) (lf 1459212463857270853) (lf 131407143297191) (lf 3457327)) (node (lf 12819095707) (lf 53331750363153) (lf 69826572574827) (lf 3514795)) (node (lf 129205167038635) (lf 123159866687700) (lf 2023655) (lf 1884262)) (node (lf 1564839) (lf 123710025195735) (lf 3187075) (lf 1564839)))) (node (node (node (lf 1122313) (lf 68723570860061) (lf 141302345375905) (lf 3260687)) (node (lf 1261025489326342152) (lf 15436792007) (lf 109412288176133265261609002) (lf 3211591)) (node (lf 123705863938193) (lf 6107619411) (lf 1657386792662171728) (lf 3375473)) (node (lf 1433647) (lf 53332555816989) (lf 16846119099) (lf 1433647))) (node (node (lf 112711552966797) (lf 1135011022429847708) (lf 15772475619) (lf 3522841)) (node (lf 1286173) (lf 181426532859980) (lf 62129722662989) (lf 3211601)) (node (lf 1417381) (lf 990910679573217476) (lf 9445818464106941382832) (lf 3441021)) (node (lf 16040452267) (lf 123709890978005) (lf 2089087) (lf 16040452267))) (node (node (lf 82209907429036952849055752) (lf 4228358177) (lf 1062975421309026468) (lf 3457321)) (node (lf 2214846487) (lf 15906480325) (lf 132507057823917) (lf 3490139)) (node (lf 162730942447624) (lf 122610110881943) (lf 2056419) (lf 117660227125306)) (node (lf 132503030849709) (lf 8265136760400524181660) (lf 9445881521099733975230) (lf 132503030849709))) (node (node (lf 1243039678521843730) (lf 13758963909) (lf 9076843046387410583718) (lf 3195197)) (node (lf 1318945) (lf 12396716465226405969936) (lf 69826438324327) (lf 3424613)) (node (lf 1417261) (lf 1794139) (lf 8389615723) (lf 1417261)) (node (lf 1531963) (lf 140202699612375) (lf 3260675) (lf 1531963)))) (node (node (node (lf 13490069641) (lf 68723570745373) (lf 9445746397716005126304) (lf 3391763)) (node (lf 153933775536136) (lf 1477224663142154308) (lf 15906726059) (lf 3408201)) (node (lf 123156108116112) (lf 14698602707) (lf 1657386792661942320) (lf 3482023)) (node (lf 7449485359) (lf 53332555767885) (lf 1711436586065559612) (lf 7449485359))) (node (node (lf 1302673) (lf 8523341883) (lf 1603340847750594628) (lf 3326235)) (node (lf 85837127537679366701088780) (lf 5436448837) (lf 68726792429645) (lf 3391829)) (node (lf 1368103) (lf 990910679573102740) (lf 974931) (lf 3359103)) (node (lf 1450033) (lf 121510733455517) (lf 14093884496544902529086) (lf 1450033))) (node (node (lf 11879587985) (lf 175926021685280) (lf 13208400242012121219142) (lf 3309867)) (node (lf 4228112407) (lf 15906480269) (lf 139104127590605) (lf 3277151)) (node (lf 32438747504683) (lf 9076798002144061571222) (lf 2023543) (lf 117661166649416)) (node (lf 131953275027600) (lf 69825498701911) (lf 141304359002353) (lf 131953275027600))) (node (node (lf 1745045) (lf 125908377247941) (lf 128108608659657) (lf 3326271)) (node (lf 6509830175) (lf 132506252353741) (lf 13503584177088541540398) (lf 3359079)) (node (lf 90671650296583557193433100) (lf 14832853203) (lf 8523833435) (lf 90671650296583557193433100)) (node (lf 94905178124557991190806554) (lf 1144037465621479582) (lf 3350935) (lf 94905178124557991190806554))))) (node (node (node (node (lf 1351817) (lf 1126004372998013082) (lf 1585320401457348640) (lf 3178765)) (node (lf 47830836371475) (lf 56630687899719) (lf 131957033582792) (lf 3473729)) (node (lf 53328528777233) (lf 132505178546321) (lf 140203773485287) (lf 3391851)) (node (lf 103915728511147) (lf 14967070875) (lf 16980599019) (lf 103915728511147))) (node (node (lf 1207006483456327693) (lf 103916399599773) (lf 7181475939) (lf 3277079)) (node (lf 10404368998033204142098) (lf 128107668906183) (lf 62129722712165) (lf 3162443)) (node (lf 3422871587) (lf 51132995510293) (lf 141303419363505) (lf 3252619)) (node (lf 7449600047) (lf 68725987057693) (lf 141304224653533) (lf 7449600047))) (node (node (lf 1140957193) (lf 12819325103) (lf 130307766132963) (lf 3211559)) (node (lf 121506572230805) (lf 5167947789) (lf 139104396091627) (lf 3359063)) (node (lf 15436464295) (lf 65427317907479) (lf 811091) (lf 3539327)) (node (lf 3288702993) (lf 139103322218701) (lf 141304358985967) (lf 3288702993))) (node (node (lf 1812127763) (lf 55530505183301) (lf 131407277777123) (lf 3457325)) (node (lf 12819112095) (lf 62128917192781) (lf 9298240007368015970476) (lf 3440993)) (node (lf 10994736874783114616866) (lf 119311441764553) (lf 17114783959) (lf 138552827412566)) (node (lf 1548437) (lf 12913153249393756520478) (lf 141304291786976) (lf 1548437)))) (node (node (node (lf 1613973) (lf 8389107771) (lf 141302345490653) (lf 3162383)) (node (lf 1543675913) (lf 127008023060679) (lf 7315742763) (lf 3178821)) (node (lf 794657) (lf 5839167571) (lf 1144045712696983726) (lf 3285391)) (node (lf 8707709976289488486540) (lf 1810525) (lf 17114816731) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 16980091053) (lf 7181459491) (lf 3424537)) (node (lf 102265185861787) (lf 8560262138234951729288) (lf 59930565189677) (lf 3293515)) (node (lf 3020202019) (lf 1531274456545656852) (lf 9445818464107210014896) (lf 3375485)) (node (lf 16040468655) (lf 68725718491165) (lf 1153060609606779068) (lf 16040468655))) (node (node (lf 5435957257) (lf 17114325167) (lf 1062977070778040516) (lf 3375401)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 139104127639725) (lf 3539287)) (node (lf 1333091880531165192) (lf 12618104419007622332438) (lf 2056439) (lf 109962706092076)) (node (lf 925745) (lf 121510330736797) (lf 140203773386943) (lf 925745))) (node (node (lf 1946329107) (lf 1459221259950293061) (lf 9076870068535266394310) (lf 3195187)) (node (lf 14966579355) (lf 62127843385361) (lf 69826572574823) (lf 3539297)) (node (lf 129205167055019) (lf 119311374647496) (lf 2023639) (lf 1966192)) (node (lf 1368215) (lf 140202833862875) (lf 3195139) (lf 1368215)))) (node (node (node (lf 139273) (lf 4094009373) (lf 9445746397716005191888) (lf 3293455)) (node (lf 153933775552532) (lf 1646665) (lf 16040960235) (lf 3227975)) (node (lf 88521290514576) (lf 5839151123) (lf 1657386792662171696) (lf 3408241)) (node (lf 3288719403) (lf 68725718605909) (lf 2072701) (lf 3288719403))) (node (node (lf 253969) (lf 1564735) (lf 128658297356515) (lf 3195163)) (node (lf 51129237069845) (lf 1925339) (lf 62129722662957) (lf 3244369)) (node (lf 15369347237) (lf 990910679573217428) (lf 9445818463007429755056) (lf 3473789)) (node (lf 12819226791) (lf 139103322218715) (lf 69826975096895) (lf 12819226791))) (node (node (lf 10805715085) (lf 4228259873) (lf 1062977070777794724) (lf 3506473)) (node (lf 4228128799) (lf 13758931085) (lf 139104396091597) (lf 3277149)) (node (lf 162730942431240) (lf 122609976533143) (lf 2056403) (lf 125356808634426)) (node (lf 132503030833297) (lf 1826911) (lf 9445881521099197104318) (lf 132503030833297))) (node (node (lf 1286293) (lf 125908377215173) (lf 9076870068535266164902) (lf 3277117)) (node (lf 2214846493) (lf 12396716473473078755344) (lf 69826438324271) (lf 3457381)) (node (lf 26941055131661) (lf 6376104027) (lf 8389615707) (lf 26941055131661)) (node (lf 94905178124558541550665770) (lf 140202699612319) (lf 3285391) (lf 94905178124558541550665770)))) (node (node (node (lf 13422952585) (lf 11658900734477227884572) (lf 9445746397715736690848) (lf 3490067)) (node (lf 1269787) (lf 1477220814650114056) (lf 16040943843) (lf 3424585)) (node (lf 2617548835) (lf 119861130461395) (lf 1657386792527724592) (lf 3506545)) (node (lf 4228243499) (lf 68725987057749) (lf 14020088513050138345532) (lf 4228243499))) (node (node (lf 1433745) (lf 8523341871) (lf 1603340847750594596) (lf 3391773)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 68726792429613) (lf 3424597)) (node (lf 6912532515) (lf 1761367) (lf 974899) (lf 3383707)) (node (lf 3288719405) (lf 139103053766813) (lf 14093884496544902398014) (lf 3288719405))) (node (node (lf 14027071633) (lf 1441185969645944864) (lf 13208400242012121219110) (lf 3326251)) (node (lf 6375596055) (lf 8707854109071898083468) (lf 139104127590573) (lf 3318163)) (node (lf 32438613270563) (lf 9076770979996205891734) (lf 8523800679) (lf 1638472)) (node (lf 131953275011216) (lf 53332690001951) (lf 141304359002337) (lf 131953275011216))) (node (node (lf 1237015) (lf 14295867589) (lf 132506789404873) (lf 3350935)) (node (lf 2214830097) (lf 123709085556881) (lf 132507192090855) (lf 3424615)) (node (lf 90673421238059478307651620) (lf 16846135515) (lf 8523833403) (lf 90673421238059478307651620)) (node (lf 105016045559963) (lf 1144037465621446814) (lf 3449251) (lf 105016045559963))))))
set_option maxRecDepth 524288 in
private def p2462620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea41ac003106a188a486c5690b22176a485c55108a91f6e1f382b50fb61b622f7c5ef0005242623d846e8ce31cfc33840e780ba039a236c46d03e5241e1f8872386060da420b470d8e7e1c8a0eac1d703aa010a2f8c0a7000617c431c46a9856a13ec354872d0e1924161bf837b0ba9240e1f885da9203209c2ce48ff844e23f62c9816d040123ee28085d291f30b3c16c853291ef135422b48f58b26127410048f38e7e056433881f691e30f941f187dc91df0c941944299880a0a641a443618a0e174a1adc35b0aa60d82476c5730b3923ae2b5828f06c11856387861491d30dfc1c0820291cf136c29948e588fe140c29a48e38a021324299480f8ace0fc41b4880f0ba923861478358864b151c192844091bf0c3c19548dd80fe0d323c2c2d3059e0aa22ecc24f0f09175e2ec854f0bad236e187834e91b30bac28f48d7886211ba46ac481089d234e28185d091a310c4219850e919f15bc2ad48cd894205c2465c31507b20d22464c7350b31231e2b985be8bd71cac2f580028d231c9c34846cb8aca140c23745ff880e17fc36548c586760cf418c8370918715e4460c3a70b391ac635882b4917f08840f548bd827a07ca45dc09b10b2098a45cc171040d22de25285b0916b051c0f948b386320d9c19b48b1878a0dac19e48af800e07aa456c133106d22ae373840a91530c3c134832d0fe610f2453c42b085a1df2452c39f0655228e2a1832a90fb09a443e48a18a960caa44fc59f104f209c195489d8b36226e3e6851e8feb0a1c23046f78206102a319c7f50ded06b60d686328c6b12cc2cd462f8e5218ba302c6050c691846308803a91331eac0ab4897850e2256212845c8cab16143b941b3806a033c3d1818f10be06c40d981f28c03180432a489382761152448c78f02ad194e3948652911f04dc0f542d785ae1152446c47b08a1222e039886c91131f44205488782ae09843c7c78f0ca5221600d815691070bac2054881841a2202355c6ab05692206080825c8f57195438e86308d7b1eac35e487f8de6194243ec425087921ee134844490f3043c04b4877884a12dc21f48758882151c1964873839e098a438c2690fd921be134832e90db040c435c01b013921a601a80d090cf0b7406848658416096a356c6d70bef0ad42fb86ac90c700d40c94861836205ca42fc0eb01652176376863290b709ec22948598f1e18ba42bc2eb05412156218856b051e11f423a48538f36096a428c43f0a82166a427c10f0faa166a424c3bb10911b1e39f86c6909b0e04058484b80a205440ab81a30bdb00ec30785ed0d66006c179467b8076091430a870f0cf509f613e833490930c6c19d4847886209dc23e8452856316242278273057100261548009056121161f6831d06b1210e2628433089d21062aa85d28ffb16143fe483f84e20cd241ec4c7107120ee18380429073135c15c41af80ba06bc02146a78bda1a9c15a4837884a10fa41ac72d0bdd20ce0e982f10a3d20c62b9859a815f03b4057482f892e14340dd81b5040104762d985af098e135c3f04119823200f408e404b809a012c130482d891a124421e482b81de0e1c1fe45c3861e0d322e0c5c30a721702414c57f03ed151629f85450b7d209e39a86bf8e521afa412c8150086208e0558249040520560b58814904319940c0481f84ee113a40ec5550b61206e147836290331aa415a48178442080a40ac2470401204e2ef881187e2159c2ea480f8aae0d72406c3d106320cda405c3dd0b7d202611585ae8fc3162415c46fd8fc21bf2403c431089d201609b84df08a118fe399863e9007105c21080e9022d200616a82d30b551ffe2c285aa8ffb140c2e947fb851e15ac1af47f98ae612fc2cd47f78a861672236c46d0bb5199e0c286670b351fd638e87368fe71bdc38e86c0835b1bb439c40e7835a039c02146438c0a190a333c7370e3a199a3f8c7170de71ccc37947ef89b216b22ffc5ff0dcd1fb6187832c8fd7159c1ae47e987420cba31bc6230e5a18da3f3c6830cc71ccc33147cf8f9e1af23cfc79f0c7d1bd639486f48f6b132c3da47e58e7a097a3f1c7c70dc51f8639f87148fbf13c427587dd80760ad430887db8e5a1aa23ecc26506710cc62ac833108a51f5e1e885ae8fab1e6c13147d3880e1f4634486eb8dda1baa398c4070e621f3e39986e48f9b1e6438b47af8f8e1c5239ec7af0e791bfe39486fe8f970a0c19d47c98742042420347c78e7e1cf23e2c6ff0e521d0a3e1c58b0ab51f0614184548f7f13bc28b47bd87ba101a3ddc10104c51ee618c835c8f6f1d0c39486ca8f6b137415c47b38636156a3d8c4a50b591ebe39f86808f5b0c641ac47ab8e6618b23d4c3ad0b391c8e391854c8f4f01ec0f54699844607aa30cc6990bfb00ec2fe86188f4b0e9c203478389aa04dc22846c38f060caa301c6030d851e8e0b9818e8f3b043c3ce47a18f3609723cfc7330d051e7612e859d0f371a0c3ccc7330e611e5e184841c8f2b0c743c9c0af07191e4639f86fc8f1f1ca4342478d817e028c050878b800600ec2f7872d0c211e2606180bf0052028c30585f3800617c62f985f08f0f1c7437b468b8c0a1a2a3c2c25100851e0e34187818e661af23bfc06d03d51df600182b50be21c9c355477b8af2166a3bcc1150226010a1d2c2e7074a102a3bbc39507b2101a3bac2770669) (ReplayFast.packedGroup 6 0x162432a85a30bce0ae411e82f91252077423a891708f213a42de85c10ac20f5c3b2836906b1245e153828f08321d941eb894883bb04f40a2815102e604b40c5819100b2077223ac47108ea13a414785bd10cb15843b2465f839e083408082630d121bac343866f0d0a18bc34186f30f0218fc340867100e605d42d884a5099e138c28b82b906ea21943b485df0ee608f42bf84ed09e6245c2ad8423087e10f4098826b0d62197c2fd816703c607da48bc375061a0c743b2809d012e0cb400b808504d61f72432c073074224ec05f8407061a027c1eb838c8f5f10fc0a88423027a11c22d4c041007a0772286c23d09de24dc226c7af0a2d111e2c482b9006a2192158c22f00ee245a0d4c1cf0eb21d8c4b18753041625a434086830d0a18fc31782b1025a04bc2d4844704621d34080807310d61d7c23e876d125e1dcc2ef876912360e8404e878d0292057411c84f10351111e0e7896d0d0a1a7c329862f0a2207ac03687e9088e16c42aa85850b12195422a82b9125e0994139876d0ebe006c14f815501320a1409e807f03e611e40dd850c888f1a1c33786850c5e073c25285a309ba111c226851f0ab60ae4170831d070625ac23e876d052a24bc3b985df0ed20db408782ab002a02724b5c7630ebe0dbc39f84190ed11fa62c384cb0b6116a63b182b1025a073c4b486830f02082c4b585a90462114422b874d08620994039876d125e1dcc2ef87e90ed125ae3b182b1025e04b40e7820b12d21a1c33786850c5e07ac036896b0eda24bc3b986550bbe16c43b484a509ba132c41988790a3e145c15c82e709e213ac1ba86b10bfa02042fd496b83d610c40078452889705640c142b1839e082c4b689690d0a194c442875f056211f43b6892f12d619543a68231089616c24b6c5690ada1dcc494c92f0ed90ac615885a904621d344b5876d086224a24b5c0730202073c4b486850ca61a0c31f820b125e055c0a88773002e050409f85df12d90ac60e789690d0a194c442875f089616c42aa85870561112e0e789690d0a194c31786830cc618fc10584a50b461374265818502fe0ae40af815d02c225ac2ad843108961db40f5892f00da01dc0ab87730e9a005c2ef810112db1da41d0878c92d70dd4010831d07121d94066874d020201cc4898025012e1ac404285fc92d3082c3958263047a043c4b3c77312cb177c3b44963845e04dc26f81eb0b6215544b0c00f08a9257e11e888092bb08c42d7495b814617ba4acc18502fe009c0b086a70c0d255e09e807f03e501ae051808100d50ff6348860a86bf0ff41af49558d021f1c2e04953847e09042fc495185ea1a9c359494d80e60e844a6888a929f1bcc34e494d8c5a1e04437494b89de0a1c2b1830f0d4a1b3c38182a106920d3c22e82e507c6020c45349498ac216fa4a3c57f047a202a4a2c133087d250e24b850a9283073c087873f04c124fe3758406927b1b1c31547f18fe2145a1fec08b07fa0d6238fc6eb0e3d24ee03983a1065524e609d845284f709ec22b485b8276216a49bc57f124d1cfe34486eb0d0a1a7c317873e926b11bc23a81b90a191ede2dd87b7069124ce1c8839d0d6124c62748516925f15fc11e892d84b61cf4493492b85c21072494c13b08a1202e2b0880a924f157c27785bc924b17e434b828a92471a7c38c492184d221d248fc4d90b6524761ed83e10fb9246e00b810d0139246603b81ea922f00cc068412b82be10b409549158742101a489c1c70046061243bc3130655219603b80d090af0b9c3ee484b8b5e16cc2c3858909c60ae2412c0b301991cfe087873e903315641ac473f80360bac43582a3064e102a399c1c5041619cc12d809f0d0603343318021030919ce0e2820b04b607e433986828e5b04b43bf472b838a2192393c10307421c9c44547298036215a393c2eb0e4b18bc455471d8a3e194c38c46198c320a3238dc13310ed1c3e0e5851e8e17216404e405580460bb402a47098266055a383c557066d1c1618485e108411b862fe86e08ddb16541c646df86b60d742b582928dab10cc2ad46d384e20be41e082de8da3092c2c882008d9b10a438644778aae0ce2239c4730aa211da357c0d7109519fe11388248bf719fc2fd467d8cfe19f233cc67f0cf1197e33f865e8c9b19fc326463d8cfe18f2314c67f0c51183633f860c856b1b7c15a403b8dbe00ea001c6df000517d638785f48c931c9c32446258e4e189234bc7270d2d079639681e48d271cb440c45ef8e5a17ba33ac72d0ce9182639686088c1f1cac307465b8e56196a346c72b0d25196634686588cd31a34334469f8e521a7a2a6c7330a99187e399861e8c371ccc30d46138e66184a339c7330ce51876376861c80d71bb403540558dda0152351c6ed0d991a8637686a28c2f1c7430b466f8e3a1c6a336c71d0d4119ae39f866a86f31cfc1bc41a98e7e06a2095c73f02551536392854c892b1c2424a466b8e0a1252322c70b0929187e383849486f31b441bc461d8daa0de230dc6d306f10ad635782b483cb19bc0f241a98cd606a230bc66d035104ae322812a80d7187c03546138c3a01aa02ac61b00a900ee30b803a8c1f183c01d45f98c2600ea001c5f9000517d62fa80028bf717ec001478d84221e32486c24b121923360da88cc909b031c426491189de109422f490f8ad60a3c23746158c2a)) (q (ReplayFast.packedGroup 6 0x1d0c1a48543064927e62c385ac8d7b040419586bd012d27de008844e93cf006c4f349f5821e073c00d82eb013a18c4317866f0d0a1b9c28e82610b72102249ec34d127a025a4f9c3190ab527c634282588f57006c0ab87ab013519b633686e893df073c44248919122098a4f6c0fd04b927ae3378686904f01cc1d68827136d27a63cd859a836f06dc0dc85d285f70bec16f47f384d221bc3f9844493cf18bc04e48a9836205c2289c269084a158c14388a90fda1aec36087910cda1174289829c93cb0bcc28c40db817e030c06d80290c1218424f1c53d127527860dc850a88ef0cd4007833685a711dc169870691cf0c5418b877c86030214041878a83af075c18088e693bf09dc4ef845291f7164c2f0824b0ad223ea4efc559067127763ea85a080b3016441249db906227663e6851693af19bc28f49d193aa12fc3c387370b350c962b083dd0b750c4e1cf859d0e6a1bd435f872f04d221bc4e889cb065212f4256854b0a7a0c4c35883250bf5275625f894493a70cb435e809891ef04dc47b49d184d2273e21e8547065118f60fc806703ee07e424780a70c7a1ac24e6c073020221aa4e5c311072e27042ce49c98976072444e49c3873e270c2cc47bb839e1eea07bc0a101ee02fa3efc51f0a2e0bc417387de938b0e7c4e249c78d3e1cd23cec39f0f3927162bc820f021e073c3ea859c93871cd435f832e93831cd435f8328937f071442749bd88621e0a4ddc02f01a1035606a80df080d15360f084290a9926e60d2819d02a126de2bc82150f5126d609b84549367067435449b18a0216342e849af80ee26b609d81ea93571aac21485f28eff04dc3bf49a9838a269e0878262934b070411f825a9347006c137497f92fe07da4d0c4f70b791ab60e6810b04c50ec635683b0933f03640fc499d875212e42cc499b8d660bca4b6c42912d9266609a81ea88a310c423e8450923304dc1168918932f0c742ad481b8ad6206a4cac10b0bf126264c4809a9327002c0c9499183c21c324c7c157023e05524c6c0171317050c0aa498992ae05524c3c161130b009c0c1498380e21df225ac1371231129e25a84a708761ac42fd8981862601c4196497f83c617ca4bec135123125ee087825c92f319542d7497789a216aa4bac1c702ad25ce17e841c81ff005c07f809c92e30c0c20e496f802e055a4b6c131087d22f611b88bc92d717cc4a94969802e042c04e4963841a042412e495b823e050a4a4c73306560ece16283b2925308f439549178722101a48ac2bf057a0cba0e1c1c30346069c0a8843b0a2d1b3635886a70bf61a3c0f086cd04dd23560f085f28daf07842f742c586560b1419643b38bee1b5c1d94379862202941cc873306f1222e07d823b04b920d60e0823904b5207626f85b08e7f03ec06f80968e670c441bb832a8ce720d4044465f8c1e184434785ef06260cac19682c504dd18a60f08325826210a4192870c848715fc12184f30b79169640e84548a9308f449b406b80d61dc2286c1cf021e1cfc1314475839e0542223c64902850e0e277855f0b750be6147847883bb0c441c8832a835313b4253851680d71d643b1806b03521dbc08e8209045e08c43a9874d038a040403982630d021a0c34287c70c7e198c317865310d61d7c0ee85550a9e15c42c385890caa169415c823d05f60ac43b5813302a2055c09e801705f21db42af8141027e16fc3c683d7074210743b442f988fe11d2158c27311a90776039811d041216ac25284d1098e135c3b582b902660dd40c2817f122600940af815d02c21ac42fd85fd0102025a0d4c06b0eb21d8c15885550b0e162432a82b905f2082411782310b4a1d4c3a681cf047a24bc080807311021db434186850d0e198c379862f0cde21ac3af81a90ed612dc099851f030a077422242f98ec61d6403582b10b0e162415c86550ae216cc42584a509ba1d4c3b58133039208f4105850d0e561a0c34286630de6194c0bf843f02a2057c0ae854902861ccc339864712b61d32158c5af0b5608241178231094a1d4c3a681cf020201cc13186830d0a1a1c31f86630de6194c33782b10ed604cc28b8913030a05fc21f8151034a00940af8161084a050c3c6864707321a4a158c1cf0b5e082408082630d121bac343866f12da01cc2d584a509ba132c15c82b10eda24bc28b877309d217441eb83ef122a1da2158c1cf04c61a14317886b0ebe1a1c33786810f8e25b4218847d0ab60c741c1876505621dcc49885d0856308f42bf89470ac216f43b484e908361074152846e835309cc23e844e80d71d643b1806b0ede178c2ee87690ee608f40d48753038a25a434086830d0a1a243e3863f0c5e1bac4a382b10e9a08c403b81eb001a0342158c20b021e01cc1d0888b10f2246c05f80c308160284051802505ea022431486b88353043c3ac822f09b216c42c38589057206a43a6820d00e60e8444086830d1218fc3c086eb01860cbc20581dd8042099417082de835308bc2d88587088d01ae3ac81cf03521dac0ee8753041625a425b81330d061a1434386890cc61bcc329866f030a05fc21f81510a3e0b0c024815f02ba15242a384250286191c32586090bde00ec013806f00d507760d4876b039e14443ac8763045e0ac43a6820d020201cc4b682630d021a143e3862f0ca621ac3af865f0aaa155c2b885850b0e) (q (ReplayFast.packedGroup 6 0xf4c15c4af98996115257bc7650ac61db257ac5dd0b5d2bce12581f295e308ac1014a0f86ca0a0c5074aef878e13743ff4aed8a020ae203cc3cf00f12bae2d78a9f07760ae2529c50314a52ba61818ae291c7238c15c4ae7878e2b961db82b895c7140c23f852c8d9711fc3654ae18b22156a1fcc5d90baa174c1fc8adf8a0a010a56ec29306b12b6e0db814695b3072c4d34447888e182a568c31915a109fe2708ad880f301e413f833c95b30a0422b4ad791d20ae256acac30ea51f5e11587d695a70eec1e682b8926b10c43f489348f0b295423f828f0f5a1e141bd82b889ff10d42c984fe95a30d9c3ba47e18b0e1f82567c31d0dd92b3629d84b712892b0e42583c7076e0ae431bc58715190e1603380a70c6e0222083c76d0eca0d5c3b1875f051e2b0c3d68107070a156a565c58b0b6121563b687650ebe21543b54ac98ec61d341e88770857f101c15f8408958f18940444ac58ee21d4c3b7858b09b216c2561c559051e0d9c3d6810706f60d7a560c11103a6098a3d8c7b10a2d276e0e584bb13b52afe14383488c4312e42d045f580ee00cc06740758bea188403a4abd857e1f7255dc21b0f752ae61c788b6956f02d40584a5994b2050a55ac005055524de3f28936956704b4448471f8a3e1c7c50c435180fe0d424e8c21913a12ac609b88be9033206423c4a3d826a28f2557c12d0d3301ec34c4aad80220cea0f8c1f108f12aae3cd88309553086450d879b0ff120de06e80968fe31fc441b4aa781220552552c7810de62972551c593092e156c23c828f063d266e22389528d4f1a9c4cd4aa18ed61dbc25987708faf162c3eb480b8ae6202a54fc5ad05b216ba54ec5390b352a6e3b987690bc21dba528c2690e1212fc528865090ef01c443b47f189de1fc24bcc3cb12f1063e01a818e8a6b14d4168852e918b0a4c1b146bd8676231424086bc953304dc51e4667897e04cc3334a978b7e069c2dd4a95821a005c04d49cf84d2273a52fc7810f32297a2cac595015a080a549c4c70b590be627482f89523019404446278c2a189c0444a2b92f628ac34049f18ae615d4418859d097a0e4c3ee487f8ca627c243dc87f10f5288636286fb065a1cb422044ff82da132427f84a2943f164c24e82068ddb02b437646bd8ab2113a2c1c655077616aa202c0730d790a660e88a1e83bf15842c14051873e15cc2ce872f0f8e0c94363830f0ac20f741a487350d7e0ca439c86eb0532202c0d385c301ba101c20280510bf21a5c14582bd0c1e1acc27782f483b7076c01f81de940f157c510458387ba281a1bcc58306f10d7e2ac8476820f15bc1af4055820e01520fec1e103f9230e10a88c2939715dc4e5412b83c204aa529c56714a52236218888c8563134c1584a5588fe2952403c4d1100d07f62bc815f03f91af61d686bc951f19640a847d980da1f62546c4cf0b592a2e319859e9513216404b4a878d0a09821abc76306321d921aac35706aa0aaa153c363054e0d720b9c17303192a163cc85a08feb10943fa4a838aea28da540c2670ef91d2e03b874a94ff0c7c2ad49cf8b3e1cd435f86f5139d1bf637e851694fb12ec4184a7b89660e7c28b87cd0b3129e62af823f09f216f24fec109074227f253bc573096628ea53ac4b313b529ce46685da94e301cc1d6890094df09943f64a6d8b1608941014a6b871e16ba534c2190ff123761eb88dc93fb27f42034a67844a08f43ac4a65821e21aa531c0eb0119230623882a708f1058e35581630bf121d61f7858f0ba91ede2b988c08d471e0437988748a8f0a1c2b083dd0d4615042a387b694c30d941e18476932f163c2b3899685af0b7416b4211842207e252fc8a30b3115d62ba84ad0b3529761968547087928e61ca83db080d26ae21389aa87370e6c51c45eb8bd61a3c1364a5b8336102c203805301c217e252cc6490bf11ff62ee85650ff9201e23d8806937b11ec4de4a5787a6135c2d84a5589fe10d4487468d8d1a1aca41dc8e501e620ea529c3f10bc21742079c5030aca174407985d294a31e643c083290a86167a452c5750962166a3fbc7990f020e7c3fb88a4949f13d43ee4a4d8e7a25ea525c6d907d1292634586ce948f043c522c39f080d290e087880b013618143a347e38b7e1f8c203444d889a16f2520c0990bdf01c42f74a3f872e1f72491c51f12460a8a51ec22d0f4d28ee49384ef0899253e3cc8650853b10f44a7829c947315dc2ce4a378b3a166c16483930d550f7e0e6811104c50f661ef83d90fb9226e0e4889b0b4128d611f82410fb928ce042834c946312a42ba859a945f09e419e4a2d89e613b43ee47318e621672515c7c7118d28a625687dc944f097442c809a8207040c3d24a25813a026c038808893fb27f43724a23825a27ba50fc01905de287c491851c944313bc11f8141124e1f142314a1f850e0a8244ac55f09de225244bc56109de225a439c10f10e5287603d83369437086412d48418aca140c2f0884108f128661758408942f249c2a0845c942b183c30380268f9f1f3c1944a0d8af62832509c30f069128463c8869a941f0c6419a4a0d8afa1f72505c4350ab528261dd833690af0bc442b44438a8e110a503c97b0d021b1c3e3834d0a86202a502c28708b9280e3e8826094030bac28e49ff896e145a4fec781065527ee08782608d47117438086ff0d46) (ReplayFast.packedGroup 6 0x2bec3b5813915f10d6e3a984d9016a165c15987e305d224742d8848b15f50ace2bf857b0afa087c33c86b0853b043c06986ef0d1609840e2897b0dc61f1c32c86050dca02d414b801b14ca0dcc04d806d00fe07ac5a5829d0ed61be443740d3821e034c34086850d1619c43e3862f0ca60acc1ad838f073a0e440e6896e87231d7c288839107ae0f743b28b1b05d216c4594883d0ea62b3c1c68759013e15fc10581fb0b7a05840d0891c85d30f743b285550ae216f459e84e905d21db21c8c4090b7e0bd42bd83910d690d6e069868b0d021f1c342862f0ca60acc08789170a222c9c203840b07ae0f741ad81c5039a0b3419184390ed50d6e0698685021e102c593868b0d021f1c31786530566245c288835b0ed610e44b7832288730af4160844286b7034c342810f080e0f742058b270d161a043e3862f0ca60acc3418781122e144421c835b0646246c00b8a9500e2053c09e8855027e19ca1adc91500da26b2191c2f50d6a1acc349860f0af62682166c75f09021d4c166878308662bea159c10f052e006c5328373013601b403f81eb053a101c2df838f06460c9c2b88541167228843b5429d852e0f5c1ee876506b60a4c09a88070ea61dac0d9c1c50e11034e08780b50b2e25ec13081bd038a07040e682b3071e0e7414e80d307c2185433b821f03ea1d4c48e84d916522cdc2458589057201dc0d942e988fe243a166cb390fd215542ab854f0b120b3415882b8859b0dcc3a7875d137a2b72069c5110b2e102417a86b50d6619d4307821f01a607d4035811b007e015c3a9839109b2122c3d1429d85660e741c7810f04c207340e081c512f602d416689330df20f841ee84030bfa0ba42de876b123a2cf4134848d0922186414e46f98b2e1be42df857f043d24ce1ce810f122e1d1c3a086050de62994038832716ba1daa37cc67905d216fc3a3860514ca01b4301c9990ea50ba62bd8932859b0a5c00d810f04c2165c2688b39170a16cc2aa85710b1616fc5c3806b0a52017c16642b3821e09840e681c1038a25ec48b8511016a165c5938407081617e430a860f0c220f7417086970cee1acc10f857f144a0bd414482b3057a0b045a4860305d216f43a184430ed5180e3b58425088a1bc437c87910c061184197813f0bdd2d260de84d10ebe120429884e90b7a1d043c08b83065d28962bf810f04c207340e085f90c4a0b841ee801b05c62e1c5a487470c0a28925a4c57f05c6006c0e681c107ba2cf430c876b04d221bc5a44b87821e09840e681bd09a22e045c2c10f0e8e181404e8b8380da2d2a5c0c5bd09d214c423d8b3d0ed92b3e1df8ace962f01cc316862f0c7e1e0434280c3065e098c12e89a50d5a0b1c0e280da860f0c7c5318a0b163a05c2071c00d162e033c068830701c6046a5bfc4dd0b6120262c5880896f316f45bc85be8cbf0eb418540018cbe000404483dd0fda0afc1374b7b8b5e2a7c5bd4b7d899e05b40c54b7b91d20f5230bc4f30c2d0b9e1ce82e708152de61f08a2c96ef0f4c27185b095e31bbc2054acb8b1608ac47f8af1015a0ae42718aca96eb0f842a24b3b8afa0f6c59d85be96e704ec4234a1789de1e443e38a1695f310cc57c4a09863628225b8c73508871bd435f844306512dbe25b82eb0e1d2c9e1f08b2680a70444130805308152cd61158b3496db042410b825c96d71c1c59440ed840203b41024b698212086c12e42e990ae13ec354871305d217f25b3c109074e0c2a5b2ca2d141a16f25b1c5c10b7e15f451647cf8fc6101c2a187ce81db03b40584955839e13bc4aa826096c3102c02480bc96bf0c740584b5d935611025adc3dd0f912d6641e85e696af083c10c87590ea62d5609a88be96a7011c50a4b51809e102a501c1cf140628623d0c47d08622012185c21b0f4223b2166c44f059a0c2a5a7cb390f97155c3e54b4d8ae626745164a1b838a286a59ac0ad166911ce274813d08e52d2e0e2888f0ea52d2634e829e968f08ac2d785ad11ea2bea5a2c1cf125d2cc61c4831e8023004419e4b2f934a2cbc12e8b3104c52d0e15f87770fb92d0621289d4855309dc24082a8967f086c3a6491787b6245a508ca11053d047e08f8460967b16f453c84f512392c2e2c58b0a967709542034b398b6216bc26885e6966f153c5944b35877e032a599c1f3040206c60d88146964704245914b31839a254a597c0f9020a17e2596c22910390e4620382bf07221a4a0e1c1c30cf52cae2fc895303820982594c5af0b6213642f3486f84d21bcc3c088ef10dd2c9e07e8406900f201c268801111191f961048a67045e08943a98759038a1f944a34b2587ba04242b98b23874e086c39846338c661112590c6a9134a1e3c4dc4a97952e1aa42dd4963847a258c58fc73d128d2c762b68145048e07ca58dc557063a267e41e85b08c7b267c31e4b19821e14e41cf879d0b6e1cc2455c6bf05c222aa505c58714152c5e00380110559203603d880c90cb21943b94b15899a1152589c39712b10d862c683609623163c1fa85da936b0a0c4da4b0f8ea6136c26482b8961b134c26282b888a31ed42284b0b845216b2584c27906712c1e29680610a5d2c161e082b887b3122c1ec4b038fa2098a4ecc9d90b3528060e78a00917b096c45e814e960318040aa4aff938223b21fec3fd04d92bf643a82b8870b03641c24afb877e)))) (q (q (ReplayFast.packedGroup 6 0x8bc118875300a61d32000c001017a04b40f5806d018e056c087818b0152013c04e897b13f618ac316862f02f2073c3e387810dce2cec451832f0816101c48a83230ea61dbc59e82690eda26f43b540bd847a1d642da800100a208dc11f8241025a1dc411281eb017a031e1d082e8817b04b411281eb00da29b404f858b021e02f43a981c5026606643b5874d018e2ce205ec22503d629b404f858b064205d4594807711d20f5400582bb05b22a7c0c081930a2214ac13f806d05d21dac4a680bc80a3000402885730f3a08245b3812d02990146000812d00a2082410d814d85d207aa028c241047e043c1cf805111da1cec39a868b0c0a1afc35689a710ee0534313809a85d301dc3a6418b82b6053402789fa800316d41908000815b04dc26a87830a62062c0b588d0809718fc3164001809602b4000810f038a1dc41cf82190faa23b2000c10f047e09041ad80730ee2086c3db87f70e6a1a0c31686e50d7e2cbc1ef87bb139a21e4348862505d200021adc10f047e090411e8771073e1d343a98759044601dc447876b061623b439d87390d161bac4d383df039e0ba2185c74d00ee2d5a174c5fd0d720e7c2b9891708160ba43ee82f5095a09a45b8859885d312f421c88c8843f0e7c2b984b30b3229ec39c85b90dd6291a056c04b0bca02b43b8857304321e72056c10f015a0e841858770815b02b4087821f0d021a0c34286890f8e1e043cc86530dd6245c3b8876f0ae60e7c2de859910ee102c274848d094a0b841608533056a1ac40de87111372054427d813f0bf5087e3a680ad12f6087c3b8820f0eb1087e4fd81c1039a25ec104810f043e1d043a287990dd6245c1748771073e01dc2cc8b2708162d2c1608a290ed5087e0fa89fb038207344bd82e90b7e0f8430a8677043e043c4fd81c1039a16fc1f086110b7a25ec104835b00ee2d2c3b5837d073e16fc1f083db1386297c3f9826b0dca0c8c205435b873e07040e6806d0bde2d2c3b5835b06fb123425e891c86b7166439a86f512d90ba62b98770815b043c0e7877113f615cc1cf86810d061f8c05687c70f320f6c4ce8b78859b05640bf42c38122053a14ec3d316fd0a6e54482608097012c3b4419d8766228a025c04b04621d34117875314ce014e1d08073021e014a027c6890dd6043c054804e830323a442683d50b520b640c9415b821e246c0e6862f150d034e34286890c5e1bac5a8809c815b074c178888904c102a61f08b270fc61b943c088a2809f102c48b86810d061a143e387810c5e027419788a3122a013a025c04b047a08dc054838f07421d643a6858b14da2d1c2d880ad16b102a6054810f009608fc120823d046e1d64536809f038a034c022815b0e9a01cc0cc415b8b1608045a38823015a179c0218a5702de0ae2069c58b04020564536809f021e06040cc874d168e02b42f38a57107a0ae42d8848b018e034c0f5813b02b61daa0ccc21704c61e7c05f41818b1608040ac8a6d013e01b403981eb0e9a2d1c05685e714ae04ec15c876b0916034c0adc15b04d6130420584430dcd056e21c82c305822082069c91d0fba283420383110c361b92054c04b047a08dc054838f07421d643a98acb0e9902a6087804b047e090411e82370eb21d4c47e858b14da2ca404f838115f60f543a682bb153e01cc2f38511015202f605e80ff0c5a18bc31f86e716c102f62fe860f0d72181c17a80bd15e102a6039810f14ca02a41298b16817b190c01480bc815301cc00d889914c9012e069874d074201cc087804b00a7085c5b686810d061a1434487c70c7e1e0431786eb01860cbc451809d122e2c9c20582c70046013e14d8b790645012e087804b0ede013c3a3868b00a5013e025876f01a61d341d08073021e02a434186850d121e0431786eb1146027448b8b2708160b9c2de804f145902a60878053839e0982025c0d30e9a0e84039810f0a22012c3a387410e8a1a2c30287810dd6098404e832f164e102c029891505360bd435981c10c1d012e28880d30e9a0e84039810f00961a0c34286890f0218bc375832f013a245c593840b009e24540ad404b8ea6034c3a683a100e6043c130895f0eb2162c59480a90dde1b9430287810de60274197804b04ca228c3f1801b03021d7c135876b090223da0c0c3db0b7a144459e876d136626f42468491087e1daa054c74d12be043c13083a100e6245c3e48b5b164e102c02983d70eca060415d82e3058624541ea875f0d761b141be87910c0a190c04b80bd00fe019c054881b0c7218ec3b686970c2a29e4144819d033215042324181821e0e8420582e100a62c9c3e4891704c21d4c26c8511064606f40e0894d141a2e043b5415b85360c8a069c0d30bce1dbc1598753039602d408782610d021a0c34286890f8e198c31786eb122e0b9c0ad838f12ba20242d985710eb212945bc820b0539056e08786890dd60b9c48b86830f02198c34087c703962c9c20582f116ca2de42b8857b10ee16b435884a50c1a17ec013815b03010ace425863715f50a760c2817f008e05840af8983013904e62c58acf133d034e05a810f0b2e034c37186ef0dca1f1c34587810de625ec13081c5038207343a9829d0ebe04e41c7839d16520acc17485be82731d7c3a984d9021e0d6c09c83d707ba0b343b5826b11de0cba09cc5bf0ae21f3c2d8826504d6) (ReplayFast.packedGroup 6 0x29b43b580b10e9a0f2c2ca85b1094a23d415c875105a20b543a9813308ca1d7c1478369055601dc45740b18ed615b405a84130ebe0a3c1b488450162022c07788ea882701cc13489cd0b6618b409887810de60cb452e8311094d0c9e0a6856d009e162c190823714da2cc42ad843114c607cc09e822500a21d94183874d029a116411f82410ed60c9c0b5430794da08942c582010ada165403b8139060d05ae0e7841300e60c3c0e786c50d9e1c84162832b03520e640b587dd0c62005c580441380e6181432c857d01fe05440988300864f0c3c0e7801b04d2055432886570cb21e043508a2110e20a8c214807105de25aa0a6c23d0eb208dc028804f044a29b404f8199009e08dc0a681cf043f08942c5856f1666022c536876d0ed602043a988fd026a10dc0f587c300ee2d7a0a6c237009e0894536809f00a205340ccc04f0b16073c3b684ef043e1d34080829900e616c41c783c7076e066415c88fd0ea50a660e784a509be145c3a98721042e1a2c3dd421f8b160f2c2ca829d0fd20ae20a6c14d052a1444241821f0ed905ae1878969058a05ac4928348843f013c02881cf036308943b5875f01021d4c5618b55001e00141568413055d053611b804f044a162c10081b114da298c0f985510a220a5c2438105100a1db427781cf003608fc12087650ea6252c14c86330c0a19643088255131e17bc43541058eda006c3b2876b112e0a1c1348a10809f144402787710a7214fc0e783d50e9a04143ac823d041e053412d87530d021a0c338879903f2167404f838f0be90416288804f0a721dc41ea81f5020a0534102c75305d22d52082c511009e14e43b883d5039e157c082864d089a12ec10c884e820b073c288804f0ee2157c3b5821f064d02ee112858b020a008c05d806d03d604b4489817d094a05642d88205071e027c06040bb8b16030c05d838f013e16c410284a508951e1621889388ebb0e641d58b648c3b0c4430e419d886a0672115c3670eb9067615b8aa2829315cc0ce4139844e0522086c22b0271034e08680d28f07162c5a3446d8ad211b23aec56b0f091d5e2af8a1687f315a41fc435b8bc60d6a159c23305651d461198b76845308a45be40bd8ac602f23a7c5630fe91d2e2c28af48e8b178457447418ad22b822fac22d0be91cfe2ef8aee8e67159c58846f98ad22bca1b0c56506c11b8e23e82908d4f15b43b6416d82da03b2160c5170a3a0b0417946a38116010a33ac10504c515f60808073012d05ae39f87330fb905262ca820102d605b43bc81490571053610c81cb10a605320cec57b0afa150c0ce404f809e1dc20a4c3c910d1013e3b781490cea013a33cc957013519d62b983d5039e0144200874d089a19d43418799029a19de48c87528ceb286c12d820f0c9911362b983d5039e08f411f82410c9a08640a6873b0d161ab413189530c921cd435f873b0cb212ec4e484910126263c0a1404f839e15cc02884010ed62a84193804f08990c9e2b983d506160c9a31cc219041e0f6e10d864c829305243b8876f09de15cc1ea83db0c72193232fc6ad147e23b2326c7530eb20ba45584639841e2d120a4c77102921dba2ccc3a9097a166226acb3314c6205a0a4c6390436083c27783db029213543ab4149896610942778573039e29dc28b87f104aa1c5439087170f22181437987990292244231cc76b09de073c53a4515820201cc14d426b893210da0e9c43d0a2e145413581d30d4d014e07d80528c6f249c3e288968c5308f42bf82690036014420081c502661c2432786510cae194c3c086f30d421a1449084450546096431485ef0982042c35a82f683cb273442c895e82f3162c0bc41278d4a1d1c14f8345118d048e34586590d5a269430881e50246049c0a94633838a186e34586050cb21ab44c786110602290230cc01b0d021a6c39786ad1116269415188ed0aea2af20d6c10100e606b406345ed81f626522f2c98f131516ce13489ef0d4619422d4c6870cde1a1432986830de6073c0998323096e13a43d7452b82020eb458b89cc89231cec39a87370cb21afc33781550126147a226c44d04c213cc07d810b09222d341cb859889ab1d443a58b54809f073c343866f0a3e1a0c379896d0d0a194c2b9844d09e612442cc8397133a13b40288401009e1ac4349864d0d6a26341794491839e0144200873b0e6a1cdc34586590d7e1bd4337826112da147c07d810b012629640aa404f8ae6073c22684f309da006c1348465124604c417282ef092216641cb86ab0fba17cc07d804e89231cbc39d87350f8e1a2c34f88c704c20a7c47880fb0c31119643d89ee864f12cc0e785730b361cec34582630d5a1cd437a86bf0cb2090411f896d113a024c4cd81548127024c48a83268887006c0aa4327802e17b20a4c43d0b320524193809c835b06b404b443f8202197a21cc42513a10f6e10c89da87ab086c3dd83b38f36031a1cec1cf12590e4611e820d126d0e0641e82b906fb0f1c2d5435b823a0f1c1db82b9107a27e20c5c30f03150c8e0e589fe84ff29a425f81330c65062e1d689c1018d06062f185710afe1d640bcc225023a16b41db883c82b7166c39a86f510fa1daa0a6c21914f9031e10d87a8817b0c3c55f40a9872e1672040c133096e1fc2029c10b0c2101460008768809f01c4040829a800302f402887710002)) (q (ReplayFast.packedGroup 6 0x262415084b3085510f62b9801b082a1ab413181cf0629105613384bd053e271c2cd4315847e090417b82a10d3a1e642ba88ed053228d20a6c75f0ed6062c3b18765003610043b88573029a10e41438315082a18ac340869b053e0a8413383510136098404281c10857073417b44158eca1d7c3b8876b08020c542da88650f8e231c1f18425050e1e4422e84f50e9e04fc2b9843903161d8c1a88383081f086c185438380360974513868b01062a0409343518ea60d260808317947a1d3218ac57308721d4c3b28287029a16d4432801b048208fc1a8854f062a1a0434d829f0542099c17b80450d5a19fc59f4315850e109436387910e9e117409f85b909ea0d2418a831715020a7c34e86f3087a12f44734351847e090411b828700360d44315864f0d360a7c150826705ee0734085898885ef183c35982f686a308dc14384250d8e1e443a7845d027a16e41a881f283171d943b8857304d2062c13fc27f04090c16269844e85c70f74143830505aa151c17182ed149d0d66215845c86ab006c317869f14ca1f6414f4335838a2242193c4b3039e0bac38f430780360f7408785610ae60a1c2a384f509f20b5417182ed060a28d43ee808514850c1646583930bfd0b56204866d054105361438573039e281c0a6889485a312cc4f7894f10610b062598aab0f750a6e0808573144e22ec04d81cd0c5a1e642cd8575073612f451a429986ee0c541a44275843212fc4df4247876a2c1210fc58b165907c62f1897683a7073433a41b1886211ec4fb888c833b06f40e2853709b21d4a0c8c23f133505ae2ab82830669053627785730f221bfc38a87430a2e14741c184a909720bbc47841058866131440f408f845e2662040c1c51551013e06c80670c4d00761b482928017073c02785110b6a02042ae853d0abe21943b6808f00161da42f3894113f61d7c341828f0f021bcc49d874d04620acc3a98acd0ed611f449a83bf0161002e04780810abe1db42da88650ac214fc0e7804f0b2e0c8400e875900160f2c03580f50ef209840ca81450d021a0c34286710de618bc32980ed0ea6082c566882910aa057c00d816b10d503b6118897c801702042da804f10ca157c3b6808f003a1d6429f855d0b2e0c843a68881041a079434086830ebe19c4379828f06d220a4422815901621dac5668753045e2b0c09a81eb001e002c07681910b4e01aa076c415156902c609d8450803b073c28883210b16089400e408f8102157c3b685b510ca013c2888321046e08f453387590b1602c42f3878316f502060a68051039e013c2cb8321010215b407687590afe023c082874d04620f2c03580f50ef209840a286810d0a1f1c31786530b7e16f41eb84e903321d7c435872d1109066614783691031052600d82d0820b053404080ed011e1d642bf856d00a222040f286810ebe1f1c14783690b7e16f41eb84e911d60d642ac81ef08f1023e3ac857f0ada11640288401039e013c2cb83210eca0c3c082874d079601ac07a877904c206540a286810d061a1436387c70c5e194c2df85bd07ca13a42768149011e10c423c86e308e1023e3c0876b12921534047816b8bde191c2f2414991b6026c00d8017124904162bf81cf02022204106807305361a043418685010a1f1c31f87810c5e090c2df85bd01fe0f8c3ae8a2d065e0b1c06140ed8102053402881cf009e14442da83210b160894082801d81620924123804301da1d341e587790b620b54252882f03da00743af814903621daa0a4c13308c900762b68305051e0da420c884508f206742ac82b90ff609d400e835481db091c2c5856d016a040413086850c5e27343af828f06d2211407681490b5a16c41e3840f057223ac21a84a103e1052624e82b909c605c2082c04f044a162c040814d00a21d940828249048e010c02281490e9a0f2c3bc85b105aa05ac3da8077166905ae0ba858b044a16c42b68511064201dc06880cb00622cc450584e48293013c112858b039e040403982610d061a143c0862f139a1d7c0a4847d14de1e120a4c101039e0984342862f139a1a1c33786830de61e0434087c700e60a6c0428083061e0144200804f0ed6237c16281a9071e1d741cc85b109e626ac25281d2820b1d9402782250b1602042b68459029a01440e7832114da08041838a63166205643a681f30ab60404039813d0862098414d876b0d0e0214209861702d502060a68051039e013c2cb83210eda02043ac8549125e1d1c106868b0e9a09841e580f500d502063b6814d00a2013c2c58225020a0cfc0a48249048e010c04081990e9a0f2c2d881b18f6a0fb45674199844a162c27782990b620f1c1db82b902762be400781ea8103011402782250802073c3b580810ea606643a682e907961de44dd419989de073c080841304c21a0434387570cde0a2434682c08293013c11281cf043e29b404f8198820b013c112858b0eda13bc0a680510802073c3b281050492091c02181b10e9a0f2c3bc85b105aa12940408a3b0a2e1dac38b87b50f022cd4036814885ab1d343a982e9137506c60e7810100e6098414d89550d020d143ab4105852a013c112876d00a2073c2888a6d013e066424181050361053611e8759029a08dc028804f01620c9a168c9890bca19242f640b1844a15b4058843102761f0c0f5831d0f6a2582058c2250b16) (q (ReplayFast.packedGroup 6 0x1d7c0348763001601443b785e306b605e4104822f0eb218a43a94127841602da091ca4d128d02e6117891e816f071443f870880d301a40a68759051a02dc05c875302521dc4107823d11021a0c3cc83190ee22d9c4768769071e049a05cc28d016e1dc40a687590ebe02e4494874d00f61a1431786830f321a043e3867106320cfc107823d003615cc452883111da0b241c7833706ca1da40878a65146e0e4c51380650c4a048a05cc771029a1d64107823d029d02de14683210ee205343ac875f003601a42da876510ca02e43a980b702532a643a640b7841e08f400d85730202220451386810d061a1404186710f8e1e6431788c70b7a02741f18573106223b4164848d016e1ac40fd81f9025217ea05cc20f047a15cc0e289290d021a0c34287c70cc61e643178653128e231c2de83e3131e02e441888ed114a0b241d8428d8ee205343ac80690ebe1d8c0f2874d051a0cfc33b8573047a083c3ce81e512521a0434186850ce21f1c3cc862f106223b445282c9072e1ac434986d903fa03ec02983e702ba15140fb41fd841e006c513815b070a07f2146c14d0eb21d7c3b181e50e9a01a42da876510ca0a441b786770ee215cc0a68759047a083c3ce876900161dbc3af801b00d2071449486810d061a143e387990c5e194c46385bd106223b445283d707c613a416482a3071e263c349815b01ea014c20d841914f214a43b686a711ad056e43580710bf505360ad814d03ea01a43b8875f05c60b442b7828d0ed20c1c4bd87530d0a2ac4317806d14c90c1e034877103ea0b8c160814f82021dc450d86850ca618bc34187990cc607143af801b144e0274032814e85c708641ed42d18ebe07d400d806905a21d4c3268ab1020201b4385825c85a31d7c3b285b510ca006c03487710ae6071450d86810d061a143e386630f3218bc32988c70b7a0f8c4c780b90583062c3a640b9838a040445d809d010617ec15185a1075e02e4358849303050a8e26184b10d61056e0a68069047e090411b875f00361dc41138753038a056c10c8769021e269c34086850d121f1c31786530dd60a8c2b78988854715cc3af85b50eca219414883dd05c60c9450c876d0d4e13a43b784311211056e03482270ea61dc421e818b0e9a056c2b7828d8632283c123827f8b261b52113c07d1561062e111813b0f4d056e0e2875f0eca006c3b881011176098c04186830d0a198c3cc862f0ca602740a7c83111da22941cd84c301721ac42fd812f029e04940be414d8ebe1d8c3b88069087a14ac3a6807980ee01e2065c3970622240203cc223135901a63af801b00d21da408787710ed615cc03c8759047a083c0658b6712f6289c19f86810d061a1433887c70f3218bc541883111da299431284bd07260194091c63d16ea022203cc7710ed601a43b4875f00f2048c5b3830b16ce1d342b982750ea60c4c51e8762824715bc19f840f047e090411b801b021e048c34186850f3218bc32989f1039a2622091c23f0482006c08783df165627c4312873b0c0a2994548809a80f31dc43b580690ed215cc13a87530ebe043c2da876510ca0dc41ee8307164a0144193876d0e9a1d8c3b784ff00f2053415c824906360ef41ff86ec80d3048c3ac823d0ed61dc404087530ebe083c034876306920974341879911da0e3c0658319024f0d9423b40cb8b6a1d94432801b041e08f42b9825d144e1a0434187c70f32231c2ba88ed06ee0d042a6838280d3048c3ac823d0ed61dc404087530ebe006c10784010ae60794134874d139608b430c86710f8e056c093833f00d203d407d810b031614fc29e81f915fe027c1c2838f019601b44e9418b8ae6231c2de83e70db61b7434b8615051a13dc20a85f680d3083c12e8a270d060e143cc81f90b3215d403481e10ef9049e3af8771041e09a44e586190f8e0c8400d823d0ae616d43b2886506de0c3c46385bd15fe0f5c1f2838f0752049c07a841905c20a8c352869d0d161bcc3cc89a5105a197a093c20f047a0974513868b024d056e13489cb003615cc2af815b14f2231c25e84ad0d261b64029825d144e1a2c09380df07cd053611388ff0b2a0ae2091c76b0ee205340408123067e1d7c13f876306ae0d941a8834304ba1a0c3cc88ed071e11da0a6c23702460cfc3af801b0ed61dc421e818b0eda09fc3b1835706ca0b04168876f05361d4c27f814c853704cc19a427f887a09a4295827e83171dc421e833f0ae61d7c21c8753044223f4102852b0ec60d5c1b2814d848e11da091c75f0ee21dac0c58763029a048c04083510686097439e829a86871d4c110821b062b1d3409a87a685371d942da8865118e0f8c2b985bd0036097451382c10d061a2c1a28799024e10542ba883108762c82091c76b087a048c340872f0d5a1fe42ba8831097a0a6c51a412385a210f416086a70eca16d4432801b0d8e048c18a42d18036095c1a88a69129e1c22091c7c7087a15cc09186830d0a1e6431787f90aea20c404d84bd068a2a5c14dc39b0409048e21e81f50d5a098c0e28205053608fc120803b0e221f1c2b9808306020d141a184290b761c3427d81230e7615d2160c2c105a22abc3a64315887a1d942da8865003610042b9842b082a042c1a8831502660b4221ec21904360812215c23f048208dc00d8573082a10f434186850f3218bc329869f1062) (ReplayFast.packedGroup 6 0x1d3408081c504c61a1c33780810ede0c0c24082a9016e041412340b795a22dcc14a4081897604ec42387bf0ed901a63b580810ea602440c383150ee20244040875302f207943ac820f016e00041b583210ae6257c34086830ce21f1c3cc821111da0e6c2ba83af00d21aac35481a103f607dc05188d4830f00043b8857301220c841b580810ea605e40f28759045a1d344af86810f8e0844274820f0d061e6441884a511da0e3c05b876f060607e4298818703121b4c1af84770aae0c6c25182b880d31dc4107895f0d061e6447683af0aea0e6c15a865d0d561a4437986810f8e19c404883210ae6000414b8068842316d42de85c10aba157c2b0886507ae1db41ab88e083f31dc4107895f0d061e6447683af0aea0e6c15a865d0d561a4437986810f8e19c405b876f01220c842b98001052e11fc034876c816f073c42980b683cb02440408095812a1d4a0bcc23d0eb2025603e8b5481031dc4040877104321fe439d868b012215cc11e8759043207143338263004203d4080874d00f60f1411180d081231dc43b180910c7202543b48b1900a102563b880910ec6025421f874d0cee025431c800100161dbc2408a1b0d061e64418814b894a02b609d827a812b002c3b78573000216d411e8759060618e424080790e9a0404063873b0d16098c0de81c50ea6088405640918ec61dc4048876900a2025458c8b67061502560288769073e043c2b985b716460c2c39840918ec61dac3b88091012a1d8c0bc876a812b00041b4833f0ec6002c3b783030ed608f411f875900121db4212855f087a15cc00082970872081408080c700e60eb4397873b0f221a2c30286430d5a098c59780bf0d2e013c144809502961182004c28f08fe0022048c7710eca0c3c2b98179047a02443ac86a7087a10e4538816c82f310fc040816d8e9a1d4c11682e9133102462da88650eca0c3c2b98001052e08f4120823f0eb210f45388205038a10e43fc81330e5e1cec363868b0cb21ab4131892511b601fc04888bc82cf269c3f3817e829f09dc1578007000a277a0a6c6ad0fb904c62778322824f000c3ac40b78ae618d2034ca79084a09b4220813102ce25fa000c14d016e1da40878001067e1d7c03485b502f2053c0b68759047a04a4440820d0d0a049c31787530efe21aa094c3210b2e1d34564812882db0c642c58b3915a615bc13f414f800205e4190875f0036053405b8769021e01a42da876b029e1d4c18a85b500d2000405b814d02f21da4087875f00360c840a7875302da1d644af86850c5e21ac036899882db162c59483bb15a60f440b6414f8b2e0a6c0a7820b042e08dc3ac874d159229b43c1882b021a179a0bcc14d016e01a43af8763001601443b7853b0a7a157c3b68179100e1daa0bcc01b0ed2043c1348a210c0a1964435806d03d604b409a815702d707143a9414d8ebe02dc3b4806900020cfc104822514ce08bc11887590ea61d34093cb6d0d0219c43e381270d0a18bc344857f021e006c0e2886b00aa22ec03780b8824f15fc05083e10a8a084205cc6270112057431186d703ed02de0348001067e02e41ad876f001602da091c01b024d02e60348001067e02dc03482310e9a08943ac81e50ebd02de3b1835714c1000e11e8122800302e43ac80b70b6a21943b280690b2e000c3b4800112c61d8c3a68ac9046204a603d8b4e800701a405b812906b61dbc00587630786000c3a984df026e20740f585a5066605aa001c06902520d6c3b7800b0ec602e43ac823d0ebe082c0e5825b0d0a194c001874d00f6288c0f5400381721d641058002825301a4118874d045e1d4c104800381721d6411e85b510ca040412e86810f8e1a14329862f00d202dc3af8765003607144e6898f144e02743b1808300da0f0c001864b02521dbc3e581f0825315fc49382430bc902e605b87650b6a219403485970b1602e43b48001021e0f743b1812916720e3c5698ac9080e1bbc345814d04c22db40de8753026e08a20a6c10f07ba101c377868b046e23f43a98217038a098a094c22500d102e603480b70ebe08941ad876f00161d8c1e1821f0ea6072c09d869903d61d340368101042e098c4f38684816f02dc3b4810f06e201a42da886502520c843af801b0ed61d942cb87e501721d6411e8963024e1d34564875300f62daa05cc0b70ed201a408787650fca1d7c2da886502520f7405c876f06e21dac00d8597029a053c3a98ac509b22b4c27f83dd0ebe006c3b68485050e151c16a84e905c214c447e824903a9053e0e28133110d0536034858b021e1d943f2875f07ba02e43b7801b046e090411f8a6d14c605342b681f300fa04f40f58a09025a20f40a985b10cae0e3c49f414d80d2162c08787e507ba0c843af801b0b2e1db459982870a8e154c1aa82d509ea1b9c1768b430e9a2b2450e40b9821e1d7c03489f51432280c03686ef14ce07ac32c8a22816f01a42da886502521d7c3b583c3029a1d6411e814f0bc60d6c104801b017208c43a9874d020202da0a7c14d0eb215fc11e85b510ca04a43b5875f00360a443b2876f0912073c31b876d029e1cac1a88260829f1a0434287c70ca616f42398154829b01a42c585b510ca04a41e1876b0ebe0a443b2822506b616c4417876f091212940e7814d0eda1a9c237807d0ab22ab40f5414d912e13bc37e41298ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x240a093c2230e99036e06d81070296098c3418799114a0024342862f0f02198c000874d04460434093414b8752130c4ee412783ea08dc10081590d62049c33e8039807200dc12241278d62049c3554131953604a64088764824f1a443068027030605f425f812f02b617cc1378980821b16443b94107838a036a071c4c30b41036e11b820501c61a0c06d819b04c5038e03980c681b702dc10240c7875a18fc3cc80bf018e027c2b888170ea502de1d68073016e02ee13186830f021e6445180c6816f0eb403980b70e761cd430286430d7e0274061832f009a0b1c06d40b7875a01cc06385a111461b143028643013a030c02682cb01b502a60d68543080902463fb86e51489021e2bb83970c39020606582c50fb901a64b488590d590176447876a80470ea431040098aee02a2001c589076e07c2000c00900d20004001827700461d4c26f822f026e2be456985a48047000403480090006008c3b4810f064216d402e8129042e071413186890dd602041c783cd15a61ef43f0876506ae15bc36a4081800201a4004800300461da42da8ad116721d942c5812680bb000403480090006008c13b820904621d3404084d10902115c40f81e908662b4c35e402384ee0f0c1b581870eea0c6c3da8892800701a400483210b2e00042da80230e9a2b2402e80030ea608cc1598b290bce168c3f08271006a0bea001c0230e9a0174043876900d2165c0048321159200042da80910eb2082c001876506ce2032048c07b0b161f5c411800b0bce20f418d8a090dda0d9c1ff4087846201a202ec0010012008c3a6807b04f222c2011c76b00ba01a4004802300f31d4c03e808e8047021c3b4810100d200241908001042e024405d81c504c61a243758023071e1ef405b402380f2008c2d840bb8ed201a40048321000208943ac8003016f0d5c056c07d1611024610b8511020201a40048001052e16d41b3876510ca0f744b18759038a04cc13186810d061a243e3863f0cc61bac05d840914720afc20382f5071e1ad40058693094a15ec0bf84930b75021e03480090b6a179c0438753045e212c1e68ad30fc22a32043c7690ede16d42f38091039e00241908001052e085c25b8ad90d021a0c342868702661f1c33186f30ca619bc4898167030a111456681510352145c09881a1024a009448e86a703222d8c2f58107010e077a040c7690ede16d42f3809100d2073c08080090642000414b822501021d643b283910ade041a048c069001200041b3876501221d4c117884b12c62b4c3ac84cf16150246004800106ce1d941ee8069039e040410b80810f76000c34487590dd6162c5358406810301a4533822504be2c7c3ac4079907a0c6c23b405d800201a4004836b0786014603e8a2e8047155c41f87e08017162c11285b0801300043b1800b0ede0024240806909a202b2004c76300161dbc03480010b6a00243a6823106b601442af80e310c90026040876300161dbc000810100e600243b48051074214f408688ab0655002600080690ec6002c3b7808100f20d6c1128759045e1d4c05b8303021a08240c08073020202d43b585b501221d94004876d00ba0e3c1e383b70572122c0e282590d021a0c3e3863f0f02171406180f706f213e401180250fb901762f184170842200c1f6803f00ba20f429985ab0b0e143a05bc2090606178c08080b70d06071412c410d8b6a157c43280090ed902de3c0863f080201cc1eb8417071e0f1c1db88df01ee02fc06182b9014a009424587da80f308f43ac82370ec6002c3b78069000216d45338a6d06b620ac3b480510a7a157c03c88648123002c3b7806903020d6c1048225045e08c43ac87530e9a01cc080830f00020a5c0e282590d021a0c34287810a9a18bc19682c506f215f44b4808306021b344d5815d095e13dc30f40818ec6002c3b7806900020244104808106b601441b6853d0abe1db423f828f14aa043405b874c821b08241ad8769021e085c49d87530d8a13643458261011e04d40de899281231dac3b1800b0ede01a4000808101221d34118835b00a20db42af80e38eda11fc1478a55016f2bec03b80e303d50246005876f00d20004080807304ba1a0434186850f0218bc04e809701221da44f1805081231e043e38073052e16d41b4818106b61d9443285bd044a0c3c46f87ed01061d6416283990d9a153427b801706010206034876300161dbc00085b5046e08f4533875906b629b43b4805106da20ac29e855f00f316dc3b68a5500f21d3457d810c80f301cc4fe40698122000405b82770ee218e40348769064205e403c897b0d021f1c405835700fa0ce203cc001012202dc3b8863900d21da411e8759044e1d4c0e289a70d061a1c3cc866f01021dbc24080790e9a0e9c0a585a082f3024405b87710c7201a43b480010b6a0d9c3b2886507ba28ac04880b7047a1d641138753058201a43b4809100020d9c3b283dd016e1dc431c810f074e1e9437287990b42129425d876f090202b205bc76b016e1d4c3b880690ed202440bc8b67062d05e605b875302f20242082c22b0ed902de3b880690ed215cc13a40698ee201a431c8001012215cc08280b70ede0e740c4cb730ed902de0c3836b06061204154881f016e1314123418786d6156421982470ee9041611e87590ee201a431c800101220dac0bc818b0ea6) (ReplayFast.packedGroup 6 0x204c3b481cf134e1a14317850d0ebe043c34486eb05ce194c34187810cc602d4118818f00fe025c45d8a9500da01c45a985f903d6023c2f9812d0ea6057c0be418f90261da4288856703e604f40c782b707ea1ccc18e881b13c1063e11882e703161dac0b3815102aa1d4c09680170ea207ac15c806d091607743ee418b846226ba0b3c13302a1056e2ea83d7080e1f241c7815992ba1d32095c0010caa204c2b387690ede043c2ee87fd07f217543b68045007e0fd441e85ad0ffe08c4117838f0e9a1d4c03988b500fe15f4315862d0c7e1e34097813f0255042e1fa8ace81631d640ad818b0162043c3b440b183021da4034c23714da027c011810b0002073c4d3850d0d061d7c31f80690e9a01cc0c14069839e269c343866f0d0a18bc11b822504020564034806d03d6023c096813b0ea6059c25b876a80d308dc11285950ad201a406b80970cf601fc0d38b3300ee02c4047876b06461d4a0c5c023021608dc0c388110bbe1dc20c3c7670bbe089454f85ad0b5e080424e8ae482b7056c3b74183874202fa0adc7590ad2008c085823702b60606011877082b7177411285d30b5e2a7c2808ad6821716142c8875a812716342c7876f0eca1d3404982b881af035c41b40cb85720aec3ee40238002008c3b940b78bc20fcc2e480a983aa14ca049c5e107e200ee17e83c902b500ce3b7858f0b1a0ae417e85710a9e15541e4815b07ae0fcc2e48179079202d415d876f0eb20c8409e886100660ac43b580930ea612fc09980810eda05143a280770ef2010c16e8045019200ec04f871109fa02a42cf83970fba109c0b0817f0cd21912054c73b0e7219a4043c08712b1024e26d81d5019502065a08133151e1bea019c3c905fa0dbc21087790356051429a853309a61212011c0230eb2020401989c50ed100ce04080230eb208ec11c820f006616342c7857105721da415d810f073e167439d87390d161bac35689a90816183c3a980b70d661d3417a822d05d20c4c02e4081846e008c0198759047208ec05480810802083c2b887650216024a040c40100021d642c6858f0a9e0ae43b2876f15360c3c17e88270e9a0f240ad83f3010205e604681f282970c3c2e1834b15ee0a144204149837a071429980db89b61d4a040c3f30eca0c3c3ac88270e9a163c2c682b9041e15c409e886101b60204004814b0b3502062c7858d05721d9418788270e9a0f2417e820f06421cec345826301ea10841b7814911ca2b8c0ea84a501021d4a0a4caf70291056e2eb841d0a0a1de20a5c4a50b1e163415c82fd07e6172429981d503561d4c02182a3008a17f20a4c2fd0eca1cbc39d86c70d16196413180f5083a0f5c55385c281b706f40e2875309b6032e116818e8153008c3ac823b0472083c019858d0b1e08dc15c80a90576073c0a5814d03de008c3ac820f047208ec01982370152163c2c682b90576052c2b883d50e9a0f240e783f10802042c2cd873b0e6e1a2c302866f04c603d406580db09d2171c495851a81b71db40e7854f033205243af40cb8472083c0e7859b0e761a2c13185ed0c92014c11d849101b604fc2f780ca82170f543a684bb0ea608b4085414d87e2153c2ab81f30fd604f41b484430ebd052e32886530f321a140048a31029902a61f88401000216342c782b90ede2a6c2eb85030a0a041c03f86a3026202a43a641318ef20f243cb410787e2153c2ab880f1189036e39d86590952276444e849109d6256c35740918bc217542e983f315bd00ce019804980021dca019c0230eb208ec11c82370eb2083c00080330e9a040403989b7075a1cec39a87390d16190c35f86eb018602fc46f80a501b61da4048840b07d6012437040db88021eec09840338ad21d642bc820f0b2e036c3b4810f073e1cc42ce83d70e7617542ed868b0bd2148c29385050a0226a43a9822d00661e8a06dc5690eb215e410780010802036c11681070eca02ec0858093839e166c39d868b04c61cd435f889d0126186a085c5110b2e2a8425c84a9111e01b4065c06901961f7205dc40115361dbc2ea85d310ea0fcc05d4107845a100405a859700020cfc40881310bc2073c0838aa105d2223a083c59b0f9a038a06dc0b50ad215e4107800106421d4c06d8765061e041c25d81cb0b3602043ea410788022a6c3b785d50ba621d428185050a020fcc3b687790572010c17e83c9006210841b784390ed6134c13982de81b71d4c200833f029604c427484bb03962762040c579041e166c39a86bf0e7619a408580530c1202040c180db130902062bc816102be17bc04040e3867e24c40a540bb8a0a14043bc804305720f240188824804710f401140398752038a011c0bb0202081405d8257021e042c07d81010002049c011833f046e04341018a630ee600e425284bb097e1dbc3b5856903622cca01cc10d03ea19ec0cf81a3061e026400488a5153a16841d4869300721b64330866507d21b1c3298aa706990266187873b0e6a181433486bf030605fc099812f0132036e1d482c706510266013860b0d2217cc03880830fda268c04c4023821a07d433d819f034e08dc3b48773026212ec0838009114a008c06d41078e6e19bc28b81310ed1036e358860d130a198c38b85168177036c1d68073020e02ea01cc1f5046e08040ac81830d62183433e8039004d052e3b487650ace)) (q (ReplayFast.packedGroup 6 0x32a01cc6c90ca20b0c1a54037838a001c12c86830d12198c04340358bc215a42e98503011a033a019c0070eb215e43ce87690bc215a443a8511067e0714000803f0122163415c83c905fa00cc01a842101ea09645248058806b17842b48875007e02442c682b90aaa141419f832106de00d4158876a806715a400387590af21e743b4803f012206542f08511000200dc0194009800e15e43ce876900021d941f88a1b0d021a0c34286710f3218bc00488a50072166c2ce86b109760e3c3b78a9b0e461d7c0fe80f50f2e0fe42ec809280bb1784066402f805e1dc202cc76f0ad221d42c682b900760f5c19f8195006602142e1814b028a2bda01ac321067e0dbc2b48195006a1db419f8b4101021bc409e813f0d8e0c040a54035828a2302017c74d000e00041908035005e0cfc03087590af201742f087590af215a40368251049e17643bc80cd06120fbc2e780770d061e642cd859d094a0e3c02c853280ef096c50d81bd0292238c3a9405d8e9a001c3b781cf04b61a0c3cc859b0c6a12ec3a9807700b901b643a87590af2144405d85550b1a0ae401d82fd07ae17240a4825b0d021a0c36387990b36129405b852d0ea612fc3b582b108f61d7c05e876c80c315a42c886d1049604e41018a63166207cc5998741086a22a201ac0070ed2043c3ce825d0af21a0c344875901da1bac368806d148e07ac1eb8135119a2432017c7650e9a001c0008401005e2a6c2f081cf04b61a0c34387990cde00d43ac85790b3612ec55084b50ea500d60fa85910496046c071402f8eca0fc43a68569015600d43ac824f0bb215e43bc80cd0ede073c12d86830f32166c2ce84a509762a841c78753026e10740178061032503363bc879702620ee415c858d01fd00d63a6876507e202ac3ac85790ad2204404985d710ea163428881cf0572096c1e486830d0a1e64329859b029a129425d8aa10116217c3a9813b006a218c0d780cc8157092c055413980ee04e2095c97106de106a08dc4bb0c9a2a82055c591040608042ca80ab0baa175c2b284a1036a0ae42858131008503fe2e8850105720f244b940ed8ee21fdc3b440e18c5e15f206bc78111bd01a618686c2809f040403980be808f01cc30280470139001e0038048808f01cc08086050c8615f405f80c3008e013a011c3c709c61ffa003c181000e01a411b802301620c3c19f80010caa0824190874d041a01cc3ac8a6d14c62cc42b486f90e822ccc23585db07ae27f2058c2090e9a1da410b85df15a9008e0c08069004601c607087588047000411b80690412060432a817d000e0cfc2b4819a801f177408e85ad077e20f2003c00700d2060411b80010caa08242b480b10bba008c03882550ed21d943a6876f041a085c03983a10eb21d4c39388fd102a1d7c07680050dde1b9437486050cb21e04337857d065e01fc59987a101ae070c3b54005874215a43e4840b07ae0b842ed850b051e023c0078005055a0aac23384690ab60d4c0f940ed81fe0bc4392400780d2060400380e1841603160768752800f1d6411b8069041200040c08655004601c412a82530ed2208c11b8595040215a4095876f02360114003867b034e068c03b81eb011e04b409d875302a21dac32987190645001e11b856902561dbc01f820114da038403b81eb011e04ec3a981db0ed605c40068007096e23d42d8838f018a101c03186e905c2275a08dc0b50236010c0b78afb05720ba443385b081bb0bc44198ab9081501c632a85df1026063c0c38749041a1d52034c07100d20602067c56915b607ca058c5d30b5e24140d0406b894206d428540698002195405881cf0322177c3b4810f134e1a0c34286890cc61bcc31786eb05ce01ac2be809711761d34036823103d601a40968a950eb208e411d8b530c2217bc06785b1094a06143a9896d00b9033e1c78afb07b2101a035c321046e02c400086550322177c3b481cf134e1a0c3c0830f004603740348759047201ac49d874c80d71d642b4807f03e61a1c337868b067e1da408781cf0462067c1ba83bf0b6201ac25280cf0bb613a428d82f110ae0c042c0842f02ca1912067c0b5070e0fdc08d805705d2033a0cfc6890dd61da42b4819f0bb606e40d58507028d06ae0dc85110572142c3a8829d08d21d4c2d4876a80d3043c0fa8068833f0f5c1fd840701d2208c1c7806a832302c411b833f000219540e785690baa174c0c88759047208ec0cf876907e602340d4c1cf0ad206a40f9419f800219542e9819f0e9a04044d387d102b506a60008655036e04f42e9819f0e9a13a42ea887507e6010c02285fd0d720684117875303520ae41b0814683531004000865505760f1c39f85ab0ed612940b384130ca60bcc38c851883432a7c2d684970571067e118895d0b5a125c57d404b821e01cc2be804b0305066e1128199840229b42ca80ab00ee0fec0478a72832329b41128201070e2a7c25082b88163000432a8237033201fc3b780010ad21954187833f0bba1ff405885d515ee1d341eb8190833315a40f9876f0bba1ff456d4191820201cc49e418f846225e2038c0710ec905f62ef8978816308c40954071830202c411b823b047201c2095c5dd14ae1d2c2e9890515d901c60008655102604ac0e78769134e043c34186850c7e18bc038874d00e60e842be80bf01fe013a038c0010caa) (q (ReplayFast.packedGroup 6 0x1ed415c80850ed6122c26784990a261d4c01681cb07320eac12c87dd0d261a1c27886b50cde279201ac76d0012000c00e8101000e1cfc011876b0ea6072c12c86830de61c6a019c02f0eca0c3c57b80010012000c00e86550ad201cc08085d30baa0f5c49e807f010a00cc28488b4806715a400086550ba614442858195035100be00080090006007432a85110ad201cc080800707e2204c2e8824f0a160adc24b849f034216ac1c7822f005b15a43a981cb04b201a42ad401d80e604040038771075a097401a86830ae215e43c0875911be092c09440038ad2002403980b500021dbc00e8655005a0fbc4698002805b002405a80010caa00b43b2803700e60404003883d070200bc2d5850106120e3c29981bd0063096406b8682800700b414a876d0eca15a419083b700060fbc43a87ff02561dac2e885d9094a1364290852500b61d4c20b836f055a09943f686c10f0e22b2016c037006215a41f88813136209441c083b700d900763b7800900e604040038771075a00743b2830f11be101435d86c5010a19c434586050c86096404e80c3009a00b42b88591113e1d640bd82cb0f1200a40f0860703ee065c307402d800e00240808771075a01cc3b7801d0eca237c362868b04b206f41878569005a140c2e9824b0bb21d6418485790a66129444f402d801204043b883ad00e61dbc00e876511be1b1432180c30c0a0274003868b04b20134027830f080a020c35d8af70eda00b401887590af2029444f817b05961e244538990806315a447d824b15f900b63b6876f003a2bdc00481010ee20eb4039876511be1b1432180c30c0a0274003868b04b20134027830f080a020c35d82bb005a1d642bc80a5113e229c0bd870d03c21e22016c76f003a2bdc0048771075a01cc3b288df0d761b1c187824b0065007600e856907e226c42c782b905fa16443ac833f00121dc41d680730202001c01685030bae17640a48045007100b62b483f11362163c15c85910eb20cfc0048771075a01cc08080b5000e00b42ec85cb008a075c11a80310073096434180590f022282018c009005a172c127856907e226c42c782b905fa16442b88557075a06f401f88f9007600c43af402d8b221d642c785710ad20fc44d8833f075a01cc0808007020e175c03f808b0a0a10142be80430a960c44315862d008a0164338863f0f3209640fb80f70b3e065c24780ca803b0fe418488110496093c529856907e226c43b8800900720ae418e802d0a96101403f801d06c500b63b887590af2011419f83ad0202001c02c8259005a12942cf872f0e7619c4023819703ed00b60de8771016a00fc11a802d00c101662bc83ad00e6040434180590c7e1e6406182cb0b3d00fe1d68073020206f401f853700420174061807f01c21902036c31d07e21e4a01cc81104961d641fc8045067e00243b883ad00e6040400382bb0072152c0f0832b0d8a1a2c321804704b206fc3c4403985761dc4408824b0eb20fe4022824f0ad20fc44d8833f0012040405a800700720b6416d805904b206f401f823500c304d40b9405d86c60a9c14940598af20eb403980070d021a0c34286710c7e18bc0fb80f70afa1e04029c32b10ee0c445638162807f06f43d1816a80731dc4408824b0eb215e41fc8309049e15a41f889b1067e0eb403980b5000e00c43cb875f01ce015c01d82df0072099411a832f026a1aec479818c8077129426989cf0ed500e60398101000e0b7c3d182650ea60cbc362868b008e06fc12c403789ae0df200ec01d06b900d61d9825c80131d340048231006a000432a8007006e17743b4876f021e073c12e86830d0a1a1c34486630de6194c33786eb05ce062c3b580dd018a04cc25b871b02ce0c8c0c2896d1372111c01340378ad208c4000865512ba16b454f838f077e0ae40d084c7099e17441eb87690ede1d4c08787d315b100d600080090bbe063c3a640338ad216442ea88dd019d00c62f08906805f15a415c85d90b1a0242004c02f0ee2001c3a68223045a1d643a9857900121dbc25d89e9143500263a682230eb208b43a98009067e071400385790f3a1da42b483210bc200c412785d90ef2011402e830907ae0fbc2e685cf00660ae424580370ed612fc099803501f600ec14b80390b3e0e5c1d485f70fba18ec0ae817f0cc219c40fb81fb03c6029a01cc4bf026600d407d830f038a1cd43cc80990dea057c0ae8b410bda24943248143007100ee190836f0ebe108400d838f14a100d60e28579000e096434187990b3e0ea401a4037886629fa019c0070af21e743b48309008a1784288833f038a1d34000832105760f24382836f00661dac25f8133006a03ec01b859f072e00ec0ae817f0cc219c40fb81fb03c607842f8403b81f612fc0e2857900a617f43ee86090e26109c0b089850cc2199433586f5168213f201bc133097e1cec04c866902ba28540c24035838a15e400382590d06198c3cc8b130b3d00ce26984810a5900c6003874d04461d642bc879d0ed217842b488750062175c01d8aec8063001c3a682230eb215e43ce87690bc215a443a822d0ea60024187833f038a0c841eb83f300661de40218045006a15542c682b905760f2404680310e0a07cc1b781e7027a0ac4064876b013e12fc09980810eda1b2c142803701f600e4331879902fe167c0b0815d072e) (ReplayFast.packedGroup 6 0x2e42d7400584320012053c20d014d04562b18abe822708644d4410b880217a2083c40107f503fe20f876881f7106c3b440f9882e1da2079c4210ed103b6089876881cf0edc3b440e5876a1da2071c3650ed10386208876881bf0c243b440dd86061da206cc3f30ed1035e1f7876881a70fc43b440cf85fa1da2066c3c10ed1032e1e38768818f17843b440c5878a1da2061c1150ed102f61e58768817710343b440b987861da205bc5e30ed102ce1b5876880730af4136803905e502c60168650815f04ec19840ab80e21742053c23b01f20972050c6a703e501ae22c806a806f00dc3b6409f88b2250a04ec45904d5026658e876c8127116457b4091828a1db2047c5070ed9022e2b2876c810f1164242408188fe1db203fc4590a1501de23c876c80e711bc3b640718a061db2036c459086d01a6218876c80cf116414a406388b20a4a030c47b0ed9017622c848680b304dc2198b1480a72c0c441404f8bba1ffa026c4bb0e1d00b63cc86f3026600b201dc3a70075012e0258b40800f0474003858715a5012e25f8a8a808f13040c282c7088900fe278814108c500ee25d821d0b4100e634886b6806f15ac4f9403589d60d62019c109042e098a018c1e30c2500be0e48166805b12fc428402381ca0232010c31b0165003e5468aea801701f445f400985060c12003ca9315d5001625d800915b1000e00087730002008432a80030412001c005874d0202083403982170eb21d4c01180b10ede0e840e789410a2a09843af807f0d061a1434487810c5e1bac197809d0f92102c132801507ae0b8412580050ad200c426a4005849623f440a8004801700040108655000608240be800b00e215a412581988017000c104800b0eb2082c4be87528017008405a800b0ea60ba4047400b8042042c2b38001000608240be8769021e1954007876f000e073c13086850d121bac343866f0ca61a0c37989410ebe00b415c800b071e101c1eb86d109422432005c00b093a1b42016c3d3053a22dc3b588ad02ce25143b6813d0a2e108c17c40238bba1fba010c771081e000e0018048803b263c0aa8141060100263cd85a08007000c0048073020202d4003800104ba1a0434186850d1219c431f8781004618bc375876f005a04643b4801d0afa02743e483a50742034c32a807f01be00541eb80c31106102c19788a300421d7c1708265005e00c412585d90eb2018c0ed81750f12078446f805303ed00c62b481f30bb611b423482ac805f1dbc170825d0d0618fc0618021002a1a1432986810ce21db4017824b0bb21d6403181db02ea1e2409f81e108ea04840fb402f8ad207cc2ed81b9028d00b603980070202097434180230ede1e642ef8771075a26dc2d087590976092c06340238bba17840764003801202d4001811900e6040400380010ed20e8400e86550ad2008c288825d0d061a1434386890c7e18bc33786eb018602743e4840b0042073c0ad801507ae0b842ec85d100c613a40ed822f0f61008e00080090006007432a8769074201cc08080070ede008c3fe80f3049e092c2ec8759008a00b40de81d504b21d4c34086830d0a19c431f87810c5e060c07b88a30afa019c46f80b8805b20ec3af8807129a1daa011c00900061da41d080730202001c01187650062000c3b78009003a00b426c816a805b00040048003003a195401640238ede00040048003003a19543b483a100e60404003833f07f2011401182590d021a0c34286710c7e1e0431781830186228c197857d013e036403382c70112188c304802901721d641258a6c804700040048003003a19543b78569005e174401185250a420672011c56900020024001801d0caa175412587590ba213a44d881bd016a008c1fc80450eda1da41d0811900e6040419085ad006a0ae41ba831d006e01fc2be804b132e18b442e80a1084618fc3c080c311460cbc163822f006500de3f5836300ba0dcc1528536806b06f402283a100e6040415d82cf05b6018c00a809d0c5a217431f87810306030c07b88a3014a028c11788a700671d4c0df817b02ee12543ee402f80020024001801d0caa1dbc1fa883d005b16b4117816a804715a42d787ff107a0c741fa838d0baa07fc057401d8ed201cc003877101da1a0c5b44003805e00040048003003a19542b48073020202d400383210066008c1e383b705720c7c5054023800e00240808003003a000432a802f0a2215a42d787ff005a17442838023039e0964342862f045e139421889cd0ebe11f442d40238012007439f8022805b0024001801d0ffe000432a8007016a0404039802f00661d9422c83d707de1ed43b580230572122c21a84cf005a1d4c1cc83ab03961a4c12c86950d021a0c36387810de621c41458acd1425008e3b58009000600743ff84a50002195400380b5020201cc01780330eca0aec01187530396096434186850f021bcc31788df0afa0e6404189ab128900ce2b483f10ba2141c573856907e2174428388130bb2092c12880330f2a0ae2019c7ff094a0fc439f802305fe1dac3a9841703960da412c875f0d0609a4552402f8012000c0398101000e00bc3b28033071e073c01840338066093c0178af70eca1db400080090006007432a85110ad21ffc01a80371286174201bc4a50bb2011418780010caa100400480730202001c1eb83ef127a)))) (q (q (ReplayFast.packedGroup 6 0x1dbc02a81b30202013c27481c900461c0c3028659010e1d7c0598057023607840de82b880af035c05d8056810f006c33c84428047024c3b281b30ede2a6c0c1845f0ebe04f405980dd03e6023401180d901fd013e0ef81dd037a06dc06c8b0f019e0ae2016c1ad15361dbc0d9804f00e2054403e802d03ae07640d08163008500b60d681df03ba06dc04381448017086c2598abb0d061bcc3cc802d10a206c4096800b0eb102f627480ee80bf01243b7405781e60374074811701ae015c05581c9057209e406d82de80ab034c0d7831901c6046c05e82b9037a039402a80fb00be045a05ec1b7039205f2055c0e1031a0ae2054c0c703ba06f40db81d70151021e06c80d703422c3c04340a98152036c15c400d817a1dc40b6800d0156000c3b1813100f6030c076c76b01621d7a061c0f3016603b40618707008607540da400d82da000c3b1807b026208643b584bf038a04cc07e8759024e043400680f501da030c13180430d06076c33182cd040103f610c84bf0266051c39d87370d1603f43b740bd8caa259c05e815881df04340ca406b81de01aa09fc0b300fa0cf205bc2eb02ed003600681ea812f025c3be4089811217cc143813f016e054a0d1c48104ee068a07bc1cb01ee2b620fac07103bd0346103803d156d003600680d083e307a403d88b2832701ec0c98602838f02cc0988a2e836b06cc0ec81de82fb034c0da81e281e3034c0da817c80970b6405580f10572126c24b8001009606560d98194809701243b880f1161e08640008b0d0ed60b6415c8497093602ac252838f0eb215e42cf873b0d16012c0e2808b03be08dc12c8003020204c43b140f180020dfc1bd80c7092e0b6415c80e50359031e06381b303c503ae0de81b70571015607880ea803300640e38054835f0c6407181b501a606bc36f4151810205420f7c287053d065e06b807e832b05a40ef406b82d204540358200822b04340b481e480ff078c03f81e0806b0a1c3638791006a0452070c1950151021e05980e10a6614dc0438070816b02d40cb4117816a045a064c0c90e99064e0c9874c81db03b43a640c381861d3205ec0bd0e9900ae015874c83d30f443a641e7879e1d320f2c5db0ee5078e2e8877283c317543b941df8ba61dca0eec5d70ee5036606c8772811f023c3b941db849a1dca0ecc24f0ee5075e128877283ab14143b941c98a021dca038c0710ee5070e2e78772837f17743b9408b81161dca0dec58f0ee506de2c68772836b159c3b941b38ad21dca0d7c3670f7104562b181148213086c08441a5842e1eea0c1c563140905562198154828b1c1c169811c818b0e3c0628b3f0b41035e06b877281fb1ab430081cf10e627bc01c40338396096c11c8033158205143ee84ab01f90446118874c81fb098c07e83df106a04443ee8609130d05a612587728273006c435809b00ca189a063c0c70ee5032e09c80b304ee120442182b90012156406540d381a61dca058c219003602c40d9404f8ee61dbc54d804f161d058e3b7803d0ee62a6c06f80a90a6e021c03840d181a21d32082c105006d05560cf81a882930efc3a6411f8636162409b40e7877a1d32065c0cd04f902ee06682b8816f10b408f40ab8a22000454d404f8b1e0522024c049016e02ac065804e816f135c055c0ab02d2161405b82b901ae039c02f8154815705a405580d7107202ac05d804e82ab15a40aa40ab800605a405b80ab03061d8a055c585016e02ac0b484d7057216143b1831b02c505a62c284c7035e06b203dc07b0e9904c6062874c824b072425d88d881ef27ac46c402f839200cc343866f0d0a194c34186f30cc618fc10b8003026612dc5b78047088a00bc191817f122609b40d2812509261a3c2f581310cb6183c037839501ee05a20d8c2150ef506be4b2814c819f033c054402d843200b20d6c0030ec506ae1b38b08812f020c03780968233061c08c41838b6a160c0c182b882eb021413382f682cb05d40b2416b82ea05aa054c0a90ea506a64da8752801f003c3a941a782ea22a20d1c8f70ea506860ea8752833f13343a9419d82ea13920cdc17503b105c60ba8170833313843a9419782ea08d20cac4c90ea504d609a8752832708b43a94191802e25d20c7c0030ec101fe0dd807e831b075c3a9418b80d204da02cc0590ea5002e0058752830f08bc3a94183879a013a082c367020a0d7a0a5c4bb1135014e08781cf00a505060e08141029620d2084c3a7021227720c0c58b044a04620bec0e30f59044607e81110c2105ee2ac813b0f8105de38e888482e70bbc28f4107874e1bda077c38701de041a0b7c31901c60cda09cc0b3027105ae034845308aa018427340a194c602820b3c45b140105960468a63008222e20b1c5690ab602e44b2814d00fa0274224833a822b0a1c14c834f022a1a4c0428a4a81d703ac1c6412b81c604aa090c1210719056e1bd810682ab17642ea40f381660374079415181ba14b20a6c0b90b5500e63378787088a00e428f414b8f1e110a0a4c0d70155051e109877a8147028c052877c828b08ec4f64143825225da09cc31b01ca1dd205fc0a300de02fa09bc6a70ab502ae04580aa826309b434886aa82570d7c01b412982761f842aa84dd05021152090c3890716156a056c3670159047607282b88237033c06680f880bf03ec02f80f88233) (ReplayFast.packedGroup 6 0x144402b808100fa003c033876500ea022c19d8ad30ee2044c34186850d121e6432986eb0016041c3bb84a50962130c01540058006009c00380050ee21dbc3af840f097603da002c009004e1dc400180070ede12ec0e5807b0072003c0498765022600143408687071e0e4c363866f067601343ef830d080628ca003c0270ee2103c08783210006001c3af81c50226006c3428891117618bc097802314c9000e00181ad00fa008402c80110025008602581ac800706b403c8771081e064c04a875900061d7c0048141003615e41d3810111862c8c397873b0e721e4434586050c86196437581d304c60974053809b027202fc52d8347005e0022001c1ad00f21dc40c983a7081e04d4001803902161dbc02c87bb0d061a243cc86eb0b42040c25283d700da0082018c68b0c0a196412c8237010d00be3128088800f002403d8039001e015c03380750102022c003402d837e01ba003c00706750086004800100fe15540104015806e00240008047084601f40c1801503d500ae14b805700722544022812d0321009e08880268053002415b8196804f01ec014401f80d62b4a009c33b0ab20c6c04f80a500aa0ae2004c1ad001201a400f8013001100860de80aa803f013c02f811f0571004e0468097015100263b88001001200bc03e876f0ebe103c0e7801b003e00cc010801302022aca00fc6a700d204d40c98061074e014a009c02100d21a9c016802f03d602d4086802702d204dc04b804b0026023c50f811501b22ada009c2b902ca0b7404c801302e2034400f4021806200dc02580690d4e01ec09880ad0aae00bc0b78291004201cc015809d011e01dc04881ed008603640f240218096004c00f805b007a0082056c04b0675018601680ab00c206dc04b806a8157012c15c8055008d00c603d80308007068c00140a98316000a052c1550005028e065800281432c34001409f8352000a02cc059000502760b58002812f05ec001408d8252000a045c0af00050206421800280d301a40014075829e000a039c2d7000501c63da800280df050c001406d9216000a035c6d5000501860cf800280bf132c00140578902000a02ac1990005013e26e800280970a0c001404788aa000a022c457000501062198002807309dc00140378276000a019c2eb024a052c39083a707460e4c345866900661d64018c127005100be0c480028013000c045806900c201c400480eb00e600dc0c48290805b06f406b80e506360482014c9ad0005009e0018069021a00da011c06500e9005e0e88172800700040014015817a02d2007c3190355002e1d3821b0b41001e0f380e70571000e011865500161dac001810f0ec60054014876f002e009c18c88cf000e02742d540078caa0c640d980290ede001c1128759001e2b4c0e481df046e048c056875e804f06cc32a800b004e00960d9865515a601040e481d703bd005e32a810f00061d8c01c8029001e1dbc00382250eb2085c09981c5006208dc09182590ebe1a0c342802d020a198c31784a5107a1d940c2817f06ea00940b0815f012d003e0c3800e802b002c011876b008a00bc25b81cf026602dc28880030ec6195408881e90b621d7c0d981f1002e082c3ac8169002a01ac5364017896e073c09980b7021e000c00b4015822205a447a801514da069c05040458046000c03c8762804f16ac41e84c7004d010632a8ad302b607240f140398222195401481590b5a05240f4883d031d00c604581f4805b01c404081b5160e066c2974029837e1dba013c06d0f65008e0118770802f21cc4488683002e198c3798185088a011c1fe80268047002c3b5802d0046071425f81088047000c3b1800b021e1dac10d80950eb2230c39d868b0d5a029c41a80230c221824461873b0c86086c1d384ad097a1f7405280290181008e08783a70436230c39d8643017e1a2c41a86ad014e17e439a86f5004500b6005876b02da09d408985410d061bcc4ea402392da17ca010c33b0042032200ac10d024e0802008c0cd0239003603d81c6801700340058101035a1dac1908015042e004400a877100be06043ac8655029a06cc190876b0a2200b40118497013e01fc02081b90376034c0bc402382fa008c3b2402d8a2219540a681810eb202e4190876b02561d940118497033a2004016813f0ebd00b625b8217038a04cc08089ef02461eac32882390cc6244c0bf815f0601008e25b8217038a04cc0d98101036a077c11b81d704b2048c0218683008a198c379817f008e11140af815d02c217ac05188e7060201bc01840158ee219544b3811880232a6c25b81c502660a6c1318017003600e4343400b801a086c0d6876b0016040454d802d026607143b78055036600442128b4100ce02c437886fb0ebe1e4434586590166037412c8157046e0054155827101d6077c2748022802306b4006876b00162a6c3b7821b005a165c03880ef016a01f407681eb016605440258010805b2a6c0068101035a1dac3b780550eca00b4212804f09d2072402b875f011a060c0e081cd0e061c0430286a10151015e05980dd00ae02aa054c01b050e07bc04d81750541013e0d980a9009d023654d876f00aa1d94080808d046e075c0ec825900861a0406f8791015213a40e481c303061d7c05980ab8236047407c40a983b2075c02180df0156035c054408d9536)) (q (ReplayFast.packedGroup 3 0x6c00181c515361dbc10c800b020200c4352870303de099400680a100290036002831b01ca0cea005c0050262002c05080970159002e0028131063602b2003c003000a028c00680b30ede069425d86830f3203140284005835a00240018005042e001c3af81c500161dc4007876f15b21a1434386530d3e19bc22181670e51003e0468001037e00b45698041036627cc012400b8012006c00181c5042e043c1d38113117622443428689025e18bc32986eb003221b406a801d00ca19ca003c003000a085c01c80070ede2b64341879900761dc403e808d0002212403881b3012e007c19d4007801200e4002810f0006) (q (ReplayFast.packedGroup 2 0x3c43b282870126086400d81b3001a040401888bb11221c0c3908085010604bc01f80170f1500360048001000e1d7c002806301e21d94005851100ba006c00184bb03960a1c0498219026202b4186808b067a099414f89230d361a7417280351509002e03e80090002001c3af800500c603c43b285970366) (ReplayFast.packedGroup 1 0x6b4002800300021dc404689670092053403881b30051000e03e8009000e1d7c00580030976072c000800500c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462620 : (runProg 6 (evenMask 217) (s2462620,get4 s2462620 0) p2462620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h64 h66 h90 h91 h92 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462620 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1495 u89 89),Z2435,Z3335⟩,⟨(R u12 Z494 12),(R u66 Z1757 66),Z2685,Z3614⟩,⟨(R u32 (R u12 Z770 12) 32),Z2053,Z2834,Z3791⟩,⟨Z1099,(R u101 Z2311 101),(R u57 Z3123 57),Z1099⟩⟩,⟨⟨Z247,(R u90 Z1531 90),Z2487,Z3417⟩,⟨Z602,(R (R Z1843 u44 44) u52 52),(R u101 Z2742 101),Z3656⟩,⟨(R u1 Z817 1),Z2117,Z2886,Z3832⟩,⟨(R u7 Z1145 7),Z2342,(R (R Z3184 u58 58) u64 64),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u32 Z1563 32),(R (R Z2565 u52 52) u58 58),Z3454⟩,⟨Z676,(R u37 Z1908 37),Z2772,Z3712⟩,⟨(R u20 Z924 20),Z2183,(R u57 Z2923 57),Z3882⟩,⟨(R u32 (R u20 Z1187 20) 32),Z2366,(R Z3235 u64 64),(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨(R u71 Z370 71),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2618 u52 52),Z3527⟩,⟨(R u7 Z725 7),Z2011,Z2798,Z3757⟩,⟨Z1032,Z2221,(R u57 Z3011 57),Z4136⟩,⟨(R u57 Z1253 57),Z2392,Z3298,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1500,(R (R Z2460 u44 44) u64 64),Z3373⟩,⟨(R (R Z519 u3 3) u27 27),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2699 u84 84) u124 124),Z3618⟩,⟨(R u32 Z774 32),Z2057,Z2847,Z3808⟩,⟨Z1116,(R u101 Z2320 101),(R u121 Z3137 121),Z1116⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1535,(R u57 Z2497 57),Z3430⟩,⟨(R Z625 u5 5),Z1865,Z2755,Z3663⟩,⟨(R u1 Z828 1),(R (R Z2138 u44 44) u58 58),Z2902,Z3861⟩,⟨Z1151,Z2346,Z3199,Z1151⟩⟩,⟨⟨(R u7 Z338 7),(R u91 Z1591 91),Z2573,Z3501⟩,⟨Z700,(R u37 Z1913 37),Z2783,Z3718⟩,⟨(R u20 Z973 20),(R Z2191 u44 44),(R u57 Z2927 57),Z3972⟩,⟨(R u20 Z1195 20),Z2370,Z3251,(R u20 Z1195 20)⟩⟩,⟨⟨(R u1 Z401 1),Z1726,Z2627,Z3534⟩,⟨(R u71 Z740 71),Z2026,Z2806,Z3761⟩,⟨(R Z1049 u5 5),Z2254,(R u121 (R u91 Z3038 91) 121),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u90 Z1331 90),(R Z2406 u39 39),(R (R Z3316 u96 96) u124 124),(R u90 Z1331 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1508,Z2466,Z3384⟩,⟨(R u12 Z551 12),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2712 37),Z3635⟩,⟨(R u32 Z778 32),(R u57 Z2070 57),Z2859,Z3824⟩,⟨Z1127,Z2330,(R u121 Z3144 121),Z1127⟩⟩,⟨⟨Z288,(R u90 Z1545 90),(R u121 Z2516 121),Z3436⟩,⟨(R (R Z647 u69 69) u73 73),Z1869,Z2762,Z3670⟩,⟨(R u20 Z868 20),Z2145,Z2908,Z3874⟩,⟨(R u71 Z1167 71),Z2351,(R Z3209 u122 122),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u91 Z1598 91),(R Z2589 u122 122),Z3509⟩,⟨Z704,(R u101 Z1934 101),Z2790,Z3733⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z2195 u44 44),(R u121 Z2936 121),Z4011⟩,⟨(R u20 Z1201 20),Z2374,Z3258,(R u20 Z1201 20)⟩⟩,⟨⟨(R u12 Z444 12),Z1749,Z2642,Z3589⟩,⟨(R u71 Z749 71),Z2031,Z2813,Z3775⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2274 u76 76) u124 124),Z3105,(R (R Z4165 u60 60) u124 124)⟩,⟨(R u91 Z1384 91),Z2414,Z3321,(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R u32 Z1515 32),Z2483,Z3390⟩,⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z1819,(R u101 Z2732 101),Z3651⟩,⟨(R (R Z807 u76 76) u96 96),(R u121 Z2093 121),(R Z2882 u52 52),Z3828⟩,⟨(R u7 Z1135 7),Z2336,(R (R Z3179 u58 58) u64 64),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u32 Z1555 32),Z2541,Z3445⟩,⟨Z670,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2767,Z3696⟩,⟨(R u66 Z909 66),(R Z2167 u122 122),(R u57 Z2919 57),Z3878⟩,⟨(R u71 Z1174 71),Z2359,Z3231,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z363 71),(R u32 (R Z1627 u28 28) 32),Z2594,Z3515⟩,⟨(R u7 Z716 7),(R u101 Z1939 101),Z2794,Z3752⟩,⟨Z1023,Z2217,(R u121 Z2942 121),(R (R Z4062 u60 60) u124 124)⟩,⟨(R (R Z1229 u84 84) u96 96),Z2383,Z3262,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u66 Z484 66),(R u66 Z1753 66),Z2646,Z3604⟩,⟨(R u32 Z761 32),Z2048,Z2824,Z3782⟩,⟨Z1087,Z2299,(R u57 Z3112 57),Z1087⟩,⟨Z1470,Z2427,Z3325,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1496 u89 89),Z2437,Z3337⟩,⟨(R u12 Z497 12),(R u66 Z1758 66),(R (R Z2695 u84 84) u124 124),Z3615⟩,⟨(R u12 Z771 12),Z2054,Z2837,Z3792⟩,⟨Z1100,(R u101 Z2313 101),(R u57 Z3124 57),Z1100⟩⟩,⟨⟨Z261,(R u90 Z1532 90),Z2488,Z3424⟩,⟨Z605,(R (R Z1844 u44 44) u52 52),Z2748,Z3658⟩,⟨(R u1 Z819 1),Z2124,Z2887,Z3833⟩,⟨(R u7 Z1146 7),Z2343,Z3186,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1568,(R Z2566 u58 58),Z3458⟩,⟨Z678,(R u37 Z1909 37),Z2773,Z3713⟩,⟨(R (R Z943 u3 3) u27 27),Z2185,(R u57 Z2924 57),Z3883⟩,⟨(R u20 Z1189 20),Z2367,(R Z3236 u64 64),(R u20 Z1189 20)⟩⟩,⟨⟨Z386,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2619 u52 52),Z3528⟩,⟨(R u71 Z733 71),Z2022,Z2799,Z3758⟩,⟨Z1038,Z2222,(R u57 Z3013 57),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u57 Z1254 57),Z2394,Z3304,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u32 Z1502 32),(R (R Z2461 u44 44) u64 64),Z3375⟩,⟨(R u91 Z538 91),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2700,Z3619⟩,⟨(R u32 (R u12 Z775 12) 32),(R Z2059 u103 103),(R Z2855 u103 103),Z3809⟩,⟨Z1124,(R u101 Z2322 101),(R u121 Z3138 121),Z1124⟩⟩,⟨⟨(R u66 Z284 66),Z1536,(R u57 Z2499 57),Z3432⟩,⟨Z628,Z1866,Z2757,Z3665⟩,⟨Z833,(R (R Z2140 u44 44) u58 58),Z2903,Z3866⟩,⟨(R u71 Z1161 71),Z2347,(R Z3205 u122 122),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z339 7),(R u91 Z1592 91),Z2574,Z3505⟩,⟨Z701,(R u37 Z1915 37),Z2784,Z3719⟩,⟨(R u20 Z976 20),(R Z2192 u44 44),(R u57 Z2928 57),Z3974⟩,⟨(R u32 Z1197 32),Z2371,Z3252,(R u32 Z1197 32)⟩⟩,⟨⟨Z410,Z1729,Z2633,Z3536⟩,⟨(R u71 Z742 71),Z2028,Z2807,Z3762⟩,⟨Z1051,Z2260,(R u121 Z3039 121),(R (R Z4155 u60 60) u124 124)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z2408 u39 39),Z3317,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1509,Z2478,Z3385⟩,⟨(R u12 Z557 12),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2716 37),Z3642⟩,⟨Z788,(R u57 Z2074 57),Z2862,Z3825⟩,⟨Z1128,Z2332,(R u121 Z3149 121),Z1128⟩⟩,⟨⟨(R u66 Z290 66),Z1546,(R u121 Z2519 121),Z3437⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 Z1876 37),Z2764,Z3689⟩,⟨(R u20 Z877 20),Z2158,Z2909,Z3875⟩,⟨(R u71 Z1169 71),Z2353,(R Z3210 u122 122),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z344 7),(R u32 Z1608 32),(R Z2591 u122 122),Z3510⟩,⟨Z705,(R u101 Z1936 101),Z2791,Z3735⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z2200,(R u121 Z2937 121),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u32 Z1202 32),Z2375,Z3259,(R u32 Z1202 32)⟩⟩,⟨⟨(R u12 Z453 12),Z1750,Z2643,Z3591⟩,⟨(R u71 Z751 71),(R Z2033 u39 39),Z2815,Z3776⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2275 u76 76) u124 124),(R u57 Z3106 57),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2418,Z3322,(R u91 (R Z1393 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R u32 Z1516 32),Z2484,Z3397⟩,⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z1831,(R u101 Z2734 101),Z3652⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 Z2096 121),(R Z2883 u64 64),Z3829⟩,⟨(R u7 Z1137 7),Z2339,(R (R Z3180 u58 58) u64 64),(R u7 Z1137 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 Z1556 32),Z2560,Z3446⟩,⟨Z673,Z1905,Z2768,Z3707⟩,⟨(R u90 (R u66 Z910 66) 90),(R Z2168 u122 122),(R u57 Z2920 57),Z3879⟩,⟨(R u71 Z1175 71),Z2361,(R Z3232 u64 64),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z365 71),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2613,Z3517⟩,⟨(R u7 Z719 7),(R u101 Z1940 101),Z2795,Z3753⟩,⟨Z1024,Z2218,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4063⟩,⟨(R (R Z1230 u84 84) u96 96),Z2385,Z3263,(R (R Z1230 u84 84) u96 96)⟩⟩,⟨⟨(R u90 Z485 90),(R u66 Z1754 66),Z2674,Z3610⟩,⟨(R u32 (R u12 Z764 12) 32),Z2049,(R Z2829 u39 39),Z3783⟩,⟨Z1092,(R u101 Z2304 101),(R u57 Z3116 57),Z1092⟩,⟨Z1471,(R Z2430 u103 103),Z3327,Z1471⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z1498 u89 89),(R (R Z2456 u44 44) u64 64),Z3339⟩,⟨(R u12 Z500 12),Z1765,(R (R Z2697 u84 84) u124 124),Z3616⟩,⟨(R u32 Z772 32),Z2055,Z2841,Z3801⟩,⟨Z1102,(R u101 Z2316 101),(R u121 Z3132 121),Z1102⟩⟩,⟨⟨Z267,(R u90 Z1533 90),(R u57 Z2490 57),Z3425⟩,⟨Z609,Z1849,Z2753,Z3660⟩,⟨(R u1 Z823 1),Z2126,Z2888,Z3835⟩,⟨(R u7 Z1148 7),Z2344,Z3193,(R u7 Z1148 7)⟩⟩,⟨⟨Z334,(R Z1579 u27 27),(R (R Z2567 u52 52) u58 58),Z3477⟩,⟨Z682,(R u37 Z1910 37),Z2780,Z3715⟩,⟨(R u91 Z961 91),Z2188,(R u57 Z2925 57),Z3885⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2368,Z3237,(R u32 (R u20 Z1193 20) 32)⟩⟩,⟨⟨(R u1 Z389 1),Z1712,Z2620,Z3530⟩,⟨(R u71 Z736 71),Z2023,Z2802,Z3759⟩,⟨Z1041,Z2250,(R u121 Z3036 121),(R (R Z4144 u60 60) u124 124)⟩,⟨(R (R Z1256 u26 26) u27 27),Z2401,(R (R Z3313 u96 96) u124 124),(R (R Z1256 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u32 Z1503 32),Z2462,Z3380⟩,⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2703 37),Z3620⟩,⟨(R u12 Z776 12),Z2064,(R Z2856 u103 103),Z3820⟩,⟨Z1125,Z2325,(R u121 Z3142 121),Z1125⟩⟩,⟨⟨(R u66 Z285 66),(R u90 Z1543 90),(R u57 Z2503 57),Z3433⟩,⟨Z635,Z1867,Z2758,Z3666⟩,⟨Z864,(R (R Z2141 u44 44) u58 58),Z2906,Z3868⟩,⟨(R u71 Z1163 71),Z2348,(R Z3206 u122 122),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1594,Z2579,Z3506⟩,⟨Z702,(R u101 Z1932 101),Z2786,Z3722⟩,⟨(R u20 Z982 20),(R Z2193 u44 44),(R (R u57 Z2929 57) u58 58),(R (R Z3977 u60 60) u124 124)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2372,Z3253,(R u32 (R u20 Z1199 20) 32)⟩⟩,⟨⟨Z440,(R (R Z1734 u2 2) u33 33),Z2639,Z3540⟩,⟨(R u71 Z745 71),Z2029,Z2808,Z3763⟩,⟨Z1058,(R (R Z2272 u76 76) u124 124),(R u121 (R u91 Z3040 91) 121),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2409,Z3318,(R u92 (R u91 Z1372 91) 92)⟩⟩⟩,⟨⟨⟨Z141,Z1510,Z2481,Z3386⟩,⟨(R (R u12 Z567 12) u28 28),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2722,Z3644⟩,⟨Z799,(R u57 Z2076 57),(R (R Z2880 u52 52) u64 64),Z3826⟩,⟨Z1129,Z2333,(R u121 Z3150 121),Z1129⟩⟩,⟨⟨Z293,(R Z1550 u96 96),(R u121 Z2525 121),Z3439⟩,⟨Z652,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2765,Z3690⟩,⟨(R u90 (R u66 Z907 66) 90),(R Z2164 u122 122),Z2910,Z3876⟩,⟨(R u71 Z1171 71),Z2356,Z3211,(R u71 Z1171 71)⟩⟩,⟨⟨Z360,(R u32 Z1609 32),(R Z2592 u122 122),Z3512⟩,⟨(R u7 Z710 7),(R u101 Z1937 101),Z2792,Z3739⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z2203,(R u121 Z2939 121),Z4057⟩,⟨Z1212,Z2377,Z3260,Z1212⟩⟩,⟨⟨(R (R Z465 u2 2) u26 26),(R u66 Z1751 66),Z2644,Z3599⟩,⟨Z758,(R Z2034 u39 39),Z2817,Z3778⟩,⟨Z1076,Z2276,(R u57 Z3110 57),Z1076⟩,⟨Z1447,Z2420,Z3323,Z1447⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z1520,Z2485,Z3403⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z1839 u44 44) u52 52),(R u101 Z2736 101),Z3653⟩,⟨(R (R Z810 u76 76) u96 96),(R u121 Z2102 121),(R (R Z2884 u52 52) u64 64),Z3830⟩,⟨(R u7 Z1139 7),Z2340,(R (R Z3181 u58 58) u64 64),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u32 Z1557 32),(R (R Z2562 u52 52) u58 58),Z3449⟩,⟨Z674,(R u37 Z1906 37),Z2770,Z3708⟩,⟨Z917,(R Z2169 u122 122),(R u57 Z2921 57),Z3880⟩,⟨Z1182,Z2362,(R Z3233 u64 64),Z1182⟩⟩,⟨⟨(R u71 Z368 71),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2615 u52 52),Z3524⟩,⟨(R u7 Z722 7),(R u101 Z1941 101),Z2796,Z3754⟩,⟨Z1025,Z2219,Z2999,Z4106⟩,⟨(R (R Z1233 u84 84) u96 96),Z2388,Z3292,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z1755,Z2676,Z3612⟩,⟨(R u32 Z768 32),Z2051,(R Z2831 u39 39),Z3784⟩,⟨Z1097,(R u101 Z2307 101),(R u57 Z3117 57),Z1097⟩,⟨Z1473,(R Z2432 u103 103),Z3328,Z1473⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z1499 u89 89),(R (R Z2458 u44 44) u64 64),Z3372⟩,⟨Z506,Z1773,(R (R Z2698 u84 84) u124 124),Z3617⟩,⟨Z773,Z2056,Z2843,Z3803⟩,⟨Z1104,(R u101 Z2317 101),(R u121 Z3136 121),Z1104⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1534,(R u57 Z2493 57),Z3427⟩,⟨(R Z621 u5 5),Z1852,Z2754,Z3661⟩,⟨(R u1 Z825 1),Z2135,Z2894,Z3854⟩,⟨(R u7 Z1149 7),Z2345,Z3198,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1590 91),Z2568,Z3500⟩,⟨Z685,(R u37 Z1912 37),Z2781,Z3716⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2189,(R u57 Z2926 57),Z3886⟩,⟨(R u20 Z1194 20),Z2369,Z3239,(R u20 Z1194 20)⟩⟩,⟨⟨(R u1 Z398 1),Z1724,Z2621,Z3531⟩,⟨(R u71 Z739 71),Z2025,Z2803,Z3760⟩,⟨(R Z1046 u5 5),Z2251,(R u121 Z3037 121),Z4145⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z2404 u39 39),(R (R Z3315 u96 96) u124 124),(R u92 (R u90 Z1326 90) 92)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u32 Z1504 32),Z2464,Z3382⟩,⟨(R u12 Z548 12),Z1799,(R u37 Z2710 37),Z3632⟩,⟨(R u32 (R u12 Z777 12) 32),(R u57 Z2067 57),(R Z2858 u103 103),Z3823⟩,⟨Z1126,Z2329,(R u121 Z3143 121),Z1126⟩⟩,⟨⟨Z287,(R u90 Z1544 90),(R u57 Z2506 57),Z3434⟩,⟨(R (R Z646 u69 69) u73 73),Z1868,Z2760,Z3668⟩,⟨(R u20 Z865 20),(R (R Z2143 u44 44) u58 58),Z2907,Z3873⟩,⟨(R u71 Z1165 71),Z2349,(R Z3207 u122 122),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u91 Z1597 91),(R Z2588 u122 122),Z3508⟩,⟨Z703,(R u101 Z1933 101),Z2788,Z3724⟩,⟨(R (R u20 Z991 20) u28 28),(R Z2194 u44 44),(R u121 Z2935 121),Z4005⟩,⟨(R u32 (R u20 Z1200 20) 32),Z2373,Z3257,(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z1735 u2 2) u33 33),Z2641,Z3555⟩,⟨(R u71 Z746 71),Z2030,Z2811,Z3764⟩,⟨Z1064,(R (R Z2273 u76 76) u124 124),(R u121 (R u91 Z3041 91) 121),(R (R Z4162 u60 60) u124 124)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2411,Z3319,(R u92 (R u91 Z1375 91) 92)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R u32 Z1514 32),Z2482,Z3388⟩,⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z1818,(R u101 Z2729 101),Z3645⟩,⟨(R (R Z805 u76 76) u96 96),(R u57 Z2080 57),(R (R Z2881 u52 52) u64 64),Z3827⟩,⟨(R u7 Z1132 7),Z2335,Z3158,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1553,(R (R Z2537 u81 81) u97 97),Z3443⟩,⟨Z659,(R u101 Z1901 101),Z2766,Z3691⟩,⟨(R u90 Z908 90),(R Z2166 u122 122),Z2911,Z3877⟩,⟨(R u71 Z1172 71),Z2358,Z3230,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z362 71),(R u32 Z1614 32),(R Z2593 u122 122),Z3514⟩,⟨(R u7 Z713 7),(R u101 Z1938 101),Z2793,Z3746⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z2214,(R u121 Z2940 121),Z4059⟩,⟨Z1224,Z2382,Z3261,Z1224⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z1752,Z2645,Z3602⟩,⟨(R u12 Z759 12),(R Z2035 u39 39),Z2821,Z3780⟩,⟨Z1079,(R u37 Z2278 37),(R u57 Z3111 57),Z1079⟩,⟨Z1469,Z2424,Z3324,Z1469⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z1525 u26 26),Z2486,Z3408⟩,⟨Z599,(R (R Z1842 u44 44) u52 52),(R u101 Z2738 101),Z3654⟩,⟨(R u1 Z814 1),(R (R Z2112 u73 73) u97 97),(R (R Z2885 u52 52) u64 64),Z3831⟩,⟨(R u7 Z1143 7),Z2341,(R Z3183 u58 58),(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u32 Z1562 32),(R (R Z2563 u52 52) u58 58),Z3452⟩,⟨Z675,(R u37 Z1907 37),Z2771,Z3710⟩,⟨(R u20 Z921 20),Z2170,(R u57 Z2922 57),Z3881⟩,⟨(R u32 Z1184 32),Z2365,(R Z3234 u64 64),(R u32 Z1184 32)⟩⟩,⟨⟨(R u71 Z369 71),(R (R u32 Z1630 32) u64 64),(R Z2616 u52 52),Z3525⟩,⟨(R u7 Z723 7),Z1957,Z2797,Z3756⟩,⟨Z1028,Z2220,(R u57 Z3010 57),(R (R Z4111 u60 60) u124 124)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2389,Z3293,(R (R Z1234 u84 84) u96 96)⟩⟩,⟨⟨Z493,(R u66 Z1756 66),Z2679,Z3613⟩,⟨(R u12 Z769 12),Z2052,Z2833,Z3787⟩,⟨Z1098,(R u101 Z2310 101),(R u57 Z3118 57),Z1098⟩,⟨Z1476,(R Z2433 u103 103),Z3333,Z1476⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462620 ok2462620)
