import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 59927477755949) (lf 14967070875) (lf 3375461)) (node (lf 1543675923) (lf 483379) (lf 925801) (lf 131956428636256)) (node (lf 85837127663781805736230924) (lf 35738356244535) (lf 132506789224625) (lf 85837127663781805736230924)) (node (lf 11476967587) (lf 14362935495) (lf 3547567) (lf 11476967587))) (node (node (lf 13221601413) (lf 7449485359) (lf 69825364451359) (lf 3391859)) (node (lf 83572884127876) (lf 11437512780695877238806) (lf 7449960491) (lf 83572884127876)) (node (lf 4228112407) (lf 106115691405495) (lf 974935) (lf 4228112407)) (node (lf 94569275629730) (lf 1794253) (lf 3359011) (lf 94569275629730))) (node (node (lf 110512261243017) (lf 35737416622121) (lf 123709958095056) (lf 1245208)) (node (lf 963870386419851410) (lf 94905178124558541550665770) (lf 16175177901) (lf 963870386419851410)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 69826438225983) (lf 35736342749209)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 3473717) (lf 100617059377319))) (node (node (lf 1187857) (lf 106114751783081) (lf 131407277777095) (lf 109964048269376)) (node (lf 32437539397651) (lf 4362575917) (lf 140203773485287) (lf 32437539397651)) (node (lf 88521223381137) (lf 7121298999747529801888) (lf 70927023743073) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 14899929286) (lf 3178821) (lf 8560118009301034123400)))) (node (node (node (lf 10872832132) (lf 130303739125901) (lf 123709890977949) (lf 3539301)) (node (lf 10134659219) (lf 3691405347) (lf 7047028777) (lf 10134659219)) (node (lf 121506572181645) (lf 35738356211759) (lf 1085498367650955440) (lf 121506572181645)) (node (lf 2751766563) (lf 4899528773) (lf 3211535) (lf 2751766563))) (node (node (lf 1122313) (lf 7449468967) (lf 123710025162911) (lf 3424633)) (node (lf 47830433718291) (lf 104465954168998) (lf 1941613) (lf 47830433718291)) (node (lf 10805829787) (lf 106115691372719) (lf 7986798647) (lf 10805829787)) (node (lf 1368103) (lf 1679437) (lf 3375401) (lf 1368103))) (node (node (lf 95118293082253) (lf 62125695672361) (lf 123709823778976) (lf 102265856147496)) (node (lf 18143619751945) (lf 855787295844155546) (lf 69826572574827) (lf 18143619751945)) (node (lf 53330676293661) (lf 35738356162593) (lf 115457138711704186097745982) (lf 53330676293661)) (node (lf 127005875364007) (lf 62127843385361) (lf 3408183) (lf 127005875364007))) (node (node (lf 3288604689) (lf 97318390276241) (lf 127558852591782) (lf 131954281152576)) (node (lf 102815008792731) (lf 106115557187757) (lf 1144046262788374702) (lf 102815008792731)) (node (lf 123705863938193) (lf 869299194036617376) (lf 8657969217) (lf 123705863938193)) (node (lf 32438613270563) (lf 122060220711062) (lf 3162439) (lf 32438613270563)))) (node (node (node (lf 2483200005) (lf 6936768500368374268044) (lf 15101304989) (lf 3539303)) (node (lf 1220629) (lf 169328817618980) (lf 132506789404841) (lf 1220629)) (node (lf 8117414157133615939724) (lf 69823350956063) (lf 974899) (lf 8117414157133615939724)) (node (lf 3020234789) (lf 128107132035269) (lf 3178773) (lf 3020234789))) (node (node (lf 9740205143287027277828) (lf 11745452199) (lf 140202699579551) (lf 3539321)) (node (lf 10256777031044749778962) (lf 104465886920854) (lf 7584194637) (lf 10256777031044749778962)) (node (lf 10671579287) (lf 140200686117023) (lf 8523833403) (lf 10671579287)) (node (lf 56628003282983) (lf 14027432133) (lf 3195179) (lf 56628003282983))) (node (node (lf 112711552966797) (lf 62126769446953) (lf 1603340847951921220) (lf 117659019165736)) (node (lf 88520954912905) (lf 103366643761306) (lf 13503584177088541573166) (lf 88520954912905)) (node (lf 87046200935750735069642768) (lf 11806492703664571285536) (lf 17114710238) (lf 87046200935750735069642768)) (node (lf 1384489) (lf 132506252353741) (lf 3277117) (lf 1384489))) (node (node (lf 14026940557) (lf 132503030833297) (lf 7584161895) (lf 126457259802696)) (node (lf 102815008776339) (lf 12685107373) (lf 111225898279995991999184976) (lf 102815008776339)) (node (lf 123708011454617) (lf 4899512325) (lf 3227907) (lf 123708011454617)) (node (lf 129204361732267) (lf 794697) (lf 3195211) (lf 129204361732267)))) (node (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 69825498701915) (lf 3342703)) (node (lf 1946329093) (lf 169328817504276) (lf 131957033582760) (lf 1946329093)) (node (lf 2214846491) (lf 69823216705567) (lf 811059) (lf 2214846491)) (node (lf 368677) (lf 1044945627757707400) (lf 3490077) (lf 368677))) (node (node (lf 110511187370117) (lf 16040452263) (lf 6510338081) (lf 3359103)) (node (lf 118208171548823) (lf 106115288604825) (lf 16175177963) (lf 118208171548823)) (node (lf 14966579351) (lf 140200551866543) (lf 1810621) (lf 14966579351)) (node (lf 10847144907794660253730) (lf 13758931085) (lf 3326257) (lf 10847144907794660253730))) (node (node (lf 1302673) (lf 91882494582086001678942224) (lf 1892455) (lf 1490998)) (node (lf 828746454143238280) (lf 35738222026781) (lf 132507192090799) (lf 828746454143238280)) (node (lf 123705863954589) (lf 106115691389105) (lf 140203706269886) (lf 123705863954589)) (node (lf 128104447402149) (lf 132505178546321) (lf 3408193) (lf 128104447402149))) (node (node (lf 11879587985) (lf 132504104607889) (lf 62129454243913) (lf 1884262)) (node (lf 1286173) (lf 12953559197) (lf 132507192107241) (lf 1286173)) (node (lf 2617548835) (lf 13691822212) (lf 3350935) (lf 2617548835)) (node (lf 837765199746654370) (lf 6376087579) (lf 3359067) (lf 837765199746654370))))) (node (node (node (node (lf 1204357) (lf 90673421238059478307651620) (lf 122060556427418) (lf 3391845)) (node (lf 1812111379) (lf 417827) (lf 7584161833) (lf 139653412798566)) (node (lf 103914654638235) (lf 35738356244527) (lf 1085498367919587536) (lf 103914654638235)) (node (lf 11476983971) (lf 15436677319) (lf 3211529) (lf 11476983971))) (node (node (lf 11074183301) (lf 4228243499) (lf 123710025195735) (lf 3252619)) (node (lf 85771907383428) (lf 105015777091735) (lf 16040960235) (lf 85771907383428)) (node (lf 6375596055) (lf 106115691405487) (lf 974903) (lf 6375596055)) (node (lf 92370051022980) (lf 1925325) (lf 3211559) (lf 92370051022980))) (node (node (lf 756688309946753156) (lf 62126769446959) (lf 123709958095008) (lf 131951596797976)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 132507057627309) (lf 1253401)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 115457138711704186634747998) (lf 53330676293663)) (node (lf 127005338443943) (lf 1712209) (lf 3506485) (lf 127005338443943))) (node (node (lf 2214731785) (lf 132503030849705) (lf 131407143297191) (lf 1572928)) (node (lf 50031738724379) (lf 4362575901) (lf 140203773485231) (lf 50031738724379)) (node (lf 106113677893785) (lf 869299194305118384) (lf 70927023743041) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 122060220711062) (lf 3195205) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 130304007577765) (lf 14832853149) (lf 3359079)) (node (lf 10403094675) (lf 3691405331) (lf 7584161833) (lf 10403094675)) (node (lf 6936696433977169445004) (lf 35738356211743) (lf 1085497268139327664) (lf 6936696433977169445004)) (node (lf 2751766563) (lf 40136939708425) (lf 3244303) (lf 2751766563))) (node (node (lf 22541666164741) (lf 11879702699) (lf 140202833862815) (lf 3449251)) (node (lf 47830836387863) (lf 104465954168982) (lf 7584194667) (lf 47830836387863)) (node (lf 10805829783) (lf 106115691372703) (lf 206716776923240) (lf 10805829783)) (node (lf 30239321546787) (lf 5436448837) (lf 3408169) (lf 30239321546787))) (node (node (lf 112711552868493) (lf 62126769446957) (lf 843875) (lf 105564391079976)) (node (lf 2214797333) (lf 104466222637226) (lf 69826572574823) (lf 2214797333)) (node (lf 35736342700049) (lf 11806492703664705601584) (lf 115457138711701987074490430) (lf 35736342700049)) (node (lf 819750800968704162) (lf 62128917192721) (lf 3424567) (lf 819750800968704162))) (node (node (lf 5436219409) (lf 132503030833321) (lf 1071984270166769830) (lf 139650862661696)) (node (lf 120407194837147) (lf 106115557187741) (lf 1144045712696983726) (lf 120407194837147)) (node (lf 123708011454621) (lf 869298094524989600) (lf 8657838145) (lf 123708011454621)) (node (lf 10994736874783114616866) (lf 794711) (lf 3211591) (lf 10994736874783114616866)))) (node (node (node (lf 4630683653) (lf 8707709976289488486564) (lf 14832738461) (lf 3162479)) (node (lf 1677893651) (lf 169328817618964) (lf 128108608430249) (lf 1677893651)) (node (lf 8117414155484147122316) (lf 34638576148527) (lf 1007715) (lf 8117414155484147122316)) (node (lf 2751766533) (lf 1044949476249747652) (lf 3211543) (lf 2751766533))) (node (node (lf 84122371432581) (lf 12819226795) (lf 1144037465621479582) (lf 3187075)) (node (lf 100615582834835) (lf 106115288719529) (lf 7584194605) (lf 100615582834835)) (node (lf 12819095707) (lf 105015911309487) (lf 8255266875) (lf 12819095707)) (node (lf 56628540153895) (lf 14832771277) (lf 3309867) (lf 56628540153895))) (node (node (lf 918820095555379332) (lf 62125695639569) (lf 1603340847951921188) (lf 123156577386536)) (node (lf 6789122479188201341064) (lf 104466155389082) (lf 13503584176538450182190) (lf 6789122479188201341064)) (node (lf 87046201075363972919787536) (lf 106115691421881) (lf 17114710206) (lf 87046201075363972919787536)) (node (lf 10920940892388331929636) (lf 123709085556881) (lf 3277119) (lf 10920940892388331929636))) (node (node (lf 10805715081) (lf 106114751733905) (lf 860263) (lf 131954818023496)) (node (lf 120409073868947) (lf 12685107357) (lf 111225898279995991999184944) (lf 120409073868947)) (node (lf 123708011454609) (lf 1459208065542299652) (lf 3252619) (lf 123708011454609)) (node (lf 102815948431523) (lf 794649) (lf 3244363) (lf 102815948431523)))) (node (node (node (lf 13221568645) (lf 3288719403) (lf 69825498701911) (lf 3441009)) (node (lf 10182728842672787832836) (lf 1499191) (lf 128108541313192) (lf 10182728842672787832836)) (node (lf 2214846487) (lf 69823216672815) (lf 13651140118577370775602) (lf 2214846487)) (node (lf 303109) (lf 1044949476249747592) (lf 3440927) (lf 303109))) (node (node (lf 92919001391241) (lf 16040583343) (lf 53332689952801) (lf 3383707)) (node (lf 118209782161559) (lf 101717040758936) (lf 132507057873069) (lf 118209782161559)) (node (lf 14966841503) (lf 140200551866527) (lf 15839494332) (lf 14966841503)) (node (lf 10847144912193109418018) (lf 15906611405) (lf 3375413) (lf 10847144912193109418018))) (node (node (lf 1433745) (lf 97318524526761) (lf 108203214782563847118798918) (lf 1523770)) (node (lf 828750302635278472) (lf 4094124077) (lf 140203907735783) (lf 828750302635278472)) (node (lf 106113677910169) (lf 106115691389089) (lf 8658083953) (lf 106113677910169)) (node (lf 6789194545579406164104) (lf 132506252353681) (lf 3440961) (lf 6789194545579406164104))) (node (node (lf 14027071633) (lf 8855234388183685070992) (lf 62129454243881) (lf 1966192)) (node (lf 33537051025429) (lf 12684992669) (lf 132507192107217) (lf 33537051025429)) (node (lf 2885984291) (lf 1630279) (lf 3449251) (lf 2885984291)) (node (lf 1053937981860438178) (lf 104576584825608357357961242) (lf 3318163) (lf 1053937981860438178))))) (node (node (node (node (lf 1335429) (lf 130304007577771) (lf 1810525) (lf 3424613)) (node (lf 5570207763) (lf 417811) (lf 860233) (lf 5570207763)) (node (lf 121506840682651) (lf 35738356244511) (lf 1085498367919587504) (lf 121506840682651)) (node (lf 93469629776035) (lf 15436792007) (lf 3227913) (lf 93469629776035))) (node (node (lf 13221798021) (lf 7449468971) (lf 140202833862875) (lf 3375481)) (node (lf 1237015) (lf 105015642742935) (lf 16040943787) (lf 1237015)) (node (lf 6375858207) (lf 106115691405471) (lf 8523800679) (lf 6375858207)) (node (lf 94569074278532) (lf 1925339) (lf 3309863) (lf 94569074278532))) (node (node (lf 900812294115631236) (lf 35737416605737) (lf 1013431976714698912) (lf 1277980)) (node (lf 1677910037) (lf 94905178115550791936065562) (lf 15906480301) (lf 1677910037)) (node (lf 35736342732825) (lf 9371806279240076607646) (lf 115457138711704186634747966) (lf 35736342732825)) (node (lf 127005875314855) (lf 62128917192781) (lf 3522869) (lf 127005875314855))) (node (node (lf 3288473609) (lf 132504104607919) (lf 130857454854342) (lf 117660629778496)) (node (lf 32437673615379) (lf 4094009373) (lf 140203773452463) (lf 32437673615379)) (node (lf 123705863938201) (lf 869299194305118368) (lf 70927023611969) (lf 123705863938201)) (node (lf 1400875) (lf 14899929238) (lf 3227973) (lf 1400875)))) (node (node (node (lf 1409359877) (lf 130304007577741) (lf 15101305037) (lf 3408231)) (node (lf 10403111059) (lf 3959840803) (lf 7047028777) (lf 10403111059)) (node (lf 8117288054694580748428) (lf 69823350956087) (lf 1007735) (lf 8117288054694580748428)) (node (lf 303139) (lf 44535120437257) (lf 3260687) (lf 303139))) (node (node (lf 22541666230281) (lf 12819243183) (lf 140202699612375) (lf 3473785)) (node (lf 47832446984211) (lf 101167352037526) (lf 62129722712109) (lf 47832446984211)) (node (lf 12819112095) (lf 140200686117047) (lf 8523833451) (lf 12819112095)) (node (lf 56627600613411) (lf 7315529805) (lf 3457321) (lf 56627600613411))) (node (node (lf 95118293049477) (lf 62125695672337) (lf 876643) (lf 109962437656616)) (node (lf 2214797321) (lf 104466222637210) (lf 62129856897071) (lf 2214797321)) (node (lf 53330676293657) (lf 11806492703664705601568) (lf 115457101795695841518534718) (lf 53330676293657)) (node (lf 1035923583082487970) (lf 12396644407632368042000) (lf 3522871) (lf 1035923583082487970))) (node (node (lf 10805715085) (lf 106114751766673) (lf 130857387475110) (lf 1638472)) (node (lf 102814874558611) (lf 12953559227) (lf 1974385) (lf 102814874558611)) (node (lf 106113677861009) (lf 1613893) (lf 3162371) (lf 106113677861009)) (node (lf 10994736881380318609451) (lf 712777) (lf 3227975) (lf 10994736881380318609451)))) (node (node (node (lf 4630814725) (lf 8707709976289488486540) (lf 1008927827197264028) (lf 3285391)) (node (lf 1946329107) (lf 169328146415636) (lf 132506789159081) (lf 1946329107)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 1007667) (lf 8117414157133615890572)) (node (lf 335909) (lf 936859236700815496) (lf 3195163) (lf 335909))) (node (node (lf 92918464454789) (lf 16040452267) (lf 1144036915530088606) (lf 3219847)) (node (lf 118207768879251) (lf 106115288719513) (lf 62129722466349) (lf 118207768879251)) (node (lf 14966579355) (lf 105015911309471) (lf 1941725) (lf 14966579355)) (node (lf 56628540137507) (lf 14832738501) (lf 3522861) (lf 56628540137507))) (node (node (lf 918828892453707908) (lf 62126769446929) (lf 1603338648525766692) (lf 1409068)) (node (lf 720660063086346376) (lf 1548349) (lf 132507192090855) (lf 720660063086346376)) (node (lf 88521357631641) (lf 106115691421873) (lf 17114579134) (lf 88521357631641)) (node (lf 10920940888539839889416) (lf 132506252353737) (lf 3350935) (lf 10920940888539839889416))) (node (node (lf 11879456905) (lf 132504104607913) (lf 7047274537) (lf 1753174)) (node (lf 981871590655615122) (lf 106115557073053) (lf 111225898279995991730552880) (lf 981871590655615122)) (node (lf 7084274890716363292816) (lf 112713432342661) (lf 3285391) (lf 7084274890716363292816)) (node (lf 129205167038635) (lf 598041) (lf 3260747) (lf 129205167038635)))) (node (node (node (lf 10000375941) (lf 3288719399) (lf 69825498701855) (lf 3457393)) (node (lf 86321931657363) (lf 11437512784544503578662) (lf 131957033337000) (lf 86321931657363)) (node (lf 4228128799) (lf 69823216672799) (lf 1040503) (lf 4228128799)) (node (lf 95119098552483) (lf 1044949476249731208) (lf 3178785) (lf 95119098552483))) (node (node (lf 110511187435657) (lf 1450033) (lf 106390194929471084095471648) (lf 3441023)) (node (lf 118209782145171) (lf 105565532782744) (lf 15906726061) (lf 118209782145171)) (node (lf 1318945) (lf 140200551833775) (lf 2089087) (lf 1318945)) (node (lf 100616656707747) (lf 14832738445) (lf 3391797) (lf 100616656707747))) (node (node (lf 1433759) (lf 106114751783085) (lf 108203214782563847118798886) (lf 123157785346106)) (node (lf 828750302635262088) (lf 4094124061) (lf 132507192058031) (lf 828750302635262088)) (node (lf 123705863954585) (lf 106115557171377) (lf 8658083937) (lf 123705863954585)) (node (lf 8560118009301034123428) (lf 1080978823225868432) (lf 3522881) (lf 8560118009301034123428))) (node (node (lf 14027202705) (lf 8855301943827497287824) (lf 7047274537) (lf 2080894)) (node (lf 33537319477269) (lf 864795044787617948) (lf 132507191877809) (lf 33537319477269)) (node (lf 87650737709102135901454371) (lf 179226167279687) (lf 3482023) (lf 87650737709102135901454371)) (node (lf 1053944579064422562) (lf 14967087323) (lf 3490145) (lf 1053944579064422562))))) (node (node (node (node (lf 1335443) (lf 95119232770189) (lf 15101305051) (lf 3457381)) (node (lf 1812127763) (lf 3959873587) (lf 860201) (lf 1812127763)) (node (lf 121506572230805) (lf 69823350956091) (lf 1085498367919390896) (lf 121506572230805)) (node (lf 1351717) (lf 1646665) (lf 3162383) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 140202833862871) (lf 3408249)) (node (lf 30238247673875) (lf 855785096552431766) (lf 130857723322538) (lf 30238247673875)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 8523800631) (lf 86441664369572614550798358)) (node (lf 94569275629700) (lf 15705260236) (lf 3326247) (lf 94569275629700))) (node (node (lf 1155085) (lf 26941055115281) (lf 123709957996704) (lf 123155772080156)) (node (lf 1677910025) (lf 105016045559979) (lf 1957999) (lf 1677910025)) (node (lf 35736342732817) (lf 1581121) (lf 115457138711704186634616894) (lf 35736342732817)) (node (lf 127005875298467) (lf 62128917192777) (lf 3359031) (lf 127005875298467))) (node (node (lf 5435957257) (lf 106114751766697) (lf 130857454854310) (lf 123158187999296)) (node (lf 10404368998033204142098) (lf 11658630518499585654812) (lf 1080995317913796782) (lf 10404368998033204142098)) (node (lf 106113677893777) (lf 869299194305052832) (lf 8657969249) (lf 106113677893777)) (node (lf 32438747504683) (lf 14430027926) (lf 3293509) (lf 32438747504683)))) (node (node (node (lf 4630585349) (lf 130303739076749) (lf 123709890863261) (lf 3457383)) (node (lf 84672462880915) (lf 4093943829) (lf 132506789404873) (lf 84672462880915)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 974947) (lf 8117414157133615939732)) (node (lf 3020234789) (lf 4899512329) (lf 3326223) (lf 3020234789))) (node (node (lf 40134926082057) (lf 16040468655) (lf 122610245099679) (lf 3506553)) (node (lf 47832447049751) (lf 855785096552431766) (lf 7315742765) (lf 47832447049751)) (node (lf 14966595743) (lf 140200686117039) (lf 8523833435) (lf 14966595743)) (node (lf 30239724216359) (lf 7315497029) (lf 3522857) (lf 30239724216359))) (node (node (lf 112710479093893) (lf 35737416572945) (lf 811043) (lf 1376296)) (node (lf 88520954929289) (lf 855787295844155546) (lf 69826572574767) (lf 88520954929289)) (node (lf 53330676293649) (lf 11806492703664705503264) (lf 140203773386943) (lf 53330676293649)) (node (lf 1035927981531652258) (lf 132505178579145) (lf 3359035) (lf 1035927981531652258))) (node (node (lf 11879456909) (lf 132504104607917) (lf 1908841) (lf 117661166649416)) (node (lf 120409073885339) (lf 103916399599773) (lf 62129856946225) (lf 120409073885339)) (node (lf 123705863905425) (lf 5167980613) (lf 3195139) (lf 123705863905425)) (node (lf 102816082665643) (lf 712729) (lf 3342663) (lf 102816082665643)))) (node (node (node (lf 9463472261) (lf 8707709974640019669132) (lf 1826911) (lf 3309935)) (node (lf 1946361877) (lf 1387141673934684180) (lf 131957033582792) (lf 1946361877)) (node (lf 1302559) (lf 69823216705583) (lf 811091) (lf 1302559)) (node (lf 2751766533) (lf 8560226109437932765320) (lf 3244315) (lf 2751766533))) (node (node (lf 92919001325701) (lf 12819226791) (lf 1843297) (lf 3416479)) (node (lf 100615985504407) (lf 101717107875993) (lf 7315497005) (lf 100615985504407)) (node (lf 12819095703) (lf 140200551866551) (lf 1941693) (lf 12819095703)) (node (lf 56628540203047) (lf 15906480325) (lf 3178801) (lf 56628540203047))) (node (node (lf 148437157003280) (lf 91880723694654925561987088) (lf 1603340847951675428) (lf 123156845821996)) (node (lf 828750302635278484) (lf 4362575931) (lf 140203907735787) (lf 828750302635278484)) (node (lf 106113677910173) (lf 106115691421857) (lf 140203706269886) (lf 106113677910173)) (node (lf 10920940892388331913224) (lf 123709085524113) (lf 3375425) (lf 10920940892388331913224))) (node (node (lf 14026940553) (lf 132503030800529) (lf 7584161895) (lf 1835104)) (node (lf 981886983952621714) (lf 12953559213) (lf 111225898279994892218925104) (lf 981886983952621714)) (node (lf 8265006124671624773776) (lf 13691846853) (lf 3293443) (lf 8265006124671624773776)) (node (lf 129205167055019) (lf 1794139) (lf 3244369) (lf 129205167055019)))) (node (node (node (lf 11074117765) (lf 4228259887) (lf 52232909938719) (lf 3482023)) (node (lf 86321931657349) (lf 11437512784544503578646) (lf 1925227) (lf 86321931657349)) (node (lf 6375612447) (lf 96114251522628260181950494) (lf 974951) (lf 6375612447)) (node (lf 95119098552453) (lf 181426532859980) (lf 3277089) (lf 95119098552453))) (node (node (lf 110512261177481) (lf 35737416622125) (lf 123709890896033) (lf 105563317338136)) (node (lf 963857191877664914) (lf 1531963) (lf 16175177933) (lf 963857191877664914)) (node (lf 35736342749213) (lf 140200551833759) (lf 69827243663455) (lf 35736342749213)) (node (lf 127004935774371) (lf 15906480269) (lf 3424565) (lf 127004935774371))) (node (node (lf 11678236816) (lf 132503030849709) (lf 108203214755541699262988326) (lf 131953878499386)) (node (lf 32437673631771) (lf 33539064438813) (lf 140203907735727) (lf 32437673631771)) (node (lf 123708011454623) (lf 106115557105825) (lf 8658083905) (lf 123708011454623)) (node (lf 8560081976655523119240) (lf 122609976533143) (lf 3547567) (lf 8560081976655523119240))) (node (node (lf 7674638256168252833928) (lf 450611) (lf 57731273269289) (lf 131955757547606)) (node (lf 51131384569877) (lf 1564735) (lf 132507057856721) (lf 51131384569877)) (node (lf 11208532131) (lf 127008023060679) (lf 3514795) (lf 11208532131)) (node (lf 1417261) (lf 14832853147) (lf 3514795) (lf 1417261))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ea2cac419083a17c20f5c02b03a9000600085b303d5039e073859501611e46293829c8eaf121c32946fd89c2129a375c2690dd518ee19082e9056a0d843a080b7055518de13382b906c118d63ba83a68c6716f42e442d3866e0b4a311c03d07b201fa310c0ef0ea5187e14182850ae517ee2fd82cc8c3b0cdc1654613806a01fa164c2e904ba09b435f82c900bd183e13f829e8bf703cc00445f983ea0e9a2f6c2150bd312ec1d345d585de1bf22dcc5d50b71169e2ea85a6800317ec00045e78bf6179a2f1c6230bd915be31a856e8bbf18d42f140578c66015a2dac6330c2516be31985e88b43177c2d7459b8bbe16d228dc6370a35162e30f861c8b0f187c30743fb8c760fea0bec63b02f9146e310851a87f717e41fd417d8b4205f2093c59b024d015e2c380568aef162c02b40018aee0002381c2ef0e051b6e15b86da87bf005c1ef43bf88260efa357c51f0d5d06de29481b68ea70c843ab4731897a1cc2383c4730e0d1bfe14386fe8d730acc35c41c38922070a393c2350ea5041e08387268f1f132c3c6c44b08b91e2e21384428b1b163402b456f8ade00023c4c03503b5173e31d85ce8d7b01e435e47878a32114a3c2c5190529097e138825f00bd1a760f982ca8b2f00f434e457181ce00042b885968f0718e4312478187fa15521ddc3bb077a08523bfc4df0a0d1df605d83e28ef7122c3874779808203723bbc2ef0eeb07d4165476987660eec28346a185d61da419382eb0d421c522cec0570b0e18cc2ce4773898e141230ac02901a9163630a858c8ee3061c0ef476f84fe1caa34ec3d90d391db6024810a8ed70bfc1b34769864e0d9a3b3c48f09b614223b2c2b906d51b6e15582a9016e1b6a251c5090a160eec25183a68ec70ff41f04761876a0ecc1c9475f86560ca402f475d84fe1a7a35ac2730d690cfe19e833f00bd1d6e05d80da8eb300ec03f475785d60b323aac48b0a551d4e25281fa8ea306740f98210837f06740df81f30309070e0e184dd08cd1d3e024874e8e071bf4381874f82c204522b6c6330ada00022f2c6230bc91d3610e84f28e9701040f045858c461612153c2b3054d1d2613383628d2f1a5c1a64747832a120c0eb45ab889611d439485ab08a51d1614082d705251d0e13f82a08d770ab415582370d751ade0ca86c88b5b1adc2d642c981d20b223a0c26d04ba017a2dbc5b700ad16262c480568e7f112c22d46918d220a5a39ec13501ed15f62be85ac8e67131439945f3838a0aa21cfc5f3073d16ae30185aa8e7702ec1f3473981761cde15b82aa8e6b024408a46c38d861c221dfc2f902c614ec1df81148beb09d428540cf819e076a2bac39f0aea17d2399c05104310c4e0d7831305391cbe16d872e8e630bc40fa82168e5f0a0434f46a382ba1a8a396c0bb05591cae29481b305391ca623a81b303a511fe0d9847f03a91a263448290834f0c8416641a1834200140d3472781160ffc07a45d382da09cc15c8368863f015c18f858d0c2a174a2c8c12f00f2017a04dc001013615b431985908e4b135c391c4b90a051c8626a84648e3f108c1f0471d816e017a131c26300bd1c6e1bf84648e33136c0e284668e2f001c05143df803a008406a83df07291c5613c826500bd1c4e1ec805e8e2302ec1f2470f8ab61474295470d80f208bc02f470b81761b2a384c28105ae0a42383c44b08a5152e1c28493070115262a5850d0a911c1629882c08a23144428a85468e07012437e47018d220a4237fc527062a0a7a37ec59900be1bee0748335059916660f785988df3132c27846f786fe0fa22ccc333059515fe2bf85988deb0ce419d805e8de7109c2aa46f183e60b4235fc3230d7d1bbe0f7832305951bb616682d10dab04b436a46eb84b6017a374c4df0aa51b9e19c82ca8dcb0f540b2841108911b8e30386c68d0315ac2b486808dc30cbc198805e8dbf07840bf81e28dbb0c8415546db8382017a36cc2f305991b5e19b82aa8dab08cc02f46d18a461b42369c6890a551b4629586890d911b3e1a886b105311ace13586b28d9b136c2a946078c0e14ac2be862c8d970dfc1f345dd8bba0d42364c27f05291b1e225847308a91b1619685528d57147c35546c38d221152360c27f05391afe192805e854f070415346bd845a1aee096805e854f0ca415346b984c207040f046b78afa170235ac26100bd180e31b8602834b078c0f0817f03491a661cd839907620de22eec5dd0d3214aa359c4c10a1516562c986350b291ac62de85d88b6318d42d846af88e615ac29546ad87aa0e6a355c5670d5311dc295462b87aa1122302c62b0c091a9e2e385a88bff04d407a45fd862a151a2f8c057073e162431a85f08b9b17fc2fe45818b02173231cc63b0c7118a631586288d4b182c31245cb8c7a18ac2e545c58b021712351c16f00bd1a8607482cc8b1f17bc2bcc0570af2163a34fc18f05211a76024807e8d37066414846998b0218c20fec1950521060610c8215030207f2305c63b0c151a5e2eb85c78c76171a34ac6290c56176a349c00100ae15bc31a85888ae700042b8c5730ae11a462e0868f8c3e181a346c27f05251a2e2c085dc8b7f00041cf85710c4617ca2bdc57b0b7d1a2631385bd8c6e16f22dbc5870c6616da266c491038a07820dbc1b7099a1172337c3eb07e219ba343c67507d619da342c24b0695) (q (ReplayFast.packedGroup 6 0xb9c105819d030e1d44276867d0a3a1c3c31286310c4e18b416586390d161714301858b05fe1af4116834f04fa01f43c283a7094e131c2a2843b0a2a19dc14a84110e6915d6173819d0c9d0b9e17786f103e606143e1821681d71d4427682ef0de207cc0c281ff057e19ac16582d105fe04cc1a1864b0f86085411e86bd045a09f403e84810a3a03e40ca852b0c4a18c4313862d0c721714301858b0f561e141d380eb09e6151425885150a5e0a442ba85d105cd1e1620983c10f0a04523a8c2ef0de207cc0c282c90d131f0c10a418585de061434e45ed8fae09fc34443438dd61d42107c1f305de0b2c1688133030a1bc412f85ec830b07cc37882ef00a201241d386bf0dea0b4409985d50686061411d820f094d17b610a84c30bd9212e04b81450d9d212618a87908c3f026430f46f185de03bc37848478d1e1c1a422c0ef0221210e25c853a8647013410c41f7864607dc165484186d60d9413c86e0907f07bc108483d81de0b322cec5f9042906260c981890ae50aae15a82aa82a316740a8459588ea16523eec5270fb91656225852903661adc2c3845e897707d425d84d5094d15862b08594825712440954833856620ca066c1d101991f5e291852a8f370a043eb478984d21e222b1c5630f351c6e247871a8f8712f43e1483b81da002241cc3fd086920de0fa82d0906b003404d46978d2e1b023f4c0590076030606080da86e30dc40cd84548bf70bec25e853a83f703cc0038003074a17ec0fd82d08f13067c3c447db89521fa220dc41b08321f6a419c82b0fc21d7a418c1c106660aa2417c2f9105b104c29d4471833212cc238474985ee1d22415c36306ca09843b340bd817a0fa2348c2ad026e0aa219ec3370aa50b4e25981990d2211c2046c08d05a502fe0e0833d055100d61348035033e078a046c08d017d20a6331824b0ca907ee11981fa904f0cbc374478f8a4e1eec2c4841d0a8d11c6225847108a50d26292878e843701040f1414f829e0d24160817b04361a4a05fc131017d209626a846c808b011406d401981ae006406d42978f0e0a5a00dc01b06f1068e00180070345208e1d284a505a2023407a446b812e190211bc49306fe11aa0c2c233046e0612410c2df0585022e0458402903f0654142809305291f2e05982ac889b11343e5481d8572206e13982610ebe017c157c0b7055d1c4e3fe86cd0e2a0cbc389478586da02443c284548adb15b42f08372903313941978552902f06a40ef4815856e02dc06d412b856e07140f080dd01b204ac13148138442087422e4811838a0adc154480f838a0adc396480d8a1e146424381950d1214aa405c18d0336187c2b78809812a0a4a403c2910a321152402c18d0ae5200e0ca84568ecf059c3b3471b89aa1c6a400c4d508cd1d9e0ab805e8e271d9c3fe871280cf019403384f68fff058c3b247fd89b6154409d85528ff7147c23e852a8ff309fc14847f7835e06ac34947f5884e0f823f9c5890aee15bc30f809305251fc63c382908fdf120c0ca81d28fdb061c14c4479878e11e437c47eb88e21494265873e8f1f11c43c747e986da11423d7c3b506f11e6625587ae8b2b132c3cc85490a5a16522a1c52f0a851e7e0ca879e8fcf12cc27947e584fe07f23f1c14d069d1be62b086f88fc3059c3efc27306d509de07682cc84c709dc13147dd84fe0c3414f47db86fa178c1cf458f88ba116c0d8858f06f91f6636982928faf025c16e82928fa314542a244af856a1d7c15482ab03921c7220fc4af0fa102ae1cf841f0aed02a605580a90d2516ae0c88249096616aa144c289051615ba271c4e30aa51f56263845a8fa709bc17a83668fa311343ce47cf89b2141a08cc30502320d32114c2290442074a08cc11905850c4e14383128f9b135c2a847cb873e113c2b9424184820c3c1a547c9891e071c23341f183e2129a3e2c3150a891f0611e84f28f7f0fd433644c9899215123dcc44f0f711a5634a834a8f6b052c2bb402b8056065c0eb40eb898e129a066c65b090e190407580cd0cf60fd41f9866d0de718ac33b40cd8f6a19f4066866305ee0be432a8645031e025c368865907e60fbc19686770de619d2075c53b095203ac33d84c10caa06443e2872e81d714ec32087bf019a198c140870f0c6217143978655098a12f40ca8291052a0b74048864501d604541b387c106d51efe29d84a90c8219f40ca80cd0cc61f143978655098a12f41408291052a0b7404887bf0c8903360ca82510e120b5c2e085bd0afa17643a380cd06a11ed628e852b0c621a2c2e287b50e5e198c3e3c2f70ca91ed618382510f691f162e085bd0d1e189c229850f0a551efe08a80eb0f7d091e12381d68f8713141d347c1857601243af47bf80921b841b347bd85fe154a3ddc31d063616223dcc18b08a51ede0a4834c8f6b0b5c1a547b382820c141a647b184820c0c1a5411d823a047c2a347a78a6210743d347a385ae1e8a3d7c4b1073d1e6e183879a8f5b0bdc3d240eb841a1d0408880eb074d1eae255844d08a510ee27a843b0a911ea626484ab09e51e9e18c85468f4b0dac1b2832b0e811e8e3a283070f4516b62d681d68f471ac41a645878b0e17023d0c30f062215da3cfc44b08ea114a3cec19108a51e6e29887998a4a132c2a247978a5206cc23a844b08bd1e56099813b08051e4e17b85b38982) (ReplayFast.packedGroup 6 0x1a1433d415582aa176c31486ae82ab03ac00486a3006e067c026886b01aa04f40aa834f00be08f441f43f981de102c20140e788e61cfa043c2d70a6209fc18685c70b9e18e43ee82c30f4e151c04383f901cd19ae18686250c62171c34585c50cd60d2c3fc81a9047a1dc22b2c2f30ac91a6612d883e8017002c33b468985961a2416845b385f616ca344c13301e9172e29886890b96151a333c4b9074d19760768837074d002e00586628caf06cc3c6465383661a22005c00b0c9d191e3e8829c842f085c1a6400b8016157434f86310eed002e005864483271a64012c0250731002e343864f006615740f9800b0a55027e04f875080170c3431285c70c62171434580c303261f743608879011e1adc0d586550102026c075800b001100ce0198658811f027404745d5830e1ca2047c0b5011d1596077887a84830a641b88283050a026a019c0330cf9053e0cc8298806719dc331814f0066203c343414f8aca00cc15b868701761cec156837b0352053a031c49500c5053e33c844b08e614ac352845e80c70f641cd4033829e199c2af80330eae14aa019c6670abe194c06186250c62173c34585c50b42062432387b10cba0bcc37d80630cae166407585d50d46090401940638cce194c3ab8062829f053c343470b8c6214aa0a7c14f0e1619e20a1c6310b8a1d140a187088eef07cc295469f8b8a1a2c0c44615890e14aa19ac0e910f9053e061814f0ca6199c30a814f0cce0cd4329855f08fa030c3fd86310d1617142d081890c8e018c35180eb0cad0cd632980c3066a185632e855f0ff6189431885cf0d1617140c487b0866b194c2af847d01861fec318868b0b8a16840c4864700c6195c07582ef048217542cc86fb006705843b680dd00660022120c2ef0baa166437d81610e9e1db4205841300120e9c019887105461dda0c4c2e304820624142880884830904437834d10e60d42199c3eb0ce9036605d80d901ae01cc35d414f829e198a158c3af0ad9053e327814f0aca1fec0c9c6310b8a1a2c31285cf0aca21540c9414f8c9e053c23e85650ff618c42e285a105621a2c0488565109219140a4834d05260d44142887e8563030c07c86a301d6195417082b0829f053c05d8686856309140c7869f03ae0a6414182851069053e0a7856508fa1fec318868b0b420ccc343856508b21954178859905620bfc19a83e70706215c06a813d10920d320a7c459029d0cce122818f10ea075c09e8614829f1a1c0a78877066a0ccc02f885710d10ac617882b090eb0b8443a478b8f161eda442c19d0dd6076a441c1c103b522061a6834b00d208fc0a840d3806e027c42f80d302aa017a0a1c01105ae0a0418385310aca189431885cf0d160b0c3db81430695217e01d816101a514fe0aa885e88bb144c29f845c90fb055408540638abe0b841228879031e21d4120831103ae018c0a847b18a620a0416b87b70f6204640a8830700d20d2a43bc2f310fa21da158c2b110ed21fe0c4887290fb0bcc158476d81da1db402f42b18562060c165487b8816043a43cc2e1048a0d2a43bc2b1059608c40e64875848a0d42439c24f0f4121be09f81470aed06260c4861f8c3e0a42424c2e30c89064e0c9864e8feb013400441938cb60a0429883070f6e1c243a282c30696064c0a1404f8826013c08a478b8d621c22351c09d013e0022290c5210a3e19e2047c0ed011d050e04181428a4321bc3fa88490a42109c2a884e109ca1a8c3c58407081a0e9a290c5210ce921c604f886890df1a1c29186770cb21fd4385c70b10db0fc4336486b813e00cc434c16101a91fd63fa8640903b071440e43ff80920ffa433c2790a1521960e2881d03c1218e0b6815b00bd1b7605d86dc90c310b42a843098612090c1a5485f82c2017a37ec1f50df9217613184cc8b2f09c40b0859690b7140c03e850490b30cfc36d414f87061cea0a1c143029d215e01e805e8a9711b42a5846690ab198c429c2d70cb52146205884f88260e9a36cc05f01d21b623fac84f10920fd433685210a3e19d433c837f0fe9213e1f98676909b12fc1e785029093147433e4431867e15542a9843109be017a423c67708221912418c4db08cd1f0e09d813707c90ffe085811507fe03da03bc07700fa0782287c50f0966120c3ce47b7860e0b5c1a6479186020d2a342c2e10d091e1624087d68d2705e43494751809a044a30fc61f053105f6227817c8e6b060c0e54701831e0a62378c41105e614ea35ec2e30f6d161601885850aed1a9e17f834a8647067c1914689850e2122341c21d03a91a060ca81d4851711cc145466b84fe0c343c84607908e1702145c6070e0d029e14580a7054117460ca87010f3d15d6313870e887711dc28f860708e10d0e23881990e010b9e17587e10d7e20aa164c6911062017a13ec7fb0e1e1a0a10bc6b10d19083e353872884171ca432c41f3890e193a0c2c6030f3d03ae0c281f30de20bbc075820f0416159c2b487c30a76085420882c90ccd082e17787c30a76085420882c90d0219a2075c0eb041e19ea075c0eb03e60bbc16586f5030a0cec1a1861d0de21f0c10b8215030e08f435e807d0c9e1204105863104f9082e240820b0c06189c13ec7d70cb1082e2d085c509021e141d386fd0cb21ca433c40eb85de1bc40f981850d1203ac2ba848b05de1bc40f98185047a))) (q (q (ReplayFast.packedGroup 6 0x1e1a287c3210595139e1e5825309ed134601d88588943063c2f6445d80820ae40f1426d86d60d9413686be85d70bac25081670ece1afc22e44a186ca12841b544a38d7e1b62250c2790d7d123615c817a89130be43ff42c585020b120d7c31b035d11d629885fc8183016403a80c088bb09941b1442d86d60d9419586b487730adc0de83af8b262162112c2b70166217c42c41b18f420d3430c834a835b024c297400b8a420f8438f842d00150686200873c804300841dc8378816b02d41f3417b86d60d8c0b686be808b00640224141850214842b482d70fb1020e077811e80030894008870505861514250817b01060002093c1a90b9503960d0817f0a9502ae170814e815315a411f405783760dcc2f385a4805f091401782930b821a3c2be85bb0c1615ec16d81990502148422584750ba211c422a8101083e00ac0e983af005a06c40d6856d06e617842ef85e50b5e16d4268845b06fa015c0a080a901560c140728126805f00bc24444098a621f12119c55303d308cc25341358dea07a42aa8135059910162f285f687770b2c0be8552862f0f6428443118902159c29542938502066416d8290851b11cc3714259858e08cc0fc4225862e0b041128544848313bc394423f8a421204295423589061814314850f0a5508862ad817882ab09240aa421d837a22120f6c4910e31048e09185d6833705bc431800a820306540eb4047880a011c080411383362012036c11300da043a0f4c05f0dea1ba2096c12d0681062619b82a882fb129411a84e682ab120c0c881d282a310042ff414983da05f2095c28d03d21c1208fc113021e0124376411d82920d1c320812b0c8a0594208811d05c2215416a81550ca9047609586450292104408e8655023e16cc33d411f823a1954320812b0c8a05242088189086e14742af84810a56189431881510c721a2c2e286590696090c08f85470a2214c4149865b01221c0a08ec641025619140c48149086e14742af8199061e19ec372866d090a14ac31286310c721a2c2e2811c82ab03ac351811508121fd2095c6410312052410182e30c9e14742af823f0caa090433d81550a5604ac0a8865882ab11bc24286b307aa19b2095c64f056e090433d851d0abe14ac31286310c1618e434585c506960d340a3813f02aa087411085450a921454298845d0526196c33c80910255090628e855f090201e4385423f8c9e14742af830f0cf6066411f86310a5611bc23984850cf219b402082590482169c32c4259856e096442e423f8d1617141a5834d0c3e08fc437430f8a3a157c240824b0d2a14aa120c3d506960d3411e813d0c56101c251411d91020d3414885150239080e28e855f090e12320c4c149086e14742af834705fe0c1c18686410cb619640c488470c8a0bcc165883d03ca090432a82e10332080c33d88430d0a1bc2101c655090214ac318859b1052080a120c6fb0b321a7402f86a30e9d062617f830d0cb219041878311029214742af864d0cf6062412083bb0a56193c34f863083130b8c32085ad0cda062432787390ce30fb433a464d85c614742af84810a5618c434585c506a200ca0a4c51d0291090624081f3077619ea0c4c55f0a3a14ac31386030c62171434581950312203412082908b5b11cc24384850ce220443264489832a12242d68687832a1c22342c4bf074d191e0a280970f45085e0a2809705c6085a30cc243081d09660ae8814849f093c12c43bb856e010439c85f30775169e35887f885931f94319876e82570714095803b059114a62d38618851f03a408842038966080a0d7c6390b8e133c0d78646823f0d341a58069023d021e147808680f30b8c03c428b8a520a2a335c5690f09197615988648caf0bbc3b6450d85c6212a204c2ef08111176286845c851711d432b41798a3e0a2a0bbc2f302ed018e1788178807f00fc031460f85de19722ecc2b50db9175e290860e8b97148436045b784621cd22c9c03b03b514be1428292891b1a7c385435184aa09660a3835082a3189431885c70d1617143ee834d0d1a12343fc41418282096203cc68b0b8a0d2c1a68255048601e208fc11f02a1103e0a087b4881303b40878409081e1972246c11b010d0eee1c283ba887300ec06e43c387860e521ddc4950d5909660a58588829314f41a38148841f00bc24681d683bf0eec1de8769030308d40c04179897a07d41094177881621120aac5b704b1052633b800b0161050e29784190a8d02c61f98640810f00443078081010d027e107872a811f01041ba8026810f0d2c1a686c100d20874349400b801619f203cc13f0065002e0058676806716242bb880b0c3d002e00583f10cda01041f5866300660c342ae80c300f2191404782d505e6021c32d4079861a030c07c814905c61af434b85d70bb2176c0d485c70b7a18a43ee87f90d1a1f5c0528081030e00440bc809108de03542b781df0b2601e4058811702ed023e00583f10cda01041f5866300660c342ae80c30c8a023c32d8855010f021c0a185bb0bae1f5c38487b70f2211bc0c38439047a205c2e5408f87e219b4343866300660c34005808f02aa029430785c90b7a027c32a82e103321fe204fc04101d60024351819f009a009c3988375074e03bc205809e82ab023c0208663061a1574365867902aa195435782e1061a18c4335868b092a) (ReplayFast.packedGroup 6 0x138e28486f089a7030c0584429881a17a21e3c15f0852111a1b9c22d09c5075e22183b3088d019e2d582490322148c24084b30fae08d403386310c4e186c2d0860309ee13cc0eb8229083e115c1e383c5001e134c1b985e70c2d177e1248191090212cc2ad838d0e1e08d431286310c4e186c31e81af0b42180c27b81d70f3a115c1e383c50796003c28983730bbe1e3a389c75f02e610b2070c0e101c616fa033c48100ce14aa1c6c4810ab61c3c033c2350c62189c30d85a10c0612cc0c8824903ae115c27b8067001e0e341e6470b87021192376c3d50cd906060c082148d9f097c283466782be05cc02f42f18cf60fcc20382f0823f047408f810905e30fbc3df83f30cea0f5409ec4230881047e08e855f0a7604f43228647023e196c101c2f10ca904f608e855f05e60bec32d865507ea06641f9866d0f160f5409e411f8abe14ec16a82030c9e04740cc8145012e0fcc36787bf047a0ec2084c4bf0ccd022e077883d01160b8432a408b85aa214c0758713106e0b4408f81ef0dda1c64026810900920144004805f0bf204ec04546ed8e161bb238cc177109e0442389c0eb0d46047e41b8851023d1c2e05881688e070bb4421841503ee128a380c47d0a3e131c145860b0c4a14ac308858103a20bdc3c98701080e18ec20883a709ae129433e82130ca6068c344865a8e0302c42ae867d09be218c3b5876e8dfb0f6c22345e98f9a0e9a261c4c30bd10ec624a83b089a3109c2aa41e3856e13440f146f187de19d22a2c6630a8a121c331855f0a3a074429586310b421bc417f830d0cb21bf432a8191048a074c0d482bd05511bf633186f1060e196c25d84c105e21bde36c853a80db03bc03646f18cc614742af84870a5618c4345869f10f2211c32286e98b66195236cc407081a0e9a359c0590d6514261ea848f06fe142436c844907361d8400d450982e6057c28446e588d619121e9c3d308911b8e1e8844887ff0a44140865a827b04f42244305860a0ffa36ec3d702e6111a36cc37f07251b4e1ea83928cef0f6c370407b888601ec220464d884e1f3231dc40d0a750ec61ea850a87330e6c1cc83b1074d142602f871509ba142223dc171089109f623d827c835f149c0d740cf8572033a266c2b9099910161938404860b0ad432642d985b20c1223fc49508fd10e615c84388a5f05b431d44098a4e102223ac52708e910de15a852e885b0acc216419b80b6066a20ac437082910ce21b8432888f111c33b4445888a19da221c4430ced110622086768893112433b416f82de19da0b9c1730ced05660ac867682bb057433b415f82be19da211c4230ced101e203867682e305c433b443f887e19da1e9c3d30ced0f6e1ed867687af0f5c33b43d587aa19da214c4290ced10ae2158676884b109433b4427884e19da1e8c3d10ced1036206867682cb059433b416982d219da208c4110ced05ae0b586768d431a8441387668d9b1354391448d85da09d424646bd84ea0d9a303c37f08d117ce3f28587051511fe13a86bc871712f4303417b85d205ea153c51f051a11fc1c58796819f218c0e080cf054d13362f984cc80db01b4376810e87770cdc1dd454b856e152a043c27f0a4214ac2f6857b0c4a18c42e3868b010e0a7a2a5c0b30dad086e24a821a880b209c366854a879b0eac1b98405079910e60b684388bff124c02085fe8d9b1d9c35046cb876a0ecc1ce46c1904e017a35ec2b90e951ace05b80448c9b19340ad87148d63135425346ad892209d425c84d50a090c6e18d84cf0e9a172a352c28105ba0a42055c52108e61b4c055469d8896148429586250c62182c34585c5060a00cc181881306950c16182813f06991a5e26d84910d191a5624784db0d191a4e2b487548d1b154c2a8850510b604ec37a822d067e0d0233cc6bf0599197601d80da8c9b0ffc1b1832910c517ce2f9803b0ebd16163af8368829f0b940a743ff856a08961b2836b04f21d7a10fc4cb0a4210243c186a882370adc2f940d38e3a034a05fc2b7044a02fc42c853f00b20ffa043c11b010d01960d9827f0a420a843b781210e521a0410f80650b0905ee136817b02b61d0231dc2730eb1155e172870089d7137c197855688b31164275417d88b205f2072c0e50cf10eee22c83ba83db07b433c462b906219e230fc7210cf117ce2f986788c33207433c46078dfa19e22ffc65d0cf109f622c827c897712ec33c45fd8dee19e20dfc1bf0cf108de11b86788bef209433c45e5903219e22f0c71b0cf116d640086788b5f1b3433c45ad8ffa19e22d3c7130cf112be25786788b4b1f2433c41c3838619e20e4c1c90cf1118e2318678838f071c33c437f86fe19e226ec4dd0cf11396272867889c3138433c44d589aa19e20e2c1c50cf1118623086788923124433c4493892619e224dc4590935123e2478678839b11640e641cf88b2073a236c46d0cf1119e233867888d311a433c446588ca19e226dc4db0cf10e1622c83848933116424c449788b2125a1c1c4590705133626686788b3709fc34d81990c0d046e08d834c8b3309fc2bd45938b7a189c30a457b8a421f62294c52909a5152e2a985550a961c9c165454b800e054416645498c62189c2e286030a211516061811c89d708ec275452f808202ec3ad82a710c5145617b863b0b32218a000c5310001144634d81990966)) (q (ReplayFast.packedGroup 6 0x78c21a83fd0ebe0f6c2244021856e008435c886302fe008c00480b301b5008e01086b9019e008c159417f819e0adc0bf881b0dbd046e19582ae81cb0a0408d4021856e033c0ec8437058619d41f5817103d6039405b839100420de429783a1076a216421a844481cb0adc07280cf03b210dc24a82c3070a11bc0b881eb01660e5400483d7033a2164152867c8587008c33a83eb02e21de2152c3850cf619542ad84cb096611c4302861b078613c20ecc66d019e076415b872d0ce109de0b881e30dfa1d7a0f5c04101b5033e0f580cf056e09dc32e875e84ef1cdc0f5c277038207aa13bc0cf085a0adc13b86b506aa0aba0f5c0b7054a174c02f40cf83d6033a159c863056e10e438e80d6855b00ec3af86da82370b6c16940e5856e071430c80e50236076a072c0e5023700ec25740e5895e05b402c805b0c3213340e282b702361cb419682ad033a039427483a5086a17fc33782b30a72066a159c66f08850ab60e282b7055a02cc257816d0012008c06e4277856e076c067803b0b0905760b7815d00bd04b6268855100f604b4221427183fe0bf2130c3d700bd093e03d84430aa21554096c33f0dea08ec096424582de0f5c223424387ae1122111c2d704450586177809d04ee1bd419c833b02c2195a0f8c0a502c907ae130886283c705c41b4419b856610b4389815f0d6a0d8a0cbc6bf06cd06360cb81ea82cb14843a1414187aa059422441358902144208fc75b0176066c35d4015802a004c14c40bf895219ec33e80bf03a2196416a811f0cb6215416e82db104e191432a876704de1f4c42087010dc20aec42d85970935047e16a853b026a047c3318405064e09bc3808552823f0b5417082e30caa19141388413081601242ce40bf8cb219f42f982c9098e1ef2042c58b0d1e115c1e684f680e7196c0148073010a19f405f864f0a4201cc33d81198ad2122c08c852a817f01cc05f8641023e0bfc180811b0cb1047e33d856905ae047c318868b0b8a0d2c384823d030e050432c81c5056e0eba0a0c56905ae1204043411f815219ea05fc0730cf615a416b80a90c621a2c2e287b30e1206b405f83030ad214842408113081e15dc080c2550bb902fe16b86310b8a06b4384868b0ad20d2c1a682430226103a042c67b0ad2196c16b82810a420c1c1878481047e050431286310b9e18e42e280010e1101ce03980850cfa02f61f9811c810b02f40428658817b136c039856b05ae0d1c180808708de1a3405e8108810b01cc2b5852103da193c04286550e5e16f43138776810b136c0398347010a130c05ec8610665021634a886c80e70d1c039867d0abe047c4238647023901ce26d8551084e109433a81090d2a00be1f6866c8053196c2908085017e15ac014802f0caa01cc263847308960a4c0cc85bb0d86182c1b6845b06f60e2433684950da501ce01480bf0abe19f42b5808500e61544212842b0212098c2834073817e157c2b5808507aa19b433e81e30aa100be01480bf0abe19f42b5808504d6130401780730a0e154c1ed833e80e719f4260826b07620e0c33684df09ae1b6408083ed0cea10c4268842707ca016422280bd05460a94039821d0f120022017c085017e1304014856b04d60ec4336855f0cfa0d1c01784df09ae1b64080818d03c7109c338418d8aaa04b4222410187a20f6c1d3805f084a100c0998554805f021405f84c1005215ac135855f0cfa0d1c28383d10aa2154c212842b074e07c41a040298cb6021405f856b0abe193c01780f908fa19f416b8347050214840ca86870ba2112c36185bb09520db430580290caa0404336849b07121f54346410187aa040436c8441084e10ac33a83850d9e0fbc1ca84df10ae1902080c4d70f9a10ac36740298cb61a1c2e0857d06da0b5c14085d109520d1c0ff824505fa040429d8029071e10a4336838507aa0e52017c47d0c8a211c2d98655032a1cbc122802f08961b0c2e086410afa05940808449071e1bb205fc65b017e1fec08cc6310b8a1a1a05fc119010a196c16b82810a42193c239852b0af6189431885c70b8a1c241498011031a19540f187bf0c8a047433e82fb017d078e32d85210a5618c42e282930caa09ac24a824f0c8204740f1867c849f196c290852b0c621714149865504d613b406182f1098602c41d841e385ae148429586310b8a1c240c381e30cb2088e18080868233148408c85db0c52088a08cc65b0a4204642de8627044711cc295411985ae04641a5834d00d2052e16b84730d3904663a2846b05b20b5c1838301060619f432c803300c2093c42c864e810b19ec32d85210ad21aa431286390ac619f4140847705ae15ec31885c50e12004434585c7033206540c686550c9e046434e80850c8a211c17d84d3017f1914048865b0c82026c05f80810445046632d828105ae15a42bd80910a420d4412a86450bba1e4417d814b0cb202fc32040858cb6148433d85690d5218c42e28709032a193c0cc8655031a112c31286390ac619f4140847705ae15ec008862d0b16189c301868b0b9e171c048869d0c8a0bec2fd853b0952131422883a707ee02142998119035a020432080bf0447196418085d682330b5c04d85bf0f661fcc1d5824309ed021616b82810a42046428d80850ae215bc16282c3044616222f3c16900bd10a62038427085114261ea83c70ce9) (ReplayFast.packedGroup 6 0x5f432a40e381c619520efc1df0ca90b16367865482c3058432a418183021952161c38b0ca905ee0bd865485671bac32a42b18f4a19520dfc1bf0ca90abe28a8654855b12ec32a426d84da1952152c7330ca904ae095865484b307fc12c40838106195210ec21d0ca90a8634c8654853720dc32a429786461952031c0630ca90a2e307865481d703ac32a42898bf61952142c7890ca900d601a865484fb1d2432a427b8bf21952137c6350ca909ae31b865484d31d0432a42678f26195212fc1ff0e4d097612f865484af1dd432a42478e6219520d2c1ff0349012602486548413082432a4207840e1952106c20d0ca9081610286548473097432a405583fe01520fac1f50ca9086625e8654809b013432a421585f61952109c2670ca908460ff827a83f307fc0fc41ef842a1952028c0510ca9012e025865483d7131432a41dd842619520edc2190ca907562608654833f067c32a419d833a19520dbc2690ca906ce1358654831b0bd432a418b85de1952036c40b00d90626016824682cb0fcc321412583de1952091c1db03ba010424b40dd824a048a032c6250b8e18c42d085c50366019435b40db84221952034c3cb09ea01a421e40a78a5a1322006c0a7018606cc23e828b032a184430685a10c061a04363838f0019022606d808901b900360d9828b032a18442e285810b42003435b40c5805e19d2032c195001b003403240a78c8206cc23e8523031216a41fa83ef051618442c080a702ca03142ca41898c160a2a063c6630cea19f40f587be814f0634053837d0bd60a242b782a10316031c0ea406b8896132c29386250c5a182c31c858b0fd606dc04d837d00d617bc2f185b90f3213c427983cb04ad02360c4833d011a08e40c181cc849309243f340318b0600c42c486830e8d092e12584810bb909863af8362849b047431f422d8846110a110c2db0685082e2c380e684031abc31386030c62171423983f103320b8400a40e78a3e039a0ecc3d503b104b6213812c82a716342cf815283f70f5423d41cf8dbe073a0fbc3b50d9611841ca41d982ba111a0e1c287062a1c120dcc7ad0ca905e6137865482b70ba432a404580b2056c09c8044829f08b42a9412b85d21bba082c2d505ee0d0c32a40e18f36196a06cc097029d026e20c8542812716b426d84910d2e1ad4282408185be14c4410812b01c1015e0ac85e6803b071c2d280d8802718c431385c50c060a5a007c663013619b432a800f0cf6004c02b867b010200743278275091202c2040c1990e0e05e4304855d0b8a19f414986a10cb5007633d82f908e6148400e852b0aba02c418280be803b11cc0cc86310c4e17142d086030526005432d8201003a082a009c2f90cda004c254882f0a76104420583a70bc20cca009c2f90cda004c32c83050c820fcc271401d85f21bec3a9862106421c540848367020a14ea009c66d0caa0a6c00981f304ea122432083f304ea12242d382f9082205ac1ea86bd0762070c2228109027610041a2810f022207ec00e80a0802719b42d3867d0a42004c295855d00af10440b586f280270a6c0cc86250c62189c2e385c50c060a4c364845708a6196c0488013089e0bac04080c301260aec2b686ad03860ea41d387670ac9003e33182f9013619b432a81990966015c00781d11066196424081d90e1e156c31286310c4e18b436885c70b8a180c2c5831b0526115c229865b0026113c17382b90c82024c2b7856d0b460eac0dc84f70b9609343dd41d985f2120432a84b30a4219f42f2876703b2159c18886310c5a17142c582930cb60c9c2a9814982920d9a007c6550cda193c007867d0bca07dc2b381d9882207620fbc67d09060924259823500ce186c32c84f3098e1b12007c65509060924259870f0bbe156c1c686310c4e18b42d086030b1605543a387b9100613cc00784f680af198c17c84ed08e2182430185c50c4e0a4c32d80570c9e16ac32c83bb0cfa156c13e40578cc611c430485c50526196c30186270966066417382b904421aac320867d07de07ac33a400f899e0f14007805680d7132c1be85ef0bc607dc37c84f300d60f142bc831d0ac107de25684b50836150c1cf409b8caa198c130864f05f20fc41f68285082205ac33a867b0a76110c21181088103024417c80f90c82026c0b18305077e02042b286590bae0e9c17f81f706ce09e4251428587e20fb4208816b071a19d42218277884e19f2130c66304c20ae41fa864084c30be4173882b0fc2196c370867d07e205ac1b582750526121433d85bd0ae9096e1e484f683d7109c26886dd0dc107663338443089210ac1304149898e1f02090c5c704fe05942e581210b1215dc2d8856f02260522019c5c50d160b8c03c835106120c2c01941c189ae129c1638552802315a4111400d801a00440ea417f893a1c2a0b7c4eb0cce111200ac291100e1fc41418285002a0ac20a8c3d50881023604686d6826304c4201411f87d605ba071c26b0435037e31584db091e03661c0846c81a3038c06f85f0805305fc15b867501b2034439681c502a202ec28f811f0dae00a20bfc17f0cea02ec15b80db008200ec39681c1038a017c09d83830ef905be01d816e82ff1ce433a41518042198a067c33705960b340a880ce81a70adc069416f82de036a0bec25b1105033e0be855880430ab4010402384ee)))) (q (q (ReplayFast.packedGroup 6 0x14ac31885a10d16047406181d1011a196c1a382bd032a1a7c32282f30056053443a80eb005a08f4128867b0dd207542058413051609ec1648008805b121c2af81d30fc606a4055402b890e157c28e852b0c62171440f81950c4e180c2d0868b0c5a006433d825107ea1d1c3f7802b005a06a404284b101560d3c06482950a320a0c2b6845481570bfc18682a90cb102361a382bf01bd0206159829680bb13ec27c839280ab05843224045822a191201fc3d910cd007620586448033007432080190f7d00f617681968033006420383d5027a0074011c6f10c81007600c8407003a05c40fd81bb018900760118019003a19f4331855f023a01cc32c830d042e0fbc322867508460fe2011c03d00461bc201ec01d0cfa047433140238032108c01187110c81008e0118019080e108c201844308820f8402b810307aa0e0c26e81c90a7613fc23340238186006420384230806110c094844300f605d200cc1090032007433e803f0db214ec01e85450046198c06f864f0762157c08e820305e608f40cc850d0c8900fe00e867d003200f40978022807b007433e8019008a12e402a853b0822191401f80450972006401e80550a76104412080df03ea0a6c34480f1034609740ee405580aa080c06f4055803a19f433180df0abe047417980ab01861b92022c01d0cfa00641d386d9097e14ec06f820305e6191401fc6630abe047404b80aa807b007433e80190047198c3df811c8033008c0f980188047042401186ad04ea0064237850b07a20e9a011c4730033023425c80190c82008c09687be80471904011803d0f8e0bb416a81410c8a12e424f87bf07aa0e1c00e867d0c821474235864f031e155c2dd85c10cb6173c305857d0a620a040c483ef0cea0f1c38a8507098e112c2e8858f096e0c640684023825e1efa00cc08d007a1f1c17682d5003a19f425c80190d62079401183db095e19640cc83ff0b76173c0e1865a80471ab401e84b9025e1354366850706ba011200cc171011a050401e87c705da0b5425c83a3003a19f4011801907aa0f1c22387150a0e136402f862307be015200cc6450706006424f865b0cda0a0432c83150896166c14984b70b7617042e7868f06e2020200cc2b5017602d406b80190145008e046801d007e008415a8023056a00840b88141003a0f54114805d016e046c06b80190e2e073201fc01d0cfa00f416a82ed0f8e00fc25c864f0cea04b4017403f8cb2196c3ae86330ca500f60a084b9003a14ec01f810702de05441b3836b02ba03540708641060a00f41a2813b03b20e040e381c10cb1071e25c86b10b6e17da0e0c00d09361dca070c01d01860aec3af832b07b608a206ac16f097214ec0a8836b06ce00fc0a0864501aa190415d875f05460c841ed8507098e13541f3837b0416038206ac4b90a7605441b3815d0282007406a416f82821914083816f0c820c140bc8715047a003c32c81950fca17042be81d30e5206a42fb85b5091e14041e3838082df1c540bc823d018611ac0ca85570b8215f4107866d07de1422083c03f0c9d0356182803d0f860d1201ec15106ce1afc19283db0a0e142c26a84a51046126c168803d020e035201fc4b904ea04b40a7803e82bb13640f441518cce10fc3e7414f82e21d920a0c41105f2210a097c3d5091e1b32096c275076102360468685003a19f428e83a7081a0f4431d882f04ce0bb4322812d0c82065407085bb0b82182c31c857d03120fbc1fa86e30882199c1af84170cb6141c29884c709ba153422583190b1d0346160882103ce0342096c40d02e21b8a046c3a70d0a0f44327801d04ea0ec428585070922116401f82b903c500fe3df8640803b007404684bf025a04bc01f816f0cee1552097c535011b00fc04683db0dc2155421586c0811b00fc00e808d0cce043636c8448811b09943bf403f8282043420683d10dc614ec12782db029e04bc16a842709b6057402f8385018a00fc15e864f0a7a13b406f808d03fd053e26f814f0a0d050625f810d803a043409686d902a104b621283a6821b007433683ed0db204b433a401d89ae00742a840df80e6198a00ec4b909ae129c21584d7097208cc283826306e60b14326801d01be16dc0e3833d03f1007600e84d7097208cc283842b06e6017c03a82630e4a0b14326853d09da0e1424d83950f5e00140fc833d0143003c037c1ff0c9d007626b84b90466141c215837300be01bc2c882630e2a0b14392864d1086129c2a981c104b20d041388007000a00740d0849b021a05040504233885612e41ed823300bd0b6e25f840d0a0e1b8c0a7859081b70acc0cf80da85b3067c15040c18c0e1942005c041092a17841bf800b0731022604480c085af00ec04487e885a7084c3e3836a8453112441c8446831b063432241bb880e08b2007c2e1001d06460758644801f0b940078644818f0fbc06340318ade00c20b5c16b0c89055625981910c62189c2d0860302aa08a420f87b90a5206ea137c65b032a1a92079c495062d012e16582cd024a03cc078805f04de0acc02581da81270754049424183660ec210fc55b043d08e600682410e0d06e615a87c70372218c194823906c508ee11d815c859301340f742c784fe1962022c1710e2a14040228446804705c43598715004507fe32c827f017e17420e7c1cf03c1003e0ff800e82fb) (q (ReplayFast.packedGroup 6 0x13f401a813707d617f433a40c18052123c23284dd0072218c00183a106d613f400dc39300360e6a01cc0b1003100d61b1836710c60aea001c029091e00d401c800301f2187c1d383cf097e213401f853b01e613741da839700860c140e58468806b00a42478019020200d42da83a7079e12fc07880f30a1605e407b82c70a4215741728199052216f4313852b07d6030201ac48f0306118c01a884d074d0406014848f08ca00a424784d5074e12fc3b0853a81f300a402bc01900970dfc19940398052123c00480570b6a0e9c01483cf091e12fc29d8503003202c401c804a81ef006418280b080af123c07b83d9079e0e9c26a84b9006a015c282823103f205e207bc48f0d9a0e9c25f83750a06118c1c940f58572033c1b540e181c2076c0d180f681e712442fa4029805219b2078c0cb019214ea077c48f062d03062378487018103b602480de814b105c05285fc802b18c431385c50c060052075c1f5074a0a6c165813301c502ae1f381390155035604580a908da09dc1c0407b888601ec06a805e81d303e420a40a381f2028a029c0f900a5038e07c80f481c3042c32240df8222191206dc10f0c8903560ac864481a7055c322404980921912026c04d0c8903460b38644819f058c32240cb85f2191204ec09d0c8903262098644817f03bc32240bd81d2191205dc0ed0c8902ce29e8344815714f421940a98aa219f2049c5550cf9023e2a9867c811b10ac33e408b89c219f2043c3310cf90216197867c8107139433e4081864e19f203cc32d0cf901ce26f867c80db136c33e40598a9e19f202bc703003101561d181de80a30a04110404f89060922025c3b303ed00ee28f828c806f056c136403589721ac2019c0110cc5009e212867c8027026404a85be80230044013867b0066193c0f980350096004c33e85af00e60b8425083370cb100ce0088033004e19ec009867d09b600dc32c804b002216bc03985ad05fe1bd41708263010e03cc242866c806f009c33d80130cfa07b401ac01100670804013802f803219ea013c011090215a429082e10a9214aa008c0510022009c33d802f0c8a193c12885690c82004c33e82150066058407580090d4601b402680370a7e013c1d38035058615f431687fa806f0494373403584f60e9c30e82c3048e175432c40338c9e196c2908118805f00443278347004e19ec0f980df04a215a400982bf0a42065417186930bda17743188147027e168403c831f044e1fba013c0110c9e07cc0138645009614840ca82e30a5618c431385c50c060054014c3f10031009e0138073055a214437440278022193c02587fb0c4e180c31885c509da004c33e86870f3e196c0c586e9017e214419b82568023014432080130cfa0044239844b007600cc33d81b3009600a432c87d70c4e180c111865b005e03ac0c580090d4600dc0cf804d052e1f6c013402f8096088c32d80130cfa191417180870bda00640ea820305fe061c29d81db0f020ef420a4029856e00a402a8009033e038c017403380a21904008803b002619f427680330cb2015401a86450ad213b4239851f002619f429586310d160b8c1a8814b0cb6080c0674055856e06740de83b90d220aca01ac2b700121a8c01b819f009a05f401380d30a7e06dc01a86130722125a019c5690076112c239866b0c62189c30182230066196c322818b01d600243518037033e013419a80270fb6020201dc473007619ec02b80550cb1015e009867d056e00a4059811f10b100ee23980130cfa0d1c01d86590a96037a01dc04b002619f4111803b0cb6061c0b088490bd9012e2b580188077004c33e82230cb6058432282e3010e075410182ff009500460288641002619f4041866d090a00ec32c801100aa015a008c01100af015c33d401180a21904009867d00761964041866d090a15a433580110c62196c01981bf0c8a0024351818b009a00dc0cf8335004e02041db837680ab19ac3188569002619f4008803300aa196a01dc2b7038a21643e5805900760a1410e80088107004c33e80410926020c32c82b7038a21640db81e08107015c33d866b0c6212042b480130cfa0044019865b0c8a06fc351816103160024026819f05b20cd4047853f01b6042c077827a80af004c049867c80a302ac009867d0cf615a4039820307e608fc318805105fe1bd403c8645108e02a41448169009205dc1d34051802600ae33e84d10de1004e08e802b05c202f400c867b0abe1474240823f033212cc12580cb002500ae0158645017a006433d855f0a3a04740a2809709020b8c08080d48057023432d8203017a006433d802b0c9e157c28e8411090214ac31885c501a2020c02882a505420acc02b828e8107023432d8203017a006433d80830abe1474240852b0c621a2c04580eb0056193c13d83a704320212045c08d0cb6157c04586a7107902a60f5882c8107023432d802b0c9e047405486310b8a02ec068823d0192095410182a5074e020c048808b01ab02a431885c50d16157c0d881ad02260a62068c203023a061c0ce819f0012034432280ed05a2049410380570221034617180970531032610c81f500c6067404240bb823a08f4046865b0db2211c03182e3012e1fb2055c3f300310216101855f05960b4417f813300f20acc3228297107500b61d583ad08ad00ae243855f0a3a) (ReplayFast.packedGroup 6 0x14ac31885c5001e1a6a00dc0cf056a032c1124017832a18c42d086250c16121c1538064801b124c22e4007800e02c400d8029090e00cc00b8027037214843e38007032a196413f800d000a19ec2b3831100861b44318862f0c5a020404c80950b8a16842e6858b00720a4443180ff008d003632c800d098e0094019806f05ba03c432d40298066005c327802785720b4c13e816d0051008e0c680b8803b063410980f48037001c058801b03a200cc00b8007019e06e42908023004e0c4431885c50cb21adc0488035007e0074064809d074d00fe0198017006a007429a803e808f023c0498367098e105c11e826900d21fbc08b87f6806b063429d80450092083406b40278066009c011c033002e06e4290801b000e008c33d83110c62189c2d08603006a196201fc017006606340408087005209a402480e0806b065411c40238066005c0dc80cf03a206340ea81790cb20d9c03680230a09006e00380b10066006c327402584fe0654263808f05fe1dbc04f85c909de0612011c0250935005e01182e5002e00cc0028007005700ac33d40218042193a015c521062218c431385c50c0604d2011c007016200cc0658017000a01fc2908007019e006c011802b0ace019c027402b8066005c013c0050cf5008e33d85670966148418886310c5a17142c582930c9202040a480f0802f001c0588007002e21b2010c0210cb1005e00380170045009604380290e2a02a2011c0330046009433d802705ca01ba013c02700e6028a013c2b500f2218c02b80b700bd009600380170cf600cc01180cf014201e415a8369016e1c52011c0070046005c33d40238066010415c8021089609d424a847f0436073c0d4818700e6141425484730a3e1c1c300860b08be0dec02080250349006e06782b901960d9402980f4802f159c21d4015802a14aa003c0330032001c00b867b0036032c01187c705da196c013866706ae00e404b80e4804f00cc0038017004600ac0138028804700cc00b8641000e05c4011802b806a0da2011c033000e005c0148641003601840b8802101e5006e05a802900a1005e02c805d004600cc0b88033008e0bb432d82810f8e0664003802b007e005c04680a3045e017c03e8019098e016402e82930b761704305868f08921b6404e8385020a039c363801b071219ca01cc083011d00ae01c8059005500e6019800700b219040b88369008e00643e380390cb2012c176865b050e041433d40598066011c17f8079010e00a4042835706aa009c320805900c314e4068405985da032c1a3865900c21902023c0070066011c028c0f7011d011e019802902e6001c1b58079004e00e603e803302e600e4320803302e6001c03a4035808e1ad2013c6f104ee03b2003c033000e0ae43208347018d001e019800700f20ad402e8022800f0aec01a80930cb200cc01a808f000e0bb4013808d02e20164028809d01061b6402f83d3074d001e013808d006600d400c817100b20d9c117821100fa01c40038051013a0432003c2cd0596038c003825e80e3211c224405980661f1c1b38269008f02340494035857600cc1ad808100e2011c02c80ef006a075c32c805101160e9a02cc0330052011c12280c4808f01c4019852106b20d6c0428029010e020417f834704ee016403d88470cb6011c32c407b803202240bf865900a3006403d80510cf501ee32f85ab0c9101c6019835306b20d6c0428029010e02041a3807b015a0914062803501a2111c038853507c206041c1846301a902b617f827700c2196203fc4810cf50186290865b008f0a1c06180610c9e19d413782dd0b76170c2e3857f07da0a7c14e83130cda02b4057815310ae0f5c3fb807f08920264023407b908e01ea06fc21301bd03e612187be81ef0d941b1815f0e1903ce15c82d681db1b743df40b7816e0aaa06fc16b031a0d9a04ec08b011d02261eb847a80f7012402280ed013a068403d404b8052012a03ac075011102e615a80b88037006422486d90036126404540d184ee00d4221823b012502fe05f80ed01be1afc10482ce818302fc06080d10cf103c6040808e81df101c0b8822c81d304ac28783210cce08141b340d780520d9a060c12b017e03b406040d38c72110c20b8475004d01b6263800d00d9030633c80bd00bd02e615880d301a209a413040b582e61f7a029c2730051007e0f781dd003e014a054c3d90a0d028e03c808e80bb09dc049404f8ace0c4411a81550c36013a02bc27906d1012e025808f06d2020c108404b80da023a021c5210b2609ba01fc07906d1000631c85cf062a000201cc277088d006e3b0801a806b09dc0544029810e021402f401780f2024a002c019000601b404780870e2a021402f80ef10d9000e0018029091e03e4232400380520064025800309ba00a41ec805f079e135400c83a7000a10bc1994005800a1374014800307b2017c1e784d5074e005c00c83e90665005e09c81308007000c29b8029091e006400b804b0035005e014848f0006032c002803f01e6142c1af835d09ba017c00c804b0666005c1cd8043016a02e405180d6802f0dd41e08017072d001600180cb0052123c00c800506fe1d8c3b080e8800700a402b8002800b0ccc00c400380060e84014848f003211a423284dd01ee00e406082b9039600141bc805d007e14ec02f83fd0036))) (q (q (ReplayFast.packedGroup 5 0x9ac2e382ff0b9606a4007866d00170fc400c40098cb20064003855d002a18c42e2862507d619d432086b7012221b406780030032001c1bf800b0cb6064400f8008803706ac00c87f70ae61e642734019804e000c00c865b006605ac0c688470a7607ac10c80bf074d0066014801b004e00cc0b58003031a001c00c88470a7619ec01181eb0432156c3bd8659074e034c3124029803607440138033000600a40b5818d108e14ec01b80e9057500a600d8027000e00cc0b58019108e19ec2ad80cc8037193c013803302d6000c017864f00361902004c033031a011406d804d0176002200dc027006605ac001818d000e0064423819b0a7619ec03f80df0cb207ac10c855b0e1e0e9c31280c107de1e542e386390cb619d4059821f081211d4211805b00360f742224027800e14740018033006207442438195003219ec2ad877b0086189431886270c5a171c31c85c50b42180c2c5803508d6025c04c809502f606e432c87e5035e03fc07d803908ae114c3dc85130ae615bc013802d06de00a427b40278a2e144c003856d089a009c1fd84210aed00e600187c7095214ec36c81f501d60b2c0d1835900c500d60188007003219ec3bd86270c0618c42e2855b0086000c01987c7032a121c36882950cb21464190845304ae12a437b40318066000c3278213000e1f1c00c819b0cf601fc0a786590ab611ac2cc86410da20b740c3865b00c61b64095866701f200f2017c2b905a50036109800c8057001c2df856f014e1ea412987ba8053094c01887bb01ba151a013c25304b5009633d80030066193c00e80b0803f1d8c05583e0803b05e415c87c703aa099c2468055003a09f4169816d0daa007a007c4930c0d000e00180070ab608fc31886270b8a180c00781348037131c2a08127046d005624387d6801718e42e38475014a1bfa001c02f000e006c2ae851d002a000c013800508e614ac31885c501b21902001c0150036000c005401580360b94015400385ca001c2ae81990a3a005400384730005002e003801100360b940cc855d0a3a19a4005801587e20052005c473090e002a00dc025005e00a400d81648053001c28e855d0c2a18c42e2872f0066006c32f80290cb217641f5867e8053001c28e855d0c2a18c42e2800f0eb9006e019800501620664003855d00760db428e86150c62171439781d10186005c01980cf0cb20ad400d84990cbe032c2ec83210a1e069c33f8361017a0fb4115805f0ce6215c03e839c804b19ec00c80250161009e1f9824c804b19ec00c80250cf6001c001800b8022192c1f5866500160fc433040258cf600cc00d82c7003211cc003851d0aba) (ReplayFast.packedGroup 3 0x1adc3d58099012a03f407f800b0cda0dfc00a843d078a0f2c09081ab0fee00ac18e8142802b00640038417083210741f1801b03e1003600c83eb0cea003c327886d0066000c020800d06fe124c0c94001800e147400c855d0a5618c42e2862504fe002400182dd0d4a00042cc400f81620062004c03300120fcc00c40098012190400180228013190400484730032001c2ae8525000606341a380cf0cb20fac2958625002e182c327802506920ae400e826b043e01ac0d4865b070e1afc24b804900ee14ba004c0030012008c3204009800a01fc00c80070aba1474001818d0c82196406783eb0cea0024295864f0c4a)) (q (ReplayFast.packedGroup 2 0x1c2ae851d0012000c1f5800108e614ac312862d002e182c31c858b004a193c1a484ed099601ac10982b9035206d404d8479024612ac258818700261b42000c27f000e00641f586750066157428e80090006001433d807f0622000431286310c4e18bc31685c70c72171430185cd0b1600340ca81fd035e) (ReplayFast.packedGroup 1 0x110032001c2ae80090006003c01980010cb200841578042800300cc00780c30032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h42 h44 h60 h122 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u50 := (R (R (R Z4134 u42 42) u106 106) u114 114)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1091,(R u101 Z2317 101),Z3775⟩,⟨(R u1 Z389 1),(R u57 (R u26 Z1242 26) 57),(R u60 (R u50 Z2658 50) 60),Z4149⟩,⟨Z678,Z1554,Z2904,Z678⟩,⟨(R u65 Z843 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3339,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1139 7),Z2398,Z3835⟩,⟨(R (R Z490 u90 90) u106 106),(R Z1365 u28 28),(R u37 Z2716 37),(R (R Z490 u90 90) u106 106)⟩,⟨(R u7 Z722 7),Z1580,(R u60 (R u57 Z3002 57) 60),(R u7 Z722 7)⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 Z1891 101),Z3477,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z187,Z1187,(R (R Z2482 u108 108) u128 128),(R (R Z3951 u42 42) u106 106)⟩,⟨(R Z545 u67 67),Z1469,(R u126 Z2794 126),(R Z545 u67 67)⟩,⟨Z764,Z1600,Z3231,Z764⟩,⟨Z948,Z1957,Z3568,Z948⟩⟩,⟨⟨Z334,Z1213,Z2626,Z4067⟩,⟨Z605,(R u26 Z1511 26),Z2843,Z605⟩,⟨Z795,Z1653,Z3272,Z795⟩,⟨Z1021,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3632,Z1021⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1112,Z2359,Z3783⟩,⟨(R u65 Z415 65),(R u57 Z1250 57),(R u50 Z2663 50),(R u65 Z415 65)⟩,⟨Z696,Z1558,(R Z2910 u128 128),Z696⟩,⟨(R u26 Z866 26),(R u44 Z1820 44),Z3384,(R u26 Z866 26)⟩⟩,⟨⟨Z141,(R u7 Z1148 7),Z2415,Z3860⟩,⟨Z497,(R (R Z1389 u89 89) u123 123),Z2753,Z497⟩,⟨(R u71 Z733 71),Z1584,(R u57 Z3014 57),(R u71 Z733 71)⟩,⟨Z917,Z1905,Z3508,Z917⟩⟩,⟨⟨Z287,Z1195,(R (R Z2487 u108 108) u128 128),Z3983⟩,⟨Z557,(R Z1494 u89 89),Z2808,Z557⟩,⟨Z774,Z1614,Z3235,Z774⟩,⟨Z961,Z2030,Z3574,Z961⟩⟩,⟨⟨(R u7 Z342 7),Z1220,(R (R Z2644 u113 113) u123 123),Z4075⟩,⟨Z628,Z1528,(R Z2856 u103 103),Z628⟩,⟨Z799,(R Z1657 u128 128),(R u60 Z3282 60),Z799⟩,⟨Z1028,(R (R Z2222 u105 105) u123 123),Z3642,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1123,(R u126 Z2371 126),Z3792⟩,⟨Z440,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2680,Z440⟩,⟨Z702,Z1563,(R u57 Z2922 57),Z702⟩,⟨(R u50 Z877 50),Z1856,Z3412,(R u50 Z877 50)⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1167 71),Z2427,Z3864⟩,⟨(R Z515 u3 3),(R (R Z1393 u89 89) u123 123),(R u50 Z2765 50),(R Z515 u3 3)⟩,⟨(R u71 Z742 71),Z1589,(R u57 Z3118 57),(R u71 Z742 71)⟩,⟨Z924,(R u101 Z1932 101),Z3519,Z924⟩⟩,⟨⟨Z293,Z1200,(R (R u50 Z2562 50) u58 58),Z3991⟩,⟨Z583,(R (R Z1498 u89 89) u125 125),(R Z2830 u39 39),Z583⟩,⟨Z780,(R Z1632 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),Z780⟩,⟨Z970,Z2051,Z3602,Z970⟩⟩,⟨⟨(R u71 Z364 71),Z1224,(R u50 Z2648 50),Z4109⟩,⟨Z637,(R u126 Z1535 126),Z2880,Z637⟩,⟨Z803,(R u50 Z1728 50),Z3321,Z803⟩,⟨Z1053,(R u60 (R u44 Z2240 44) 60),Z3663,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1128,Z2385,Z3825⟩,⟨(R u26 Z457 26),(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R Z2695 u114 114) u124 124),(R u26 Z457 26)⟩,⟨(R u7 Z707 7),Z1569,(R u57 Z2927 57),(R u7 Z707 7)⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z1868 u108 108),Z3456,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨Z182,(R u71 Z1174 71),(R u44 Z2442 44),Z3880⟩,⟨Z526,Z1437,(R u126 Z2781 126),Z526⟩,⟨(R u71 Z749 71),Z1594,(R u126 (R u122 Z3203 122) 126),(R u71 Z749 71)⟩,⟨(R Z940 u3 3),(R u101 Z1938 101),Z3551,(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z320 71),Z1205,Z2594,(R (R Z4041 u42 42) u106 106)⟩,⟨(R Z596 u108 108),Z1503,Z2836,(R Z596 u108 108)⟩,⟨Z788,Z1637,(R (R Z3263 u123 123) u125 125),Z788⟩,⟨Z1000,Z2056,Z3615,Z1000⟩⟩,⟨⟨(R u71 Z368 71),Z1228,Z2653,(R (R Z4135 u42 42) u106 106)⟩,⟨Z652,(R u126 Z1542 126),Z2886,Z652⟩,⟨(R u1 Z814 1),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3328,(R u1 Z814 1)⟩,⟨(R Z1070 u69 69),(R u37 Z2291 37),Z3733,(R Z1070 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1098,(R (R Z2325 u105 105) u125 125),Z3776⟩,⟨(R u1 Z392 1),(R u57 (R u26 Z1244 26) 57),(R u50 Z2660 50),Z4161⟩,⟨Z681,Z1555,(R Z2906 u128 128),Z681⟩,⟨(R u65 Z849 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3352,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1143 7),Z2409,Z3854⟩,⟨(R (R Z491 u90 90) u106 106),Z1373,(R u101 Z2729 101),(R (R Z491 u90 90) u106 106)⟩,⟨(R u7 Z723 7),Z1581,(R u60 (R u57 Z3003 57) 60),(R u7 Z723 7)⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1892 101),Z3500,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R Z188 u67 67),Z1191,(R (R Z2484 u108 108) u128 128),Z3956⟩,⟨Z546,Z1470,Z2795,Z546⟩,⟨Z768,Z1604,Z3232,Z768⟩,⟨Z950,Z2011,Z3569,Z950⟩⟩,⟨⟨(R u7 Z339 7),Z1215,Z2639,(R (R Z4070 u42 42) u106 106)⟩,⟨Z609,(R u26 Z1512 26),Z2847,Z609⟩,⟨Z796,(R Z1654 u128 128),Z3273,Z796⟩,⟨Z1022,(R (R Z2218 u105 105) u108 108),Z3633,Z1022⟩⟩⟩,⟨⟨⟨Z35,Z1115,(R u126 Z2365 126),Z3784⟩,⟨(R u65 Z418 65),(R u57 Z1251 57),(R u60 Z2665 60),(R u65 Z418 65)⟩,⟨Z699,Z1559,(R Z2911 u128 128),Z699⟩,⟨(R u50 Z868 50),Z1822,Z3385,(R u50 Z868 50)⟩⟩,⟨⟨Z155,(R u71 Z1158 71),Z2418,Z3861⟩,⟨Z500,(R (R Z1390 u89 89) u123 123),(R u50 Z2754 50),Z500⟩,⟨(R u71 Z736 71),Z1585,(R u60 (R (R Z3074 u28 28) u58 58) 60),(R u71 Z736 71)⟩,⟨Z919,(R u37 Z1906 37),Z3509,Z919⟩⟩,⟨⟨Z289,Z1197,(R u57 (R u50 Z2490 50) 57),Z3984⟩,⟨(R u44 Z559 44),(R (R Z1495 u89 89) u125 125),Z2811,(R u44 Z559 44)⟩,⟨Z775,(R Z1628 u28 28),Z3236,Z775⟩,⟨(R Z964 u67 67),Z2031,Z3575,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z344 7),Z1221,(R Z2645 u123 123),Z4078⟩,⟨Z629,Z1529,(R Z2858 u103 103),Z629⟩,⟨Z800,(R Z1658 u128 128),(R u60 Z3283 60),Z800⟩,⟨(R Z1046 u5 5),(R u60 (R u44 Z2229 44) 60),Z3644,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1124,(R u126 Z2375 126),Z3818⟩,⟨(R u26 Z443 26),(R (R (R u26 Z1311 26) u28 28) u58 58),Z2683,(R u26 Z443 26)⟩,⟨Z703,Z1564,(R u57 Z2923 57),Z703⟩,⟨(R u26 Z878 26),(R Z1865 u108 108),Z3424,(R u26 Z878 26)⟩⟩,⟨⟨Z178,(R u71 Z1169 71),(R Z2432 u103 103),Z3866⟩,⟨Z522,Z1425,(R u50 Z2766 50),Z522⟩,⟨(R u71 Z745 71),Z1590,(R u57 Z3123 57),(R u71 Z745 71)⟩,⟨Z926,(R u101 Z1933 101),Z3524,Z926⟩⟩,⟨⟨(R Z295 u69 69),Z1201,(R (R u50 Z2563 50) u58 58),Z3992⟩,⟨Z593,(R (R Z1499 u89 89) u125 125),(R Z2832 u39 39),Z593⟩,⟨Z783,Z1633,(R (R (R Z3259 u123 123) u125 125) u128 128),Z783⟩,⟨(R Z992 u28 28),Z2052,Z3610,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),Z1225,(R u60 (R u50 Z2649 50) 60),Z4110⟩,⟨Z644,(R u126 Z1536 126),Z2881,Z644⟩,⟨Z804,(R (R Z1734 u33 33) u42 42),Z3322,Z804⟩,⟨Z1054,(R u60 (R u44 Z2242 44) 60),Z3665,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1132 7),Z2388,Z3828⟩,⟨(R Z462 u42 42),Z1341,(R (R Z2697 u114 114) u124 124),(R Z462 u42 42)⟩,⟨(R u7 Z710 7),Z1571,(R (R u57 Z2929 57) u58 58),(R u7 Z710 7)⟩,⟨(R u50 (R u26 Z884 26) 50),(R Z1869 u108 108),Z3463,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z184,(R u71 Z1175 71),Z2444,Z3881⟩,⟨Z529,(R (R Z1444 u90 90) u124 124),Z2783,Z529⟩,⟨(R u71 Z751 71),Z1595,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R u71 Z751 71)⟩,⟨(R Z943 u3 3),(R u101 Z1939 101),Z3563,(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z321 71),Z1209,Z2615,(R (R Z4056 u42 42) u106 106)⟩,⟨(R Z597 u108 108),(R u26 Z1505 26),Z2837,(R Z597 u108 108)⟩,⟨Z790,Z1638,(R u60 Z3269 60),Z790⟩,⟨Z1017,Z2057,Z3616,Z1017⟩⟩,⟨⟨(R u71 Z369 71),Z1231,Z2654,(R (R Z4136 u42 42) u106 106)⟩,⟨Z658,(R u126 Z1546 126),Z2888,Z658⟩,⟨(R u1 Z817 1),Z1765,Z3333,(R u1 Z817 1)⟩,⟨(R Z1072 u69 69),Z2299,Z3756,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1106,Z2329,Z3778⟩,⟨(R u1 Z396 1),(R u57 (R u26 Z1245 26) 57),(R u60 (R u50 Z2661 50) 60),(R u1 Z396 1)⟩,⟨Z682,Z1556,(R Z2907 u128 128),Z682⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3353,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1145 7),Z2411,Z3858⟩,⟨Z493,Z1384,(R u101 Z2742 101),Z493⟩,⟨(R u7 Z725 7),Z1582,(R u57 Z3010 57),(R u7 Z725 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1901 101),Z3505,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R Z190 u67 67),Z1193,(R Z2485 u128 128),(R (R Z3971 u42 42) u106 106)⟩,⟨(R u44 Z550 44),Z1472,(R u126 Z2799 126),(R u44 Z550 44)⟩,⟨Z770,Z1605,Z3233,Z770⟩,⟨Z952,Z2025,Z3570,Z952⟩⟩,⟨⟨(R u7 Z340 7),Z1217,(R (R Z2641 u113 113) u123 123),Z4071⟩,⟨Z611,(R u26 Z1517 26),Z2850,Z611⟩,⟨Z797,(R Z1655 u128 128),Z3274,Z797⟩,⟨Z1023,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3635,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1118,(R u126 Z2369 126),Z3786⟩,⟨(R u65 Z424 65),(R u57 Z1253 57),(R u60 Z2667 60),(R u65 Z424 65)⟩,⟨Z700,Z1560,(R u57 Z2919 57),Z700⟩,⟨(R u50 (R u26 Z873 26) 50),Z1831,Z3386,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨Z158,(R u71 Z1163 71),Z2420,Z3862⟩,⟨Z509,(R (R Z1391 u89 89) u123 123),Z2757,Z509⟩,⟨(R u71 Z739 71),Z1586,(R u57 Z3116 57),(R u71 Z739 71)⟩,⟨Z921,(R u37 Z1908 37),Z3512,Z921⟩⟩,⟨⟨Z290,Z1198,(R u57 (R u50 Z2493 50) 57),Z3987⟩,⟨(R u44 Z564 44),(R (R Z1496 u89 89) u125 125),Z2813,(R u44 Z564 44)⟩,⟨Z777,(R Z1629 u28 28),Z3237,Z777⟩,⟨(R Z966 u67 67),(R Z2033 u39 39),Z3579,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z362 71),Z1222,(R (R Z2646 u113 113) u123 123),(R (R Z4105 u42 42) u106 106)⟩,⟨Z631,(R u126 Z1530 126),Z2859,Z631⟩,⟨Z801,Z1712,Z3317,Z801⟩,⟨(R Z1047 u5 5),(R u60 (R u44 Z2231 44) 60),Z3645,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1126,(R Z2377 u106 106),Z3823⟩,⟨(R u26 Z446 26),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2692,(R u26 Z446 26)⟩,⟨Z704,Z1566,(R u57 Z2925 57),Z704⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z1866 u108 108),Z3443,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨Z179,(R u71 Z1171 71),(R Z2434 u103 103),Z3868⟩,⟨Z523,Z1426,Z2769,Z523⟩,⟨(R u71 Z746 71),Z1591,(R u126 (R u122 Z3201 122) 126),(R u71 Z746 71)⟩,⟨Z932,(R u101 Z1936 101),Z3534,Z932⟩⟩,⟨⟨(R Z298 u69 69),Z1202,(R (R u50 Z2565 50) u58 58),(R (R Z4008 u42 42) u106 106)⟩,⟨(R Z594 u108 108),Z1500,Z2833,(R Z594 u108 108)⟩,⟨Z785,Z1634,(R (R (R Z3260 u123 123) u125 125) u128 128),Z785⟩,⟨(R Z994 u28 28),Z2054,Z3613,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z366 71),Z1226,(R u50 Z2651 50),(R (R Z4132 u42 42) u106 106)⟩,⟨(R Z647 u69 69),Z1540,Z2884,(R Z647 u69 69)⟩,⟨Z805,Z1751,Z3324,Z805⟩,⟨Z1058,(R u60 (R u44 Z2243 44) 60),Z3666,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u7 Z1135 7),Z2392,Z3829⟩,⟨Z467,(R Z1363 u28 28),(R (R Z2699 u114 114) u124 124),Z467⟩,⟨(R u7 Z713 7),Z1572,(R u60 (R u57 Z3000 57) 60),(R u7 Z713 7)⟩,⟨Z891,(R Z1870 u108 108),Z3469,Z891⟩⟩,⟨⟨Z185,Z1182,Z2459,Z3883⟩,⟨Z535,(R (R Z1446 u90 90) u124 124),(R u126 Z2788 126),Z535⟩,⟨Z758,Z1597,Z3211,Z758⟩,⟨Z945,(R u101 Z1940 101),Z3564,Z945⟩⟩,⟨⟨(R u71 Z330 71),Z1210,Z2616,Z4058⟩,⟨(R Z598 u108 108),(R u26 Z1506 26),Z2839,(R Z598 u108 108)⟩,⟨Z791,Z1643,(R u60 Z3270 60),Z791⟩,⟨Z1018,(R Z2060 u103 103),Z3619,Z1018⟩⟩,⟨⟨(R u71 Z370 71),Z1233,(R u60 Z2656 60),(R (R Z4139 u42 42) u106 106)⟩,⟨Z664,(R Z1547 u90 90),Z2895,Z664⟩,⟨Z833,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3335,Z833⟩,⟨(R Z1075 u69 69),(R u101 Z2304 101),Z3762,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1108,(R u126 Z2358 126),Z3780⟩,⟨(R u1 Z398 1),(R u57 Z1248 57),(R u60 (R u50 Z2662 50) 60),(R u1 Z398 1)⟩,⟨Z685,Z1557,(R Z2909 u128 128),Z685⟩,⟨Z864,Z1818,Z3382,Z864⟩⟩,⟨⟨Z87,(R u7 Z1146 7),Z2414,Z3859⟩,⟨Z496,(R Z1388 u89 89),(R (R Z2748 u113 113) u125 125),Z496⟩,⟨Z728,Z1583,(R u57 Z3012 57),Z728⟩,⟨(R (R Z916 u90 90) u114 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3506,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z247,Z1194,(R (R Z2486 u108 108) u128 128),Z3973⟩,⟨(R u44 Z555 44),Z1475,Z2806,(R u44 Z555 44)⟩,⟨Z772,Z1606,Z3234,Z772⟩,⟨Z958,Z2028,Z3572,Z958⟩⟩,⟨⟨(R u7 Z341 7),Z1219,(R (R Z2642 u113 113) u123 123),Z4072⟩,⟨(R Z621 u5 5),(R Z1524 u62 62),(R Z2855 u103 103),(R Z621 u5 5)⟩,⟨Z798,(R Z1656 u128 128),(R u60 Z3281 60),Z798⟩,⟨Z1025,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3639,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1121,Z2370,Z3789⟩,⟨(R (R Z436 u89 89) u105 105),(R u26 Z1305 26),Z2679,(R (R Z436 u89 89) u105 105)⟩,⟨Z701,Z1562,(R u57 Z2920 57),Z701⟩,⟨(R u26 Z875 26),(R u44 Z1833 44),Z3390,(R u26 Z875 26)⟩⟩,⟨⟨Z161,(R u71 Z1165 71),Z2421,Z3863⟩,⟨Z512,(R Z1392 u123 123),(R u50 Z2760 50),Z512⟩,⟨(R u71 Z740 71),Z1588,(R u57 Z3117 57),(R u71 Z740 71)⟩,⟨Z922,(R u37 Z1911 37),Z3515,Z922⟩⟩,⟨⟨Z291,Z1199,(R u57 (R u50 Z2497 50) 57),(R (R Z3990 u42 42) u106 106)⟩,⟨Z577,(R Z1497 u125 125),Z2815,Z577⟩,⟨Z778,(R Z1631 u28 28),Z3257,Z778⟩,⟨(R Z969 u67 67),Z2049,Z3589,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z363 71),Z1223,Z2647,Z4106⟩,⟨Z635,Z1534,Z2863,Z635⟩,⟨Z802,(R u50 Z1724 50),Z3319,Z802⟩,⟨Z1051,(R u60 (R u44 Z2233 44) 60),Z3651,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1127,Z2382,Z3824⟩,⟨(R u26 Z452 26),(R (R u26 Z1313 26) u58 58),(R (R Z2694 u114 114) u124 124),(R u26 Z452 26)⟩,⟨Z705,Z1568,(R u57 Z2926 57),Z705⟩,⟨(R u50 Z880 50),Z1867,Z3445,(R u50 Z880 50)⟩⟩,⟨⟨Z181,(R u71 Z1172 71),Z2435,Z3875⟩,⟨Z525,Z1428,(R u50 Z2772 50),Z525⟩,⟨(R u71 Z748 71),Z1592,(R u126 (R u122 Z3202 122) 126),(R u71 Z748 71)⟩,⟨Z935,(R u101 Z1937 101),Z3545,Z935⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1203,(R (R u50 Z2567 50) u58 58),Z4010⟩,⟨(R Z595 u108 108),(R u26 Z1501 26),Z2834,(R Z595 u108 108)⟩,⟨Z787,Z1635,(R (R Z3262 u123 123) u128 128),Z787⟩,⟨(R Z996 u28 28),Z2055,Z3614,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),Z1227,(R u60 Z2652 60),(R (R Z4133 u42 42) u106 106)⟩,⟨(R Z651 u69 69),(R u126 Z1541 126),Z2885,(R Z651 u69 69)⟩,⟨Z808,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3325,Z808⟩,⟨Z1064,Z2276,Z3691,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u7 Z1137 7),Z2395,Z3830⟩,⟨Z477,(R Z1364 u28 28),Z2700,Z477⟩,⟨(R u7 Z714 7),Z1579,(R u60 (R u57 Z3001 57) 60),(R u7 Z714 7)⟩,⟨Z902,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3472,Z902⟩⟩,⟨⟨Z186,Z1184,Z2476,Z3945⟩,⟨(R Z541 u67 67),Z1447,(R u126 Z2793 126),(R Z541 u67 67)⟩,⟨Z761,Z1598,Z3225,Z761⟩,⟨Z947,(R u101 Z1941 101),Z3566,Z947⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1212,Z2618,Z4061⟩,⟨Z602,Z1508,Z2841,Z602⟩,⟨Z794,Z1646,(R u60 Z3271 60),Z794⟩,⟨Z1019,Z2214,Z3620,Z1019⟩⟩,⟨⟨Z386,(R u57 (R u26 Z1239 26) 57),Z2657,Z4143⟩,⟨Z671,Z1553,Z2897,Z671⟩,⟨(R u65 Z840 65),Z1799,Z3337,(R u65 Z840 65)⟩,⟨Z1076,(R u101 Z2311 101),Z3763,Z1076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
