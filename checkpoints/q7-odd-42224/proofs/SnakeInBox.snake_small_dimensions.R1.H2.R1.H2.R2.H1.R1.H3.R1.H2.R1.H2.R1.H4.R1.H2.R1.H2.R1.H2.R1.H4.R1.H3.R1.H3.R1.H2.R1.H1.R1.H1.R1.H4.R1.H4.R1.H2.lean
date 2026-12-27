import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2401275 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033983072) (lf 155653) (lf 155653)) (lf 11879686313) (lf 123709890978005) (lf 3252619)) (node (lf 1466515) (lf 69823216705567) (lf 8634112179769926238370) (lf 3227975)) (node (lf 14832345229) (lf 1695949) (lf 16980484325) (lf 3211649)) (node (lf 100616656707747) (lf 14832836821) (lf 1040503) (lf 13087604776))) (node (node (node (lf 1122439) (lf 15302516836) (lf 1122439) (lf 1122439)) (lf 3959840787) (lf 9298154428528259072156) (lf 3260687)) (node (lf 30238650343447) (lf 140200551833775) (lf 108203214782563847118798918) (lf 3359063)) (node (lf 8191210140627843104918) (lf 14832738501) (lf 17114718383) (lf 14228185172)) (node (lf 1333122667527872550) (lf 9076798001593970114710) (lf 860249) (lf 116559775957036))) (node (node (node (lf 24740957921293) (lf 138552827412566) (lf 24740957921293) (lf 24740957921293)) (lf 11437512784544503578646) (lf 9371954918371161129118) (lf 3277089)) (node (lf 6715326495144419672198) (lf 1614019) (lf 7047258153) (lf 3457381)) (node (lf 10805780625) (lf 15101206733) (lf 130857454665904) (lf 10200973336)) (node (lf 1351139265060642828) (lf 15101272279) (lf 17114816699) (lf 15301640244))) (node (node (lf 1140957193) (lf 11585104751532957909034) (lf 1013431976714764448) (lf 3522869)) (node (lf 7969822190145161576584) (lf 12027736546106338197510) (lf 16040960235) (lf 3375481)) (node (lf 15369347241) (lf 14430150867) (lf 2007219) (lf 100066027552796)) (node (lf 12819226795) (lf 14832853147) (lf 140204578824383) (lf 13087752250)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 11879653521) (lf 123709890928845) (lf 3449251)) (node (lf 10537345171) (lf 12819325111) (lf 13134568226422340206660) (lf 3244363)) (node (lf 6375596059) (lf 1794255) (lf 16980484269) (lf 11275395112)) (node (lf 127005875314855) (lf 1761367) (lf 8523800631) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 16913129596) (lf 1122313) (lf 1122313)) (lf 12550824099) (lf 105785658228184424664121374) (lf 3162391)) (node (lf 47832447049751) (lf 1564833) (lf 131407277777063) (lf 3178841)) (node (lf 53328528777241) (lf 14832738445) (lf 9372022478413690945710) (lf 15033491552)) (node (lf 11342766217) (lf 48934106603545) (lf 8389615675) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 135802505322647) (lf 6510321753) (lf 3408169)) (node (lf 1253401) (lf 1613893) (lf 1908967) (lf 3457383)) (node (lf 8264866511433774596240) (lf 14027432081) (lf 974899) (lf 10201194520)) (node (lf 1941677) (lf 123709622493337) (lf 8389615725) (lf 102266795671606))) (node (node (lf 3288604689) (lf 1532077) (lf 1859683) (lf 3473719)) (node (lf 50031738724379) (lf 15637995717) (lf 16040943787) (lf 3506553)) (node (lf 15302230178) (lf 14430134419) (lf 2023603) (lf 13892812828)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 1148555360443678942) (lf 117660227125306)))) (node (node (node (node (lf 106663500726406) (lf 17047249022) (lf 106663500726406) (lf 106663500726406)) (lf 3691421747) (lf 123709890863261) (lf 3383707)) (node (lf 10470228114) (lf 12819292335) (lf 1603340847951945796) (lf 3195219)) (node (lf 12819112095) (lf 1053962173398220994) (lf 1957999) (lf 12214255623)) (node (lf 127005875364007) (lf 103367511432038939215151126) (lf 17114783975) (lf 138549740404776))) (node (node (node (lf 9739988966106397196292) (lf 123159530176596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 20669964338) (lf 123710025195679) (lf 3408153)) (node (lf 118207768879251) (lf 1515681) (lf 8781695141208057757862) (lf 3211615)) (node (lf 10805829789) (lf 663631) (lf 16040927409) (lf 15436144742)) (node (lf 32438747504683) (lf 6510288981) (lf 8255266875) (lf 12482723892))) (node (node (node (lf 1187975) (lf 139653278580836) (lf 1187975) (lf 1187975)) (lf 9076626847213796245654) (lf 123710025212113) (lf 3457325)) (node (lf 1261056275853262856) (lf 11953940561512599404548) (lf 15638241449) (lf 3285391)) (node (lf 1368227) (lf 15101206673) (lf 811091) (lf 123155503644696)) (node (lf 7449485359) (lf 6241869907) (lf 16980599021) (lf 13893025846))) (node (node (lf 11879587985) (lf 2072749) (lf 7181492323) (lf 3391803)) (node (lf 120409073868947) (lf 15638143113) (lf 59930565189677) (lf 3391869)) (node (lf 56627600613411) (lf 51133264076869) (lf 1859795) (lf 125354795368476)) (node (lf 26941055115281) (lf 51133398294557) (lf 1148553160883421374) (lf 138550948364346)))) (node (node (node (node (lf 73735) (lf 14362992726) (lf 73735) (lf 73735)) (lf 3959873587) (lf 9298167940976811344076) (lf 3195149)) (node (lf 1237015) (lf 17114325151) (lf 9003074085041039229124) (lf 3424597)) (node (lf 14966579355) (lf 5167947789) (lf 17114718443) (lf 1695751)) (node (lf 8486322024707295297670) (lf 8191327264458147414166) (lf 16577781943) (lf 102266124582956))) (node (node (node (lf 11342585993) (lf 139652204838996) (lf 11342585993) (lf 11342585993)) (lf 1499191) (lf 140202699612375) (lf 3277083)) (node (lf 100615985488019) (lf 565315) (lf 1908841) (lf 3490145)) (node (lf 10805813401) (lf 1712335) (lf 130857723298000) (lf 17046757502)) (node (lf 129204361732267) (lf 12691792317210438565912) (lf 16980599003) (lf 1695796))) (node (node (lf 1433735) (lf 12416639129) (lf 123709890961617) (lf 3391797)) (node (lf 10268893321) (lf 125908377247941) (lf 7449976939) (lf 3359091)) (node (lf 11476983971) (lf 5704933395) (lf 2023669) (lf 139648178307096)) (node (lf 11879702699) (lf 104576584825608357357961242) (lf 8523735103) (lf 125356540198966))) (node (node (lf 1204243) (lf 34638576148527) (lf 15369789603) (lf 3547567)) (node (lf 1279072873855819802) (lf 1044953874094915720) (lf 15906726117) (lf 3539325)) (node (lf 30239724199971) (lf 1531274456545771588) (lf 16980549861) (lf 94569274638376)) (node (lf 11879702697) (lf 51132995575837) (lf 211114689265760) (lf 14227767363))))) (node (node (node (node (node (lf 286739) (lf 15301640259) (lf 286739) (lf 286739)) (lf 11879686289) (lf 139103322218715) (lf 3285391)) (node (lf 10403111059) (lf 69823216672815) (lf 1876069) (lf 3260743)) (node (lf 1810589) (lf 1679555) (lf 15906676941) (lf 3342721)) (node (lf 127004935774371) (lf 14832804037) (lf 974951) (lf 11274936360))) (node (node (node (lf 1237127) (lf 15435874383) (lf 1237127) (lf 1237127)) (lf 12550856883) (lf 9298167940976408625308) (lf 3293455)) (node (lf 47830836387863) (lf 140200551833759) (lf 108203214782563847118798886) (lf 3408215)) (node (lf 1318945) (lf 15906480325) (lf 140203773485287) (lf 14362001415)) (node (lf 1333122667058085896) (lf 1777753) (lf 206716105719896) (lf 117659287601196))) (node (node (node (lf 24740957888517) (lf 139652339056726) (lf 24740957888517) (lf 24740957888517)) (lf 11437512780695877238806) (lf 9371950412022486253726) (lf 3359011)) (node (lf 7895918115861830975622) (lf 1630403) (lf 15638257893) (lf 3539301)) (node (lf 123705863905425) (lf 1712333) (lf 129757943038128) (lf 100065759117336)) (node (lf 11879686315) (lf 123709622509721) (lf 16846250171) (lf 15435874356))) (node (node (lf 2214731785) (lf 11585104751532957909018) (lf 1013431976714698912) (lf 3359031)) (node (lf 1269787) (lf 15503909063) (lf 16846266603) (lf 3408249)) (node (lf 11544101026) (lf 14698586323) (lf 2056439) (lf 102265050841116)) (node (lf 16040452267) (lf 14967070931) (lf 140204578693311) (lf 12482895930)))) (node (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 1450153) (lf 139103322218709) (lf 3482023)) (node (lf 14295441555) (lf 12819325103) (lf 1603340847951945826) (lf 3260747)) (node (lf 4228112407) (lf 1925327) (lf 15906480301) (lf 11543830572)) (node (lf 100617059360931) (lf 48934106587159) (lf 7986798679) (lf 123156577386536))) (node (node (node (lf 13745036271621) (lf 17046683727) (lf 13745036271621) (lf 13745036271621)) (lf 837769598262853778) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 84023517438318590189256710) (lf 12819308705) (lf 131407143297191) (lf 3277145)) (node (lf 53328528744465) (lf 15906480269) (lf 16040960233) (lf 15301640199)) (node (lf 15637749927) (lf 6510288983) (lf 8523833451) (lf 138550008840236))) (node (node (node (lf 112711552868493) (lf 139653010145376) (lf 112711552868493) (lf 112711552868493)) (lf 7010591510958326464662) (lf 6510288929) (lf 3457321)) (node (lf 48929945346057) (lf 46734412128261) (lf 15638257833) (lf 3539303)) (node (lf 1335331) (lf 1843409) (lf 1007715) (lf 13892780056)) (node (lf 15906218125) (lf 14564368537) (lf 8389615709) (lf 12214362166))) (node (node (lf 10805715081) (lf 1532061) (lf 6913040483) (lf 3506487)) (node (lf 10404368998033204142098) (lf 14564335815) (lf 9224444023324234498218) (lf 3539321)) (node (lf 15302230184) (lf 14698569875) (lf 2056419) (lf 116558702215196)) (node (lf 8781505959783715651750) (lf 1810525) (lf 1148555360443678910) (lf 123157785346106)))) (node (node (node (node (lf 4630585349) (lf 14227767375) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 139103322218653) (lf 3178761)) (node (lf 14228324498) (lf 12819292319) (lf 15369789637) (lf 3227987)) (node (lf 14966595743) (lf 1679437) (lf 13503516619794991923246) (lf 12214919222)) (node (lf 6715398561535624495238) (lf 103367511405016791359471638) (lf 17114783959) (lf 139649252048936))) (node (node (node (lf 9740061023700435124228) (lf 125358553464916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 20669964338) (lf 140202833862871) (lf 3490073)) (node (lf 100615985504407) (lf 1450145) (lf 9076843046387410583718) (lf 3244383)) (node (lf 10805829785) (lf 647239) (lf 16040730801) (lf 16912449543)) (node (lf 32438613270563) (lf 53332287332377) (lf 8255135803) (lf 548916))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 9076653869361651826838) (lf 123710025212065) (lf 3309873)) (node (lf 10330573015638421454856) (lf 14295867589) (lf 15638241449) (lf 3309935)) (node (lf 1400995) (lf 1728595) (lf 811059) (lf 125354526933016)) (node (lf 4228243495) (lf 6241869851) (lf 16980484317) (lf 116560447045686))) (node (node (lf 14027071633) (lf 2072733) (lf 6913024035) (lf 3211583)) (node (lf 837756402579759250) (lf 1044953874766020804) (lf 68726792429613) (lf 3416479)) (node (lf 30239724216359) (lf 12544200349672429731908) (lf 1859763) (lf 126454307012636)) (node (lf 1369121227842879504) (lf 68725987057749) (lf 1040509) (lf 139650460008506)))) (node (node (node (node (lf 188423) (lf 15033172047) (lf 188423) (lf 188423)) (lf 3691405347) (lf 8265136760400524181660) (lf 3162383)) (node (lf 17044108140563) (lf 105015911309487) (lf 1892455) (lf 3473749)) (node (lf 12819095703) (lf 14027432133) (lf 16040943791) (lf 1105999)) (node (lf 1384489) (lf 9076798002144061571222) (lf 16577650871) (lf 13087637548))) (node (node (node (lf 11342651529) (lf 123159664394326) (lf 11342651529) (lf 11342651529)) (lf 34638307581975) (lf 140202699612319) (lf 3326235)) (node (lf 118208171532435) (lf 581699) (lf 7047274597) (lf 3514795)) (node (lf 123705863938201) (lf 1695943) (lf 130857723297968) (lf 85772107743256)) (node (lf 837765199746654370) (lf 123709622509781) (lf 16980598971) (lf 14227767348))) (node (node (lf 1433759) (lf 101717107875993) (lf 123709622460577) (lf 3424565)) (node (lf 14563877015) (lf 1026937276964839618) (lf 7315742763) (lf 3391859)) (node (lf 12013854883) (lf 6107619411) (lf 2056437) (lf 92369446043676)) (node (lf 12819243183) (lf 14967087323) (lf 69826438225983) (lf 126456051843126))) (node (node (lf 1812127763) (lf 34638576148511) (lf 15772475619) (lf 3178821)) (node (lf 1279072873855819788) (lf 1044953874766020744) (lf 16980484331) (lf 3359103)) (node (lf 56628540137507) (lf 1531274456747122756) (lf 16980549845) (lf 11274715176)) (node (lf 11879702697) (lf 68725718556701) (lf 3162371) (lf 14228676692))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450157) (lf 123709890977949) (lf 3350935)) (node (lf 12013723795) (lf 69823216672799) (lf 57731139264581) (lf 3342663)) (node (lf 1302559) (lf 1794253) (lf 15906676909) (lf 10201653272)) (node (lf 100617059377319) (lf 16443482325) (lf 974935) (lf 13892911144))) (node (node (node (lf 1368199) (lf 15436734566) (lf 1368199) (lf 1368199)) (lf 12282388643) (lf 1826911) (lf 3326223)) (node (lf 47832447000599) (lf 1564857) (lf 108203214755541699262988326) (lf 3490135)) (node (lf 18144022470681) (lf 13758931085) (lf 140203773485231) (lf 14362402902)) (node (lf 1333122667527872520) (lf 53332287348821) (lf 2056315) (lf 123156845821996))) (node (node (node (lf 42334217805837) (lf 125359358771296) (lf 42334217805837) (lf 42334217805837)) (lf 11437512784544503480342) (lf 1843297) (lf 3457315)) (node (lf 7896026202252887867526) (lf 1728707) (lf 15638257893) (lf 3359079)) (node (lf 15100813465) (lf 15101206733) (lf 974947) (lf 102264782405656)) (node (lf 1450157) (lf 14564384921) (lf 16846119099) (lf 16912449588))) (node (node (lf 3288473609) (lf 12819325099) (lf 1013431976446263456) (lf 3408183)) (node (lf 32437673631771) (lf 8486466157489704943750) (lf 15906726059) (lf 3449251)) (node (lf 125355869667490) (lf 14295916691) (lf 2023651) (lf 13087506460)) (node (lf 12819226791) (lf 16846151899) (lf 140204310388927) (lf 13893058618)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 11879653521) (lf 123709890928797) (lf 3514795)) (node (lf 14295474323) (lf 12819325087) (lf 1603338648727339076) (lf 3293515)) (node (lf 6375858207) (lf 1794243) (lf 139104127590605) (lf 425991)) (node (lf 127005338427555) (lf 48934106488855) (lf 7986798647) (lf 125355600674856))) (node (node (node (lf 22541666164741) (lf 17047347326) (lf 22541666164741) (lf 22541666164741)) (lf 20669964338) (lf 123710025195735) (lf 3326231)) (node (lf 84023517546408279781031942) (lf 12819243169) (lf 9076870068535266394310) (lf 3359067)) (node (lf 10625756950164884652048) (lf 8707854109071898083468) (lf 16040960209) (lf 15301927012)) (node (lf 128105521160359) (lf 53332287348761) (lf 8523833435) (lf 139649520484396))) (node (node (node (lf 112161730035853) (lf 126459138850916) (lf 112161730035853) (lf 112161730035853)) (lf 9076653869361651925158) (lf 106389051217826615441096736) (lf 3522857)) (node (lf 1261025489527685128) (lf 55531042021381) (lf 15638257833) (lf 3309933)) (node (lf 2886000675) (lf 15101206673) (lf 1007699) (lf 116558433779736)) (node (lf 1433647) (lf 15101272217) (lf 8389501021) (lf 13087719478))) (node (node (lf 11879456905) (lf 2072763) (lf 7181475939) (lf 3522871)) (node (lf 10404369013426501148690) (lf 15638077639) (lf 1941613) (lf 3187075)) (node (lf 1368103) (lf 1744981) (lf 2056403) (lf 117658213859356)) (node (lf 1450033) (lf 53332555817045) (lf 1148555360443547838) (lf 125356808634426)))) (node (node (node (node (lf 4630618117) (lf 14228774996) (lf 4630618117) (lf 4630618117)) (lf 3557187619) (lf 139103053717709) (lf 3211529)) (node (lf 14228357266) (lf 17114325175) (lf 15906709733) (lf 3375445)) (node (lf 10671579287) (lf 6241755205) (lf 13503584176538449985582) (lf 12483354682)) (node (lf 8486285992611741450374) (lf 103367511432038939215052822) (lf 17114783927) (lf 11543150636))) (node (node (node (lf 92919001391241) (lf 126458065109076) (lf 92919001391241) (lf 92919001391241)) (lf 20669964338) (lf 123710025162911) (lf 3522841)) (node (lf 118208171548823) (lf 12416589985) (lf 9076870068535266164902) (lf 3277151)) (node (lf 123705863954585) (lf 778319) (lf 15906709713) (lf 16912539772)) (node (lf 58827831877675) (lf 5973385241) (lf 17114833147) (lf 1597492))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 9076653868811560468630) (lf 123710025179297) (lf 3326257)) (node (lf 1261056276323049480) (lf 15369609413) (lf 1908905) (lf 3342703)) (node (lf 1466531) (lf 5839167571) (lf 679987) (lf 126454038577176)) (node (lf 7449468967) (lf 6376087579) (lf 1139548161054703836) (lf 117659958689846))) (node (node (lf 14027202705) (lf 138550948757660) (lf 15504023779) (lf 3277119)) (node (lf 981871590655615122) (lf 972891882010476680) (lf 59930162339885) (lf 3441021)) (node (lf 56628003282983) (lf 1531274456747122770) (lf 1728691) (lf 138548935098396)) (node (lf 11879702701) (lf 53332555767837) (lf 1040481) (lf 1695811)))) (node (node (node (node (lf 319495) (lf 15034081376) (lf 319495) (lf 319495)) (lf 3691405331) (lf 9298167940976811344028) (lf 3211535)) (node (lf 30238247673875) (lf 140200551866551) (lf 57731273482279) (lf 3490133)) (node (lf 14966579351) (lf 14832771277) (lf 17114718439) (lf 1695879)) (node (lf 57727112241161) (lf 9076770979996205891734) (lf 1144050110474928310) (lf 11543371820))) (node (node (node (lf 756688309946753158) (lf 125358687682646) (lf 756688309946753158) (lf 756688309946753158)) (lf 11437260579116744491030) (lf 140202699579551) (lf 3490077)) (node (lf 118209782145171) (lf 680003) (lf 57731273498665) (lf 3375461)) (node (lf 10805813393) (lf 1827023) (lf 1071986469257216176) (lf 92369177608216)) (node (lf 1053937981860438178) (lf 14564384981) (lf 17114816747) (lf 14362001460))) (node (node (lf 927837191354318982) (lf 12416524441) (lf 1013431976714764496) (lf 3473717)) (node (lf 88520954929289) (lf 1630279) (lf 7449960491) (lf 3539315)) (node (lf 11611218083) (lf 5839151123) (lf 2007267) (lf 94568469331996)) (node (lf 16040468655) (lf 14832853203) (lf 115457101795695841518534718) (lf 138550679928886))) (node (node (lf 10109185075051814371347) (lf 69823216705591) (lf 15504007331) (lf 3195205)) (node (lf 1319069) (lf 1044953874766004360) (lf 15906726061) (lf 3383707)) (node (lf 56628540203047) (lf 14832804051) (lf 16443547861) (lf 100066832859176)) (node (lf 1450159) (lf 68725718491165) (lf 3195139) (lf 14362894422))))) (node (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 139103053766869) (lf 3416479)) (node (lf 12013756563) (lf 11732696719070832476190) (lf 59930430971973) (lf 3195211)) (node (lf 2080595991) (lf 1925325) (lf 16980484301) (lf 10470088732)) (node (lf 127005338443943) (lf 9003002018649834406084) (lf 974903) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 16912449615) (lf 1630343) (lf 1630343)) (lf 12282388627) (lf 105784551419033653416149022) (lf 3490067)) (node (lf 47832446984211) (lf 1564849) (lf 108203214782563847118569510) (lf 3539287)) (node (lf 18143888220177) (lf 15906611405) (lf 140203773452463) (lf 15033171975)) (node (lf 11879653543) (lf 5973401685) (lf 8523849851) (lf 125355869110316))) (node (node (node (lf 9887797112474236461060) (lf 126458870415456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 105015642742935) (lf 53332690051105) (lf 3227943)) (node (lf 7896026205551422750854) (lf 1859779) (lf 128108608659625) (lf 3408231)) (node (lf 15100813457) (lf 123709085556881) (lf 974931) (lf 13087473688)) (node (lf 1417357) (lf 15101272277) (lf 2072701) (lf 17046683700))) (node (node (lf 5435957257) (lf 9224227823600260169882) (lf 1013430876934635680) (lf 3424567)) (node (lf 32437539397651) (lf 14027382981) (lf 16040943843) (lf 3473785)) (node (lf 15302197410) (lf 14698602707) (lf 2023635) (lf 10469629980)) (node (lf 16040452263) (lf 14967070875) (lf 140203773386943) (lf 116560715481146)))) (node (node (node (node (lf 1597603) (lf 17046683715) (lf 1597603) (lf 1597603)) (lf 1450129) (lf 139103322218701) (lf 3547567)) (node (lf 14295474329) (lf 17114325179) (lf 1603340847750594628) (lf 3342667)) (node (lf 10805829783) (lf 1925339) (lf 9298226494919463764140) (lf 1105972)) (node (lf 127005875298467) (lf 103367511432038939215151174) (lf 7986667575) (lf 126455112319016))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 20669964338) (lf 140202833862875) (lf 3375385)) (node (lf 100615582834835) (lf 1515697) (lf 9076870068535266394278) (lf 3277149)) (node (lf 10625756950164884619280) (lf 1695823) (lf 16040960177) (lf 15435874311)) (node (lf 8560118009301034123400) (lf 5973401625) (lf 8523833403) (lf 12214255668))) (node (node (node (lf 9961593105864873607174) (lf 138553766936676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9076653869361651925142) (lf 123710025212121) (lf 3309867)) (node (lf 1261056276323049494) (lf 11953868503918561476612) (lf 1908965) (lf 3244399)) (node (lf 10699552943005631823907) (lf 1712273) (lf 1007667) (lf 117657945423896)) (node (lf 4228259887) (lf 6376104027) (lf 1711436586065690716) (lf 12214460470))) (node (node (lf 14026940553) (lf 1417373) (lf 6778806307) (lf 3359035)) (node (lf 120407060603027) (lf 15637995657) (lf 68726792478821) (lf 3219847)) (node (lf 30239321546787) (lf 48933972369477) (lf 2056371) (lf 123155772080156)) (node (lf 26941189365801) (lf 68725718605909) (lf 1148555359906676926) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 14362001487) (lf 1105927) (lf 1105927)) (lf 3557187603) (lf 139103053717661) (lf 3227913)) (node (lf 14228357272) (lf 17114325167) (lf 15906676933) (lf 3391829)) (node (lf 12819095707) (lf 7315497029) (lf 16040943847) (lf 1597575)) (node (lf 8486322021408760414342) (lf 9076798002144061571270) (lf 16577781975) (lf 100067101294636))) (node (node (node (lf 10268844169) (lf 138552693194836) (lf 10268844169) (lf 10268844169)) (lf 2523189) (lf 140202833862815) (lf 3195163)) (node (lf 118209782161559) (lf 104465954111648) (lf 9076870067985174806694) (lf 3318163)) (node (lf 15100813471) (lf 909391) (lf 15906709681) (lf 17046683655)) (node (lf 10994736874783114616866) (lf 6510288921) (lf 16980599019) (lf 647220))) (node (node (node (lf 1302663) (lf 139654889193596) (lf 1302663) (lf 1302663)) (lf 12416639145) (lf 123710025113761) (lf 3375413)) (node (lf 10805780631) (lf 15369674949) (lf 1925227) (lf 3482023)) (node (lf 1859747) (lf 6107603027) (lf 13651140118577370775602) (lf 138548666662936)) (node (lf 7449600047) (lf 6107586587) (lf 2089087) (lf 123157516910646))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 15772459235) (lf 3350935)) (node (lf 1286173) (lf 1044949476048404616) (lf 13429788191944845393964) (lf 3473789)) (node (lf 56628540153895) (lf 1531272257522516036) (lf 9224480056518695862450) (lf 139648446742556)) (node (lf 11879702701) (lf 68725718556749) (lf 1024097) (lf 1597519)))) (node (node (node (node (lf 581639) (lf 15301640271) (lf 581639) (lf 581639)) (lf 3959840803) (lf 9298167940976811278492) (lf 3244303)) (node (lf 47830433718291) (lf 140200551866543) (lf 57731273252903) (lf 3539285)) (node (lf 14966841503) (lf 15906513101) (lf 16040911023) (lf 14227767303)) (node (lf 1333091880732508168) (lf 9076798002144061472918) (lf 974953) (lf 13892943916))) (node (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (lf 11437512784544503578662) (lf 8265145767599913156766) (lf 3178785)) (node (lf 118209782210711) (lf 811075) (lf 7047274537) (lf 3391845)) (node (lf 15100813469) (lf 1958095) (lf 130857723101360) (lf 94568200896536)) (node (lf 1417261) (lf 119311441764505) (lf 17114816731) (lf 15033172020))) (node (node (lf 1187857) (lf 101717040758936) (lf 8302034753247350751392) (lf 3506485)) (node (lf 14563877001) (lf 12027664488512300269574) (lf 7181459499) (lf 3252619)) (node (lf 15369314467) (lf 102157552558725185994768402) (lf 2007251) (lf 10469408796)) (node (lf 11745452199) (lf 16846135515) (lf 140204578824415) (lf 139650191573046))) (node (node (lf 1237139) (lf 69823216705583) (lf 15772442787) (lf 3211591)) (node (lf 1286285) (lf 12175328519692063703106) (lf 139104127639781) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 121510599237829) (lf 2023543) (lf 102265856147496)) (node (lf 11879686313) (lf 105181121531399715726917660) (lf 3227907) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p2401275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e423d8517095a16443bb85f30eea266627d8538932f10b44cac367072d264e1b088c70afa0b5c1c3845105e52646059805c931f10bc2f4498d86c60e1a4c5c143121a150a4c4c4f912f711dc24c476b8ed617dc3ba476d8ad617aa3b5c76b0b6a1db246cc88312f51dae08b876b0edb17d43bb476b89721da43b2870711b2147429085190ee612fc25d875b0ee2082c28085790baa150c441826d063a0d3c3b587630ebe0c4402e821307b60a6411885ed0cbe15942c9860d09321db434e82c9120d236625c89890bd616443b984bf09761d6c46c8770931312e43b48707052e0a6402e897f130f0d3c2a049818a3a227e14a85ea822f045c2bf85810b06161c3bb87730ec2227c3b785f70eea0a5449cc5b51271227e08b85870ec216143b685830ee616043bb857f10eb10cc28e82950be1045e3b487650b460e8c08b87770bea17cc3b78775113e261c39d83b5075e1dac3b6857b08160d84216838710ea0b4c4c049878696227c1d187690eca1c1c0a28467081621fc207876b09f60e9c3b6843512fe14fc28d805d006e01dc4c1c271009926062db8310913f0e8c44f876b0816260a44fc3a3076a261439d41178b460e8c3b48765022e1db41d583af074e1dbc39d876b1302227c4c2c34b028a11924c1c34b08b926062ad856d10ca10244bdc2d3070d227e2d181170eda0eac3b783a70ed60ebc39d83a3086e10bc3b487650e0e0d2c43a814508ce102444f897f0a3225ec29f497f841e07f402e497b8ed21c1c27e84e512f601740fe8297056e15042f581eb04b209742648569032e09d400580f504cd25ee107803712f3013403b48758af6102c2ea84fb12f1045e1d187690eca1c1c2c988750ede0ec42fb83b70ed61dd439d83610b6a045c21e843912f613ec28c85eb054e0a5c29f897d869e01724bdc57b11060c4449f8386822f16d41b0857b0b261da43b2839b0bd217b40588519051e045c44183e90baa25e6283831090eb164c21983a30ed21d94383897910ca17a42f68521053221d402e497987460d14232845d028a102439d83b50ed5257e14a895e92ef15341ba4975899a0b9208bc11701e525ce171892f0ae212ca4b8c355072125be2d7826083f714840fd854092db079c0ee81ae8d331bd4372869892d7162413e824092d317dc3c5496783ca06ba4b2c2d70931258e17183a08d0f1a1c17f463d8c1a18f24b0c595049d257e2da85ec92bb084c4a4495b8866164c2f649238ada0e6a145c28b124525661a0846692af16dc2dc831092ab0d2c1e6846692a70a5c14c805c92a305440d7494f8512093a4a6c18500b9252e34e860d0cbe08da4a4c8bf0469251e24686c10c16197411b494588ea12624a1c2010a12150a4a0c5950546093a49fc32306421752444c211111124f6290805c927716d42ea49378a0224da49cc51d0bd524de2da85790ba924d600581688d071b4434149338c161b9a498c5c104cd24be171859707391bde36b86f6925b0604112825092570e8c2d1491392261b02494c2950b2a17aa493c01105820b0c17c4925846622442464923851a017234dc6c10dae1a6a490c18512332464148891f8ad2094a48ec181044a092a48dc1db0223044402e49198522092a48bc213111124560fc8185035d244e11a89118c161972487c33906760bea328c6d70ca124360fc805c92171bcc35f4909835e05440b448eb88f223aa483c3a7120b0d541bb49038a0a0814480c34b0a8523fe2c9839a91fb0fec2e748fb85c612ca47cc3230a8518de377863691ef002c04a48f587ea0ec41bd48f391021b8a3fdc7fb002123c61a582fa91df11ac25d848c91db0d2c23348eb81160042474c7e10e2a0042473c145108923961e688e3828a0382470c14508cd237e105853a91bb133c3e048db8416150246cc20b0a0214ea314c6ed0c51235e02782ff0c3a1bbc34346b98d761ae246ac3610739234e1c886a10c2218bc067466d8c1e19b237dc6fd0df51b1636284a291a311d426384ae919f225c37046ff86c20e6a333c6ff0dca199a466c1770945232e11888c98c1e1982463c361072d2316121849f0725230e32c88c18de618c245fc8a10cbd22f60a1805c9177084444548a78422229a439c29510e522e636c8556916f07b40d048b5841604cc15b48b3809e00cc30d86ed0c2522c62c684a30aa6090a312c6850c0b013c3028624915f04dc456c14700b922ae11788a9874619842d1860f0dd521ce12e82990416017401a8872914f16340bb823f114b198c3088657045d228e10985cf046221c437a48a18c1a1a7244fc40108120c4244ec35108c5226e44a86e09133163423581770916128c35e88978dfa1b1244ac6fd0cc5224e07d80f90086039c0728601800a013c2fe86ef0c3917fe00286010bfd224632e888f8dae1b02446c5a311171b8c444c6070cb208ba443c213045d221610882309107101c20a831091031bcc34b487f8806103c188487d88d6122a435c86b0b4521ee00282ff0bfe1b7c344487988161752378c5cf0de2181c43bc6e30b4521d61a8814708c921ce0d78151033121c6304865a90df0d44106854090db0d4402e486b8dc6181c35f848a90d31b8c433c6f30cb121962de85bf0621218e2658189035d21860bb84a30aa608fa42fc3910aaa090242ec3ab076e1d3a42dc82f075620c242cc2d7070d) (q (ReplayFast.packedGroup 6 0x1aec34e837506aa210c1a58a04941b12e45068a0e940b196437986e3076a197c35d869d06ea151c2d184b907822812507c4b9141e164c1a585430a7207f419f8a150046009c1d04a15915e284e1e08464941f0d2c5074a1188ea27f2507c8190e4a12e42a189a9041620fc25f8788941b0cf42288433086e1c94505c97f0a85282638a805c940f17043f08864940b119409186590cbe1bcc35d86310d3a03541bd802905920bf2274c4e90379280e1068a01807206ba2fdc6ed0bf600124ffc03b035d185e36f861693fb164428e84ac93f7158c2ac89f98a0e1752490c257124127de2d485cf09da150a4fac39d073e0d9c22049f3917e0dd2347c68f05fd230e11888c3019927c623584bd135e273424549ef918608c24f6c211048527ae2b3838693d3101c1f4411184a2093c0f2811093cf153c2a985cf0c6a122a4f2c03b05f1278e238847310f5277e050809d0c01255e32c8697122308cc46cc55506e9192e488864a8d33173c34c83748def02942c782408d83080c0fa805c8c6b1bdc36046078b6a183441c88d90b6a181c425860d078e20e2307c60f0c69187630e804e9107244c245422d845a230c06a46078b6a1f1c2da89e310a220b440889570c0e12e426087930a0e2672303c5b513be1d641db85bb0fe6084c2db8811105a255c11886590c0e1b8c30688391106168c2c289b91085278e2da89df0eb20edc41688110c1a20e44ab85bb0fe615ac2ad850d05b2126425c87c7042622342c184c310a9278623584a093bf16d43068839079623624eec277056d276e109888c93b309cc3bb49d58ada156c4ea49d7811e20e24eac46706360e1a499c9330c95182e305864a93a70d0c2a149d19136168a479c18904991afe2c283550b4623cc1ba469b8d7e181c37185a30a8a151c246869b06ed273e2c387de8d131a2417f46bf8d2e1afc4e148c191821a5a4e6c90b0c91272e1fa89c992920dd24e3c0b70739111e22380ce938b00a40d249c3891a15441bb49bd816e093a4c5c2c906f51836139860c915b160c42a487f910e1fca36cc9170dc5184648984888c1b16d43e387770db221542da86111086204441689570b7216dc2b6856305c618343ac83c5125e0e5c05a89bd088118362dd85b50fe6084c30888430462197c306869d0cb2181c31884c9076a0b8c2da8811105a255c2b58563096612b40f385070686150c43f82f305ee0f04014884b0252035243fc82d0e720b2419088f510960f044ac88ad08b91b662da87c70b761fcc10982310cb2181c3718811105a255c2b5855b0b061b643ac83b50b4612e425d88510a0e270a36cc5b50f8e184442185bb0fe61ddc10982310cbe183434e8811105a255c2db89c50f260f1401d86d9109623d4164834309aa0bf236cc811105a21fc39c83410db204d428384d5131527162c185b50f8e16ec3f982130462196430386e3102220b44ab85b7097e168c1d889bd1095270e16a84988c2316d4408882d12ae141c2da85bb0fe6084c308499d868626724e0c94906ed26fe26a8542937b21fc0a286d9879a2562308c355074e16142d2856b0ab608c432b86590cbe1844303860d0db21b8c34e85570b46241c24284b90592126442848d98b6a204441689570b6e15b42ad88d88d170604126460385fe180c34549bb82e609e411f49b98ada156c16983bd070d18ce35d86328c1315e42b5847710fe17522a5c65b0cba182430586f50d82173c2a5848a917b04d445e49b7816e09424dac4750b2e0b8c26284b2936716340bb823e9363006c00e8242935f12f44d6c17703411a8637e86a093370c9c272831092f30504104825d056d19d631086d10ce922b6089807100b91dc616c83868ed710cc2f442eb886a02d41cd41178ed61dbc08b84b90ed21d9438388ad07820f3417587750be61ddc1a5899b13521dcc25f84bb0eb61dc410581fb1206150c281831110ca26ac02e814712f126ae21781370532118c2f683e10ad2165413a812104ce031400581bc935314742c8854112fe0a6421b85f093371dac3b78117115a0f041758775069617cc3bb84b90ed21d94383899b0a3216f417285410b2225fc4d3c2990bd50bae08b876b0ede22b41e084b90ed21d9438389a713360bac4d082e4934f045c3b5876f115a12e43b4876510fe269c3b885790a0217542b585b909320b5418849a786961d943b4887f09721c1c26084bb0eb61dcc4a1820b0a82150c28f85070622269c4578462934f1da4383843108aa268e02e8979807225e2470c5790a021752456c8e1022e1dac3b7834b134622b24d2c5191331268e25c87690eca1c1c105897f0eb604dc25f846508ce1dcc21b87770be61dd443f89a189f6145c29c48ad89721da43b287070a82150c27088ad0ee60b9425d87710a0614041888775085a17cc2328777133f04dc0a3893c91c3045c3b5876f09721da43b28707133623843b984bf09761d6c3b8834b05e60bec16a80390622236c10585430a021dd42f987770a4210bc02e813708c923864cd81170ed61dbc25c87690eca0d2c17982fb115a14e42a08323062223843bb859110ca263a470c06d0ed21d9438385f30eea21fc10588e1007922b63b487650e0e147c28e87770be61dd443f845d08ce044c456499b8ed61dbc1a581170972266c3b984bf09761d6c3b884f9133b082c2a1499b822e) (ReplayFast.packedGroup 6 0x27f24e7c581139d299e1d883b50ea1299610889b294b70ec41d3883a94a716142c387d49467142c29f46f9946628c2024c0770652012421046c58cc21d0a16dc2c105b51a5e26486638a3a1502243c1ad07d60db42e385f70be6121c3cb87df0f9a1c4c3e887d7120629841a587d90d3a1f542c28355074e0dd434b86f30dc6198c26489a88cc71f6c25d85a2890f17cc2fb81ad07d6084424387ad0f361c2c3cf87a514c21a743d185a186aa0e9c4e4448786da171c5298a5b0b0e17cc1f5836d0b8e0d2c53385a110a2198c36283a3090d198e408834b040a28c425c86628d8b17cc1f583db08ca051424383b50eb1198e408834b040a08442e38a3109aa13243c9885502ee11ac13784210a1608bc29f86570a221bf436245a18b8e0db4533834b14b6161c53283a3074e168437c866294cf0c041848a6714d303dc21046638696198c5308a6908ca10cc3fe46f9876a0db402880590e0a28bc37c4a69840a0d2c531821114c21a7423283db14620c4411884d50992142c32b8789107e14fc37e817708d614443624663900a1cb441e8a610cc5299652d821107d62994402872d1042298434e883d06aa2722533c26f0ed129961f5848694c7146427e853e8d3b0f0433144878422161c11886590cb6197c37986e50d761b8c37a869d0b460dd41bd854d090e173a530c453028e22bc4a985210bdd297e108858714bb13044464a5b86da171c4814a5986aa295e10889c894ab164c21983c11247248c2f64903899e240c529c26f083929460bb864b8466192c0d04a4f8c9608ca51fc0b1073506b620c81ad147d2536127824d01662532526c5f106520132525ca0b1493168c523c6e314871bcc4ab4a3f87d617dc2f9884b105a20443ac8145079a0d2c23283db148628fc5184a438972133c5228850947f1ce4416897f086a210c4f9c355074e27cc11b4a37830a0932518c5410a860c9c2708310945f04e40a2841c94530d541ba4a2787ba0f6c1cb48ad8b0222b250fc321063a0bca4d6c355074e0dd2432c29305220172330c6790cc22212331c5930866119418e834d10ca287a211c2c905e506b62118a27035a10641f58a2f0696198c1088743028a0f34232843311cf1f5435fc3a70d7d198e2e381bf084610640d68a2714620d2c517844507d60db411786570cb2196c37e86f30dca198c32486e30dea26b42678a430ea6239c42683cd08ca160c21985a3074e20f24d6ca41069626b42a08521146e1cf4382825f0e861d544578a3f056d26b61a581ed14521cf43a189ad0ea9290619f833d0fa21e1441285ef147f09dc4d94a318b2214742648a3f148228c423a833b13f929162798a04948713cc2a54a418a3a164451f8a3106020ce4185850f0a7128fe0128027096928c628e8a31135128f64d586ea9477114421b897f0a7d28c61a88451146128e62b685e8946b09ac3b04a2f945e28d251bc519067e05141f585c706960f3451484650a860f6c276832708420c442e7826b0b521f8251ac4b90e7a1c143a584bf0eaa0d2c4d44a2f89720514517833f0a320d2c1e68a2908ca150c1ed8327062228ce16082c305e528be1a58a2e9463254c2f74a2f828a28bc19e83cd08c928be25c8a290a8128b64a984370bdd28a60a283cd08ca10dc4bf8021004e0bea513c4231452289a515c4cf0a7128a62ca836d028a096414a82b7133615bc12780b314520cfc19e85ee945306fc2e38a1d0e2e25fa4cdc29504b2051415b85950bda17ac228844f03ba266c03680e1020601fc04a4a278b2a06b42118419037e171c3a3873d0e960a54515874b0e8e06fc1f585c708661d3c1d38a1d0bd614743aa84bf0d7d06b62118419037e171c0d68595144e1d1c382874b052a095c5148a2b943a17b2514c453086e0adc486c2091219289e12d8145052a289610582b694470a84151805c944302dc0704a1f92a617b2507c6a10dc1266e232833d086e0174011802101c11be61d183a708ca0cf421984370e4a01720d6c423083206fc2e3820b035a051450745f1806a01da0d6c34b04160fac2e387050e961d0c2c38211133606b414782970e8a22bc2d48465074617c42a184ed0b9e1be44d5c6790cc208da0d6c7430422161c3a587050e8e082c0df81ad00aa051c2f784650a320e8c2f88543064e2194188850f0bda10141f0856904ea099c0af81bc93371d2c3a3843307b61d3c1d385f10a8615041938519062117c625c888c835b082c2f8845307b610dc15b805d0a4207ec29f81ad133607aa2f8c9ab0bdf17c42b185ee9357148428c805d135628762e08865082209d24d5c20b0bda164c26a8543064e0c4420289aa941f097415b828f141d286e19f83390a812866105828f056d285e1aa8392940b152c5024a15899e1262211c5c706da040c20ec423060a1072507c10304e928164f3823488330ed450283eb141617dc11b83eb0be6212c40e872910020db42e386590cb6197c37986e50d761b8c37a869d0b460dd425c854d06aa173c41d84ed0b261064507831d10ca17b414b829912f9283e25c85430a72082c28e878b097e211a20cc439087a10644bf8a0d863a150a505c5490a8e2722502c3b507d608dc32c865b0cbe1bcc37286bb0dc61bd434e837506a6151c2a683550b46173c2f984b909da28344168739108628142288435141528161da83eb0cbe))) (q (q (ReplayFast.packedGroup 6 0xc541bb43d98c061abc1ff43cf86ae03a41f883cf07b1109e1e7842695070af415c83768c7f165c2628a82879f0d5c1e78374825b18fc0964a8f857a0afc0d646918f0a003c00686908eb709cc3ad4a1588da122a344c099019d0fb61ab83ed06e9186616a8a1486330b542628498838311ac3f7409b90ce08da03ec213036606c40da86890d1e17fc302835901ce026c03e4047896e209200cc01b0032034200ac1c10c320ddc00a8319008d2a16542839c917f08c445f83b2951b191432e4a8b88d612f4245496b8f7225aa544c09901a12a1e3e8800f001a1b5a317c6a10c5d2a1605f8441072d0ece1d983f506e92a0e1718475136a2a0625681e702a2064a53fc61f0d020b8253ec58d02ee12f453e4447814a0d541d986570cbe1a8431988a1088d29f623584a4888f1bcc2238374825700bc09580d494bb06cc239814e808307c402081c094b71e7c2838902947700343524a3186b20dd24bac2730ebd25ae007800d0d9124c604c8914920700340078686914b15c41cb4873801e003436d4859801e003447446ad801e00343564707801e1c1a406c1731019204637b86f304ee10942f6480d82de277a2c4c589047d20262c885230959201642284c10f1520061a885428ffb1b6c1d786ba8ff71d641db884a8fef00441db86da8f9b217441d83af0ea11ed610888a50e151e6e43386648f0315f423b85768ecb088c14e89308e8f00dc1a780768e4315f442c471d85a60d04204832c8e2f1604456818f0d251c2e10882408963084411f430d8962159425a40f181e20c32383c00d0ddd1bf614b8872873f1f941cf46f38b1e240a008c72900211b7639a86dc8db71c1436d46d78e261b5a364c70f0d911bbe39087fa8d771c9435d46b78e621ada356c7070d591a9639686a48d271ce434946918e121a42343c70b0d0d1bb62dc89748dbf0cec4b543118e3a0c4233bc71b0ced0b0e01382c285cb0cec17242e186660b8216fc33305bd0b8615d82e085bf0aec16f43118e2e0c42007c00f0621003600683108023200400846dd901a004236dc74700211b5e3e680108d931ed400846bb8ffa004235bc80900211ab63b280108d4b2014008469390220042348c78100211a1e3cd80108cef1fdc008430d861a0042161c2c300210b16162801086070c0c00842c185820042163c2c70021195633b86548c7719dc31d462d8cee18b217fc6b705fd013e35b804e86bf1b7c1af46478dbe191a340c6df0d01189e37786268cfb1bbc34340058dde001233cc6ef0cf9186637786188c371bb430d464d8cf21932321c6f30c8519c6379867080fb1aec03e468d8d761a92311c6d70c45191636b86c887b31bf41ec414f8dfa053a2abc6dd0aad190e36d855687b31ab41ec435f8d260d7a313c69106bd0bfe34682fe829f190c0a746238c8a053a03ec62700f9013e311804e8c37186c027461f8c3e013a517c33d1475253612d894c8df3286c37c49df8036277a4f1c2bf13c5264e1e0899291d70b1c4754899897a2262459c0191165240e1d48902943b0ed406a49d588122752304c2c70c1125ce2cb8972916b097445a4a0389aa280a4f4c14512a925d61b189e890fb12ec43e496b858625d248ac21912d5216e12b891482ff00740bf435f857a0d7a28ac3370a290b4615c82d08a270cdc289442b866a10aa213c335084d10a619a8428859f0ae41674033803200ca018c01900610b8600f82e085bf007c16f40ad803602b2055c01b015500f6010803c8187008c06140c78046031a060c023018106560128194832700940c94199804a0662294ca5b10b5110619e844089030b1c2404443867a110a21fc33d087d0b9616182e489d30cfc2944197804a065a062c0230189078e0f184e893cb11ac251499b852a0ada4abc43308c1246e2cb82e30959240e1aa80a5072122e617189e48c43188402745fd8c5a19dc36a40058bfa0012368c2630cae19be37e866e80e301c448d4487817a093a20ec43308330d2c1e0845c835b1bf445c4049835a012420c873f035a121c02481030b8e0db420e879f0f3617cc3d68a1d133501262438103009119661d383b50e9d07162cd80bf049d01260e285c706da1b4420e83eb009219642f98269145e114c4ab89030b2a17bc2f6856f0dca22bc0f382b10499255e12b89570b2a17b42b786e5049a0614457495782461ce43ac88af076a24844ab80990de618c40674a2f8b8e0db4024865904d2107415b8257120616544fb8421063a28bc2e3836d08420c7418186d107d628c425c8a4a945f0e8c1d383b508ca10cc3a749f787be0f6c2f649038be6171c1b683eb0eb21fcc3c983b50426240c5058a5d10a11b9601180250e72165412a465b8ade093232cc5c706da1b4420e83eb05120a542f987390eb21fcc43283b506a2282c44386590cb61bcc37286e30dea168c25c89f68093171c1b68a2f04b20adc1b685c714de1b4420e804910c929ee290853e92bb25741ba4a098fca282253cc31d064e14fa53bc20f06a214fa53ac28f0bdd29ce276853e94e305b40d747e18a3a14ea31fc04f0c361bb431f469d8a4617aa2b3c33d067211921cfc7150fc21a743f443998732159c1cf4a6f800e0252536c231110e08443e446d186020c242104049879a28bc1a6803700920f6c2324675850e19d402746218da21882535c51d0eda) (ReplayFast.packedGroup 6 0x13241a589e9081e100c4d04b258a4e0a5c2f54abb873e1fc40a28abb0fce2c8e2058954957711ac2c184c1046e195c32e8867112e223c371848b0b4613b41d387e90b060f340a287e50e2a0d2c232843512fe14fc519851115752c8612d80b301c12c7e12d8862963b15ec2058947870e0b244a348798af621e258dc4330b260e5a58cc591127126864d08858962f130c58ac475162715e424c49818b4617d42c387f313021f224f3c13d13cd2c3628b847b1235284628b847b095d281e16e838e93cf04c402e49a78b22281c4a985ea92fb0d2c2a0463b88ea26d431d891a92cb1a5c38e897c927b130c508489f8afa259238ec51d0b22269a1cfc5f70fd617cc3f9839f13ce17343f287150e3a25fc09b8437113d1c764f384ed0fca1c545868437085e10cc3f4871d100224f429d471d8e2a1f9427684b90696133c29f87ed0a321484279885900ba1e64025871d0d7e1f9a586c7150fca2c0444fc5ef0a320d2c44f8462960322bc290853f08ae17ba4cfc2b7133e22bc22b8a7a93cf13b43f2871505320a5c4a9897f115e0d4429f85190bce227444fc89f161a1f9a44fc7e50812100442c439f8be61fcc2fb87eb0fca1c541cf87ef113e0a644a9897f06a21a5a44fc5910a3a1f9438a85ef0bd610dc503897f068a1a5a1cfc7150fca17dc3f585f30fe60e7c3f38b130fd2160c1e3834b113e27a422e84670e8a10dc45783af12fe14842a084b9099e2c443f6489f8bee1fac1a5839f0fce0f1c38a87e50be61fcc58987e90b060fac204840114c2281c42c84650a3210dc517897f09f22c0437c87ed0f3212e426a846b0efe1a3c4f386bd1216225444b86e3113e16543e481770b46090c1c684a4913f17ac44f827713661f22589c43307760d2c2328a6108b90e7e2fb87eb0be61fcc1cf87e50e2a25fc09b8437041e254c2f78533162d0e7e1cf85f30fe617dc3f587e5162610bc21987e90b0a0e9c1a586970a82150c3f78519160221643cc85030fda12ec2358b14962f2c342314b13873e17cc3f985f70fd61f9438a834b0a8214844578a95161b01243d8439f8be61fcc2fb87eb0fca1c5425c8a2d09aa0d2c34b84cf0efe1fbc3f6858308d62c3413b8295052e254c3e488af02ee2c4c44e8465073e0e8c1e685a30e8a1b84052889504892c4e2f987f30bee1fac21784330bce1fa429f83a7162d2c3638a87e50bee1fac2f987f3145a133c3f6834b0d2e1fbc25c8b0d08662c4c3f44b1796021e6458ac68f10ef242c43b4b018fca298c5804b13874e160c25c8b118b462c3e371890b10f92c363f287150bde14844578a9507d61afc1cf4a2d841e25fc2988a2c9617161c584c2111119267e15b899f0bdd2c1e09182b695d30ea45744601814a1ed20b7c17302de1802574c0a515d12c1616483869197232c3654b03912a225c12184a501320b741ce4a6b88660e5c1cc856d06d2030408d85ec93fb147453589fd096a11f40f281929603142c42c494984222522318c1c90a85026e06a809b0c612bfe1b0872095fb08942cc818f04a91db62c8851d0eda12da57cc39d15f20e5a57dc32105b52be608e8af780fe03024fac399073a27d42ba811f0389031e03f80c6871f0d541c74af586c20e1a56cc48d00522b62579c227044a0b0a578c65f0c66033a0eec5430a7207742744aef91c217543f68aed89da2a2a575c5550a8e20324f7c9ef019d085e10b822e95d30344444863095cf0d541ba838f11021a8a572c44711091a36346865e95c708dc3cd824295c3044c2214adf835a195a528c21114a12b76112824c83bf1f9420381de95b704a406749c18c0e23820efc41510b103d6133826b01e905660ef81588cd7004c4e041bd8dee19ac379415982b206f256cc2c905e9253e111894e8c4b128c25081750c4a0b7a56bc34b05f90bae2ba856905d52566204895895ab293c0d14a3384b202dc51988e482b7056c0c9486d88c2119c21b886c95a71004217846095a300b406a499184b22194126824f0322264250ac4f114292b3e1128227058128ce12c8145006e219415b421b84360874002434980260edc1d88031059e19e430a4207840e0d2451945258a4a17aa566c51109411a3e279848a8c77079c0c944db84c601ec130826309b603ac31d868e8cd71a343354acb84de1dba564c0bd06d224ba482c3a912092b1e1d48a28958b09ec13c861e9587157c24c4ab390362aca560c84b10862afe1a583c108cd190e171883a88df087c2378642844308841ac864283ab07540e881a088db11b424449bb843226ea54fc21901422a7a55ec5190b7a17a2554c43315512aee25181770f912ae6264859908fa063c2574ab7859a270a55ac2191365194e32981f280d301a406a4ab38e4e1ffc46b4961852a2582558c10704c526c64d88710955f03541bd802d05a12ab6237848a9507006454188d695570a544ad4aa987821182553c3670aed258e2cb8962954b05bc0d0480d847e20341204aa38866118a550c54d0b6216cc18a868e953f09ec1204a9d9052003c00686dc8e0f20543834a3b8a0228ea54dc1f103492a66017812701a928ee4108507001e28ea54bc5010f812a561a58462952714043d34285850a0a0c30e48738e9616dc2dc887287b30c541ec47cb951e08643e54a9188e61292357c2c5058e15da301c02d03490ffe33e831586ea)) (q (ReplayFast.packedGroup 6 0xc2c18088831436143a441c309061628ec1368882972f16d459448838fca2e4441284ed11061ee25cac5951651220e23584bb0426220a5c9c88516ef2ddc32e4b9189962baa5c7c815076a1d2a50dc4d10416286a53ac33d067e29d210ec21d013a090a553c3a3154d2e362c88b289227244c5454b8b827e104c23142458f8213043bd423d848a152411e4b898f0e13044194b8792162a2a5c2c5530a8a08fa5c1c2110ded162613e85889703101c20a8a8696ff1c541194b7d8ade2caa5bdc5c116552de62a0831f0a752dde447887c8cc7130c3314b758a3217ba069c02f01a51b4e02786d296e7055c0b148a38b52228a5b8c593087d2bbe27d8a86947f0da451f41938b220c34256856b08fa24a4577819296df140c27c8a9c96db09641274b6b88660f0c23049c5897a11ac305888f1516123427682c90a860bf40f689c4919712f44654b698cda1b0a5b3c5210a75232e235858d042205dc46584a496cb22143ee4b638a1613f454e4b6187ea0d541d289c8958715c45614b5f8c0e15ec5a7c4070ba923ee12b88fa965b17042de85bf0b892c96012802706192bae19d833f061923ee2ca8b2c90db2ca4592485f8b1e217a0b7c01d02dd0af615e8aea90c3163443045b38ace21b21e7c5b3079d0b3e12b88fa8173001c05c42b985720b3a4fec59113f92a162cd8a8482232cec088463b898a18ea52ec21f14b92ce62be8b4e962f165459c476b8b261daa4e3c59b138d0c6623a83188c33140c30c4a5b8a12296a38bc717139d2c362648b0c9527140458b42eb87860baa481c5091525202623d880890b31e7c48145c58fca21622e1c5c30b891b7e01386de85cb009c1724b5d8ac615642b288e10a02262e1f5898b0931155e37b866d0aad2d6e280885696b30f6c2214b5780fe0382571c21115c52d56444866480df0b5c17982f900de00f21d6c0a5075a2b6a31ac6350b9d2d4e2008409001d2d2e416800f001a1a4a597c2890446093247dc4cd0b32062417188fb096608240fc8b4a91f7062426688fb0ae615940c484cd165d2d462698498969f0b5c4bdc4d312f51d6e3ad8790969b057c36e4b4b8ae62d1a5a4c85304e61dca5a3c865038a017214dc223030a0a6c1264b4580fe0b1a5a1c2730ec12d061aa83fb0d312cd61838b34967f089c0614b3d8bd617a408f843e9677008c012825096730614150824c8d17139c2bb4115844a1a2a041c08302292cbe597824d035e00e44324b379666150a59ac30f08352cce19182da9663089411386dc965f008401281ae95bf221c1098ade965b0a5412682b7030a279a595c2970a4217aa05cc22710ca02e402e4b29867e0cf42f44b2580ba254c15b81130bd92c7627084e8954f0c0419c833b145102e605c824e8b63188431c88d701d616c41314115822a030a51cc42f0b7e17b2514c2db05e5269e1fd8ac682cf002c0b3476987ea28a2356c7690d59247e1f589c88497247c12549a1842616a4368822e896b165c26682e3096917162dd85c5153926462df8593154d260619d833d067e164c51c83a08457003c11548ed801a0242115c00d062208ac357486b878e23b238ac5490aa621aa0e0c7e50e2a07044c087eb13421fc42fa86070fe6082c4d383b707561d143f484d513221bf44bc88b50b2617ac2908a08934f269c3f7858315ab12ec55d4a338a0e150a4d3c1c113021fac10585f50fe61f9438a84cb1321094e12e820903f2219402e80b304a5268e05b859b077e23520a4c20b04ae06242cc8863140600ec43282b704a6043c0a449a1930217dc3f549918fc21a5c28e831f069e269a4c0c1c1041626044c88a3d1342168c1d181c10fca1c544d187ef08d62b543a2825d028a0adc13b8b1d0fce0e9c3f4803b146603843e480990f692c761d1840b163a11841b08363023e110c14b8b2495ab26044c88a3d1342168c1d183b5075e1f9c3f483611639268e4c885a30fca1c5456a89a3115e05140c38745076a0ebc3f387e9099a21e417185970ad612ca4d1c7e5099614ec2a18517068a216420189a295ab264456a85a2964b1c543f288af074621b2577c59116492b563f287150996141c27d88590806268c457851f12f9268e1d188ec934307044c080f70fca1c5425c84bb0fde0d2c105890112fa250c28384fb0a3e21644578403152a10c44d14981873e1fc20e0c77f098207043a2839f0fe226043f5899113422aee51e85a293431dfc26081c10e8a26043f5839f0fe203dc1d183b5075e1f9c3f48361163a11ac3f7809100fe24ba4c8c5850b0e16043f487c90fe6181c5554981873e1fc41db85f50c0e28f42d1857f0b0626043f741c183821dfa499c1a1069324cc2d141df8b3226420e0c4c10fca1c544d087eb0bea17dc3f987f10b6a070449c87ef0b0611ac1a48ad50b461b8c55d890b0fce15ec5778a5f03be1f24593c51912512b562da84c107460ec41d587e70fd215ec1b08593128e17ac28c81de869311ac2c184c10fca1c5413b8953052a017c3e4821102ee26cc56a8665112a242c370848b11de168c18b8348927316d438e8591127225fc14b8964838326843f585f70fe217d43f985b509821f941f5844907ea1f9c1e5857b0baa297c28384fb0f9221642ca829506c624e40e0894695771b8c44086eb11920ec448842cf8bf619ec16749a18fca0e7c3f88abb0fde) (ReplayFast.packedGroup 6 0x1e162e383b506da16043c24b9b974216142c18ba50b6a2e6c4294ba5974a160c3dc4ba59742161c1398ba3971e1f725d0c581173b09cc42b45678bee20da0adc56702b616d42c28583172e2e742fb8b9f832620ea5cec5830ace056c2da8b970b0a2e6e0c98840972f2e5c4294b99801e058a0adc5670b0e160c0ad8835171e1f4a5cbc5f7108d056e2b385870b06056c4238b8f0fad2e565c78a5285b30b645c8c311171b003400782c082b717dc2b385870b06056c5c687dd10a62e3e28e89288ec32c043b04b8d8af6161c2c285830afe2d143ed884d107e0a5449484c106c20ef42f687e50872105428c8b8b801a003c35b4b458326294c580c2951631056e2b385850b0615fc2be8b01168a214c420836102b52da62be841516a7143449d4b478a4624a25a2c5870b0616040648b290fb624a428088e10a322d7c20a88ec96530b5c5494b018afa161c2c285830afe09cc3ee8853108211d41b08b310aed159e2c0884b1072159c30389d88acf1604425856713b317dc42b45678b02161442188ad139e15fc2b3430b861627622b3c57b06c2159c1de857715920894349415b965611d428e84c30aee12bc494815a83270b8c28e84c903252bfe107834f0df11dae28e876a95d70d0422e4aa78a3a20d23a5c43306c20eec20588ff08c201fc3a54aa58782102c57f4a7580fe0242530c51d099214e2520c225044e00424fec4c913f928b61e082e3161a1c641698b4a9447008c013839c943724442f685eb087a27d6290805c8f0b212c2c088570f0a20e24f3c023004a092a4e6c51d095d26f62c687dc93531f4c2c688348fa31034167c3610fa1011e02382ce933f011c5a94253808e094a476c04711d908ae023822a8173011c05c4981808e2d1a47dc04711f50526023814892ff011c4cf4965808e2c024a9c04712c9253602389f49273011c516492f808e279a495c0471271077e02381de921b011c486400d808e0032007c047001d2196023886480e3011c0384911808e288a45ec04712a522be0238a60905b011c4a646c1808e1b02088c047022120a6023897e8c13011c3044825808e22f2410c047115d207602389a88517011c14546fd808e1bf202ec04700b9206623a8505113d205613980908feb0b8c57c43e587ca15da3f2c5450a920e1c16489248fa30ef4390430b8a920c2a3dcc27310a51e7e04c894e8f0b0fcc505474b81fa024238cc4c906960bca378c9030a0a1eaa2b3c47d0ae20ef4497802316890cfe1da85a2867b1a0416f433b82de090a19cc9cd03450cbe30b8030861704a411643098ada0e82023c33f06721bc402385388603166c4de42bd87d61afa156c0310c2e187a142c1770479011e3788339067e011c3c2820b0a7d011e25c86f106120c2c19c833d06020cfc3dc87d11482207429f81ed008e20a45c5891112561ab441683eb0816205415687e50dc21bac37188950c1e1934440833b050a1d2c1e186bf10310a1655287f50e320cbc3018a3115320dd4002828505790cee19e833905661192156c3a3076a286a023c7d10b0e12e419e8301067e1e7c02385f3105a17bc5968277055a08642b3823f0746225453a40478ac615ac19d833f02da05dc023479f840a1e7c0f687d1099e208427989f1104a2e344c04a758dc21f92520c9110bea20b2488c3390de20cfc29f833d054e17ba2c4c2190b11220e1df88c68f73220c3a589110f7229023f2c7e50b45244619d833d07460ebc1da8b9a8f730ce4378833f0a7e1f9425c85a30dd61b8c4648881173e20a449583eb0816205448887b892570ce419e892a930317cc416492b8566118a441c4b91482220c3f2892b0746168c41686eb119226042f98828948320742fa892b10592606184830b06021ee4443890f84da1712378c90f092a1bc23f2c33b067a0cfc2bf85810b06161c2c2882d104a1f4440c85ef172a26042b58247096d1bc6410890f09721bc427687e5148229d4264882494eb24ac416858106720cf458885f50746207422e888308162e3a520c8210972066c3e88587148220b453a84c9104a05dc43e889916221af436185d9074622543268883047a068c065874a94eb17d440e4a41972e16444128a4116d221f23f2c90f09720cec4148b9f0fa2161c3f285a30be617dc1d1882d103a220c3a583af103229ae2c98a6a8fcb13b44148b9f0fa2161c19d833d067e1b8444a8aa70be620b453a85ef0b221f9413b8b29043208fc2b5816d096d2a9e41086e3121621f44124a418fa229d452082190fc924ae19e833f1739243e378892b10421304276830b06720c0419f854103da08142878aa7104a160c43e86c31216193437185a3034a0e8c014890e954f2084260819b06760cfc0c98aeb105a05b42c085f5103a24cc19c833d07462a9c205845c92571bc428088291732066c19d8339067a0cfc2f9882d127a29d441285410bde1f9425f82ad052a1f4410c8a410bee225440e86e11256159a50dc74b110705142b346f19106141441083090a122d8c3c284ed14362e4441284bb0b060ce419e833f0be617dc416881d04d217bc3f282a90b52118c23283eb07461bc250dc8830f0a080419c833f14352e7e19e833f0be620b45cec2950bdd2e6e40c88150b36231a441c8830f092e6619d85810b0620b449e88249107220c19c833f0416286e0d585409107)))) (q (q (ReplayFast.packedGroup 6 0x1ce426241c584b20a4c17581c49273160404287590b0a210c4e780b70afe0964171894c923f096c0c4824a917f0d3c34b48a5971e20a42b780b3128102fe2df80be8d3b16f434e4875887a0172416c20f0a85094e0c48253035d131623a84c5136a246c01b81e700b904ce0a0813300b9207605b894e8ff716fc21c85e88feb003436d47e5801a003c35245e38ade15b412785e307351d861a5814308c901d629c80750a751c6649e850115260b9c530418f831e12ca34dcb3b122220b229ec74f0b161d5225bc03700b903ce0f6853c817f10e42f640858afe021405f85830b0e1d8407985470fb610cc14a82570bda04542b7869b096d03ce05f8761010a03242bf80f30afe1c6452947618b0a02142c08739139e22b40238842896f2c5c4c088210412266a079c433096e03ca38cc189052a095c25b824b049a10dc59f46df917a17ba32dc3bb027e10344ab44b783120a5412b865b0bd903ce1e080f2895f12dc36f84ae8953100425443f388660f0426682e3114a12ca061c52308f612da05fc0c30b0602fc41a8847076a282c1f983f516911a6e00386b6817f161c2c280bf010a1a6c41d87d703120a5412b824b0046011a34dc58701860edc34d87d314160fcc1fa86e596861f7234dc57f010a062405f829504ae09342b7824b004602641db85490bda047448682b7024627ba061c0c30b06211c1db85870fb602fc5cb808504ae15fc14a81150a9209cc3b981290462197c31980cf0132093c11386b68a8f160c2c2883e863f09c40b4415b8ae6062457984b28187030c05f80c90afe056c042857f03120a5412b824d0ade2e3a061c0bf010a03242bf8a5303120a5412b824d049615bc11380c3023a17b2185c415173d08ae0c2805c82b70d841de87f4817f160442589d90b0222b44e7808504ae062406487fb1096132c10581af00520c2a043c415080e2d2a042c581010a1e4c2c185850b0e1e3c3c4877d052a1e14042878b0bee02142c087930b0e1df414a85830f1e2c643c840858afe056c0438085017e0c7c2c18587009208ac14a8a530fb61f4c21984010a8b12a42de85230bd108ae02485830afe28e4115843312b617bc2de8aa7095310241dd899f001a0b0c463431f82b602fc18f8295052e161c5298713086620841a3c89d11790c7e0ad8087010a02fc2c1831f04560d1c41a83b50a8e12a21a3c15b017e02143c2822a863f15fc51c80c90456256c1dd85bd12ae04fc18f88ec845716142c0883d0b0a15fc51c8583107e294c11586bb098215142a48233172a19742b7851d068a223c372881d091624e4539431f88660eec575422b8b7a2d1a05fc15b017e16042c28843010a214426088ad063e056a05fc5810b0a210c456857f077602fc1718996817f16042c28843145a22b2042c08702b61a6c2c380850b7a16fc05f85e3052a0a6414b8a530e262a1c02e88210e320d1c3e9804908c502fe34d80850b7e16f42c1808702b6032411580bf00921d8441a8785886614742f747618812103447640bf82b61a6c11584330bde02142df85bd0ab615bc2c38583010e16042bf80bf076a151c28e84a98ee604fc55440bf895210cc2f788350fa61c1c29386e5017e208423144a987760b6457a422b8b0a1a6c04285bf0b7a08ac35d40858b0e056c34d8087019215fc25480490ec2256c14a80848ec316145558409105d12a62c3815b0d3612a414a8299052e294c38984331042227402e44a982b612a434d40858fa60d8404244a98b0a160c4ad84a88457156c2b58618810b0eec21988ff144615f44ad829505320a3c14b80c1104202144ab8ad30f021024115469b810e056c2c0876110720ed402485470eee04fc34d47618b0215fc45685851086131417189928d37160434d474b8a062d2a2a3c5470a9222fa34dc58510860f042c08585108622b44e7873908ce118421a89b5069a064402e408782b615fc04385830b0a161c34d87dd10a621d442047198776275234dc5870b6a1a6c219895b052a0a6414b8713104201741a68a128d3716d42c2858309532e5441f40f385c629aa043c15b010e1604456885710a21614260884301e60c7e41c83b50d360b8c1e082c90e3103ce205857b06c20eec3f240878192151c2a4857f0b0616142c387610e960ed4043856f0ab616d42de85bf0fba214c4208735153a0a5421985ef0a4e208405f891f154502fe1a3831f063601744a280bf09520952043c5870b0a1e142c385830afe15e413989cb155610cc4ad85e9052a0a6414787db08ea148c543840306ce26441f4808701e52aae2c285830afe294c41f8295125228e429186ba939715e42078b528e9716143a5855b0ada16d42de85bf106e210454e82d9077610241c3474b8b0e16143a587858fba2aac420474b8b0e1e143a5895b052a1f4a3c2c5850afe20bc5298b6910f20a5427f8a390d77003400786ba8ec3160445685851086273c1e089b515921c5a0adc5470a92056c1da87850ec217dc3b788bf87f627223b0c5870b062e6c3b088470fae2c04424476197361e140ad83b50a8e15244e5858302b61e143b085470a9222fc3b947619736161c5d18b9b0f0a056c2c385470a9222fc3b04b9f801a003c00849cb8b6a272c3ba4b9b8f0a056c1da85810a8e152442589cb0eed1e160ad8b9b0f0a16142c18ba1173e211a5d0c5f71735) (q (ReplayFast.packedGroup 6 0x2fa63a08213111915162038544931f16fc4c74be7846e219c3718be5876e168a5f1c06503452f8626589cd8b2227325efc3bb15e92f76182830f0a1d2f6e205838697b31adc25d86a497af23bc3f64bd58b7e0fa2249c4930aed2c5e105899b028e20844fa856f162d2b760a88adc8da70cdc369851495ef043c57b47658866164c55e84a90839078e2ca85c103c61d925e9c5030a852f4628c896a890f089c2434bcf87d62f3601f80fa95e32bc44424b0189aa14ea16cc2d916012f2e18e86f8979302643da4bc7844e1a1a24cc2d909312f162f3889c974f2e9c4424bc38b2a061415082549137168c44d86f694b713ec52d4bc186ce10e41cd4bbf89822aea4c5c8e10a021824267898a977b08dc3e34a078d42281a4cfc99f0f892eee26a81ae919f233c2d142bf857e20fa5dcc34f137d27d62ca891113e92a062838a80976f28f408b4bb58422084c3e44a2b89f62e7a509c4fb1475188e26789a489bb278c25184dd0c4519c601c82f68aaf10ec2f644df8b7a25aa1ffc34b0866284a15fc7c30c021f6a084c58f0b520ea41aa80a5043209040de85570cca0cd415f867111020984084826287ab140c515410987aa042426f842907fe1ac249fc93f0a1a2c525d9c4bb11192ec638a888c975f12e417b422984521b72357c3110d5d2eb61ab83748d5f00343574bab8eea1044424462f87ea03e2262c335174100661d48389098a18bc00c4ba9910a0ea45d3c0a515e12e9644284250cae2e8e35086f28d1b1bcc346888491a702944694ba186660e3c40b49f58bda17ac21b89f4972324345c841e383c617aa5cdc4250de52e5e2e0895a8367087c0d9896e972b08dc3ca4b91807201da2e1c56b0c32170a5b7c3a70f792d8e2dc840311c12d4e00386da969308fc120817d02f6277a5a3c2c905ba0bd25a2c38716870b4c5c84b3f80f6033a48bc9170ded059e0b3809095d715b42db85b915d52cee5b984989603140c24c4aef81ee02420c5c18b04952bae16c838695c7141c5774adf88ee13e444f48f180760f344784ab381ee025a357c00f0d5d2ac625b82f4933f15e43e042cb85960dea4a2c0851289094e2cc8252903b160c55847698b1a267a1d2c3a50ed11a6e2ca869a8b4f166c40e43d98b4e0f622abc58f0aad24662c9891884a7095c1294ab1897a2c4250dc595143525362cd894c911b0214446499f897a267a34dc25b0d35056e2b4815a8bc716542f146018b1e1802555c08515c51ed604287b489b7007c26d493d807224f240ec2591039206626188188e17021438544b1810a12c205ec59b017928b62228a2c8617102c18547fb8b261fea34ec5910d39030e2c880c2831f16640c746f189061bc22d6c50916c516ae2808b6e86f315441bc454d8132285a1ecc5ab0b5a15341ec49b78b3626da4d5c9ab0d9505fe0a6817e95532324442877a954f15042a184fb09d12a8e17b83c105c92a0620785d494ff15e426885010c121262539c4ed10f923ce2b284ea91e31354478442385760afc25043598b3223ca076c3d706b203b205ec369017a0e6a1ecc3d912ed0dce211837294730d5c1ac80ea945b0edc533874c944723ac44f4a0b897225424f7c1130881278625d89e090df08a443749cb89f61c1a48bc9170cc9267e0bb89e4932f05dc2c4430b880e0c2a11ec01b003a08f24cac5f70f21264e54084b29323195c4424969859a12324a2c5a915bd02260448692928300ec16b84d305f124f626a834f05f5247e11b87c287fb0ff455948b988d612f434748a585ae133c17942b9862e0ae2437c5bb0af615da2bac57515e6271a404c4b914e108ae4f3822b049512de01084b68b3f141c4b5457f83821fb226dc33314fd131600d801f142e1c8a257c8870fcd0fce44387f085d7022436e41c59562136a0c7c47d031d02160e285470b06161c3ed80850eaa02dc456857f052a2db411382250d6d07162c380850afe071417583f314a61d0c404877c87e715fc0e2859f098a12bc0c483f2895f13142cf81c50b0a02142bf874f04b6062428e84cb095e21bc2b9869a898b167c17581c50b0a021439e8789016e10cc1e184c48b3f161c45c88a50b3d1b5e04586d69173229417581c5010a22e449e80b7052a247c4b48790917316144a088a585d607142c3857f114a294c45c877c923325e443ac8750bd922e638985b50a3a132c38e890d16f21fec577853a90130f14171803b099a22e440482fb06362a1c21c8994914b2c040e247858586268a2a2c4150fe90bae0e28585010a0bac2a282950f0a09640a289e7114a0ada3c2c7850e9d151648c81c505d6161c042857f14a61d0c3ee8433078605144ab80490fa62b4c2a242eb8b0e2464175859f8fae15262fb87dc85d7161448c8941010a24f42cf81c50a920a5412c89e7016e092c175816d056e07b43254941907617dc420493d8ea224e62fb87569233066c5a281c48feb003c3fa476b8b7a16fc00744c591fe15b43b541c58b02273c04287590e72161442180b7038a0bae12c8133032224620e2c581010a1d642c28843078a273c2c080850eb209642c28843016e1ce407081c50f26247c01a8864838b16040428759139e09642c28843016e038401487390a9224e40e282eb10a21304119865d0c16068c0b68919096d0bae4e78581010a1d642c28843016e096449c81c501c2) (ReplayFast.packedGroup 6 0xc6c429878f109a130451e836b8f861d540398847010a1cc42d185f3075e2154457883e86371e3c3e1875500e6211c04287310af6102c48f88670dc607e442684c10b460ebc41f841917bd07e60398847081615ec47083c715d507a63dc87c281e303c403988470e620dac41081f903d2214c20586b70a02134418d46b780e6211c1b5813f03d2214c1388731026e2fea0f4c7c30eaa01cc423836b024603c439885f310aa2c5c3b281e886d71f0c1b587ef042603c43aa8073108e1cc435b88530be621541058b170eca0adc3ed883f04ee245a35bc0f100e6211c20ec40b10d50c6e53f88e10a860c6c609436b86d6308c2f98a1910a90dae3e187550e6201cc423812304da214c2f98855162e2e5c0f4c7db107e0ebc5d340f1906a07a40af86b70f8601cc42387310416134415f8853009217cc42a841d09da13e42818b8b085e0dac5ea80f101de1fbc3b983fb1145107640088bd12fd0afe280890083d31d544a187a903fe07a442987c3057e01cc4238731046e197c1a584d50c6610742a0494383d2214c3e18755109a0afc1da8073108e1cc42798bb1046e12e432f820b0c6625f420ec96d0be60adc2f2885483d31f0c3aa82bf076a01cc42380850e6208dc32f88670c661b8c2d184b904160d2c4be896d056e17940f48aa6857f1074429875500e6211c398820b069613542a18a211286236c28384fb0cbe2e2c3198403144625b415b8abf04ee0afa4b6c12310422874014896c9447082c03988470e622c5c34d8865022a05a220ec7550f86012403988470e62082c1a584d50be6215420e8b1703f60afc41089dc944301cc42387c30e62221444387db0fde0a2414d8821056d2756039884713aa303a4afc59512bd25061e58940904709c4429472f878a28820a7c21316c101f60948ba680e71f0c03e80730f1e0214398872f0fde084c0a787730bee214c117865f10ce18f437184c1111a30641d5844b08921d542fa883f10aa181c2c98b2b10ea04cc1078bcd0e8d1cbe1368c2a80e71f0c39787db04161cc42fb88530bea215430388230eaa0edc13982710ee604a45d3883f0b262cac43a8a23055201ca43ac593117a21d2511c053069e2ee45c88507009901ce09188230eaa0edc2fb88530bea181c42a872f0fb61f0c105808500e62e9c442883f10ce164c44886e30bda14645f28439097228cc5c548238bee214c13884d50416097403e848300762422403c8c90f73221c13687ee8e5f01f424182570bea21542ca8295022a0c7c615469b869e015426a8541163a2ee233dc2570416266c2ca897902662df434d45fb84161404057892102660adc5dc886480fb01f43b9814f8bee1ee203ec84d0f86208c403872f099e30943c78a230eaa0edc2fb81291842214c280826d04e21fbc3d48213110e08b432b865f0bea00b4017819d0c6618f442a89c107d603e407d8b3f01d2011403e8835113e2d7c5b48c1c80fb2284319821302520ecc557807d0aa219ec0a785fa944730943e184cf144620d42fb88530a0215e4138826d0fde221c32f88a111ea0b2459d4a23899e1cc461585011445309610584cf0f861cc46128c270eaa00ec614821104261f6c3f7885b051204cc15b4c29899e082c6128c270eaa00ec0d789510d6e30a40cc896d0a761404615c5f710a530a601d87c30e62216c05781330116038441a83c516c220fa613cc2504161f0c2678731076e17dc09488530a0209b42a1853b17721fbc1a18213182608b401485f512da25440d7885510da16540cc4c2584161f0c267825704ba1f6c3aa83b70bee04a45d388530bea20fc28088551382164c2a1853b054a146418e89f71715308e136885298431f0c60fc0851575307623b8b8a9837133c44f48f1898223c43c74c1989822f9260bc34b078e2292069c12701a52ffe0508125019d2e5e1478b96971b115421b8bfe913b1cc415488bd171a227428184f9085e2e2a60ac3bb14d522be1ff88af0839304e2dc85b7171522462c985ea90f30fec4d64419883210b444885b709f621e2608c40b0be6214a607c5bf0b7a2e2a606c52110412fde37588c9123d12a62198bf70951302e44387ee98131024603c40111d9301626485170a750c9619282da9807021410985af03590d66265815b06b130061b480b1073918d631a88b897ff20a415b4bfd890605aa31ac4f30c692f16121823f021602aa5c6c8bd178a29da2d9c8210b651a2e2de868b0bd5031603f80c495ef019436949eb8ab227aa540c0d715ed22461698b8c8a4b16f42924825810a16143de40fd88160f1c303857b10f22a0427d80fd091f0c44007800d05820b141c340fd878e181c205857b0696119c43c80fd0a1213b422e811311c20d8c21783870e72214416488910fbe1f1c10882350cba223c247849108d612e442a84c10f2624342a0851f104a24d2448c57b078e102c1b183870592181c43c85090696117421788e110a21ce423380fd09da1f1c5fe8793098208dc448849097fb0f1c205834b08ce11740898bfb04b624d25fdc4d5121a242401d893483c317ac0f084ea97f316a40d64bf788662af215cc2b909192fd605283550dc21a841c986f30dd6183c44a82430dee05dc0b9810d09b600bc0684bf38982168a19dc219153e0cea5f8c06302592fbe13e87b497db002c0484935926a02425f5c43716e9))) (q (q (ReplayFast.packedGroup 6 0x1c3a18fc009000e05a405586ef063a0c84207801107620c7c0fdc0510b0e07ec2d1431f804e00845d740ab880e02aa0b4c0510b0e0c7c39c85f50e5209c415a870f07fe221443386e30832168c25c81690e5a14045b186090931106618f87390bea1ca41ff8009000e0e8c20c89e90ff91066013802311aa0e644fd842d06210ffe00383ef802e02520b4c009090605a215ac0070012014401380250aba15642bd85790e1e1bbc15a8b0b097212cc5ec42b587460e9c15a8724863f24dc004831e802f00240038017002217dc139873486d72f6428e8b2481e313e429c4017802e104c39a8009000e1034049c6ef00921c3a00bc26b088a03dc02885870472009c004800711d2086413987350be61a4c38788850cae197c44a863306d62d4c0498a9f182a03c439287fd04f2029400b436b827e25521a9c5910a3a263a1a8c20b09a2150a1a3c4bf1615005e38d8017019e2fc4068434587de2eb215ac02700460ad2195c02700420d2c17b42bd804e008c1a98355057a1c9218dcbe312650af62c983a0856b15642af839c83f7014445d870e83f306bc24a8168815710541884057897e0af2028c05100ae09cc537405180ae01443898009000e02ac00885f50d26181c14a8b8f0e1e279c039808504ae096438487f7097e276a055c05708161c4c01280230156092c154886a8157015c3898259000e205202bc0510e26009c0128009000e1cd402b870f042602ac2f987fd0d260a544f3876d04ae01cc38481f7897e2232055c0250046096412582950155015e39a87130012008c00385f70be61ca4349829514a90146389805700a2016450482890e26001c0fb80c90122015c028805904d628220fbc9e704b21c12078c8950dee1c9432d80ab8be61ce2039c0ab0f52208c05587a900e6211c3e187310be621540788049106a10042048b8b0a3213f45178a770dbd03c6039831b108d02ae3e181f9109a01cc42380f1028a02ac41f81fb106a0e9c15a885309e617cc42a81f717610ad60788073108e27a40fc80ab107e07ec41a87c307d626b4403869e83f7213415a81fa863727a407841fb81e201cc42383c90f86051442984f30be621544ea81f715a625645c5851912521f6c44281fb0a9502ae039884701e205141e180ab106a0c6c15ac0f100e6211c0a28b22815703c403988470786051405583450656214c15a8073108e03c40a287c3010a1cc4212843510520adc12c826d046e1f6c3f7865704fa16bc37d85dd0a2225541a585d30a7d02ae1958853056a03c4039884707860e240df81450e620d1c2128435105202ac1a88467081e104c0268746815709dc3e180f1019202143988865051601743ed8bb50fde073444285af0cae1ed433786fb04c609842ee807b020e06d428985fd01550ad60788073108e0f0c39888550c1a10cc4ad8761117907e615a883f03f220d4039884701e20cac42983c30e620d1c21a8829099e0afa1a3c073108e2614078434586961192195c073108e03c40a287c30be601245b5885483f303c40398847078605140fc831b90a617cc42a85930952255a15ac2b5106a07e442984cf01e201cc42383c9028a1cc42f9885515a625645c584f90a3229dc29d88bd17d620a215ac7c3046e03c403988470cbe22844d681fb87d627a20fbc0f100e6211c47883ff05c907a60fb8b6681e303c40f482b103f507a615a885503d220d40398c11108d0ad6039884703d220d43e18755056a09dc14782950fde2ed43ed8765122e20fa15ac073108e03c43e18755010a1cc418d81fb024620840a382b50a4217bc2198457107e15041d784b90b461bac464860f110e033c3f780a50b8227d43ed431b80e6211c0f4883501e21d543e18731081210046078b8b12b614645ba883f1252114421b8a2f075e097c48684ed09f2150442684b9176107ee039884703d221ac41a41e981e207a4157831a83d307a442987c30be621540fd804901e201cc42387310a0613e45c5842f06560aac1a3432b8bde303454a431b83d2214c3aa87c3010a0c6c2f98855076a168c25c804900e6211c3988543100214ec1a288bd0a3225945c5842f15290c6e0f488530eaa0ed435b87c283f707a44298755076a1f0c35b875501e20abc15887c303d2214c4268049076a01cc42380850e62168c2f984b909822154480834b152a25f43c781fb085e10dc270805d17160cac5c841e983d21f0c3aa83b5010a219c37185a30972197c31986570d4201cc423836d01e20c6c42684c10f1e095c105834b0fb6150c27d85071716100c1b58123143a00a459b8aa315ad0dae039884706962afc2318b9b107d0c6e0398847055e0afa078c7c30eaa01cc423808501e21e3c18d8835076a10645fb85a3098221341b588530a02182411b86190cbe304c450898a86d703c43c787c30eaa0c6c41a83b5010a2fdc2d184c1109a01cc423834b09721cc402485f310aa08dc457865f05ca20fc4508879120e1dcc164813f05e60dac23144198eaa0c6c41a83b50f8603c43c7808508322efc42646b78dd61b8c46485b30d6e1dca2d9c3fb1485106618d88350f8615e442980490ab6156403988470e6217cc42a8b2b104216cc54a836b913a2e3218dc4190afa1064078831b10a601cc4238bf706d612e460b82d705ca2f7c204840115be2e2a35bc7c304d6302a20cc7c301e2) (ReplayFast.packedGroup 6 0x216a331c20b0e5a00d424d8662906b1cb415b480984ba082c2c8884b110a195c44a826d0fd616240b6803b17751646105825d010a16d433d87d7042216442c98b2b02661e3c0038277006a1ed444280990cae219c07088950dc60e8c11f88090b451646418883b0a52164233dc2950cf516461aa85d70b2221144e0826d07d625743f54591983e0b9e25d84aa854b1d4441880851092066c17382a50a5216444028aba8b2320ec2eb89c100ae1642152c5b50bae164c5958133000e083c2d387d7106a20fc42289c10a0209cc1528b3513ee2e7c2678a0c907f16d42c98b2b0266001c10785a70fae120c25583c50e8e0d3c01b832505ea0b744654835842216d42c98b2b000e083c15b8277045e195c44a8a650955169e12c899a85cf02140cd875105ce201451e85a30a5220c41d383a3108a212c393881b0b4e195c32e888f04da1fac41a87d704b202dc4a6849911de11ac1b78c02906b195c44a8589122a20a40b6809903f211d2414c65d111e182c32b889511de0b3415645a7910a08cc3eb82130b4e1faa173c19b106209b43f58213045e197c450827105ce12cc164890702c620ec0a8841885cf15e4280826d0fd6084c11784cf04e6195c44a884b097e22341d185291046175459a81dd0686106c1ed82e7132e1f5a173c259016e166c4a682e715860e6a411c5790ad616e42db88218c322e7a40cc57909fe24ea403c6eb11921fbe44387ee900302cc12547fd8aa6222a3fbc5890fdf09b43f542ad82ee0844042824314ca042c4d781a3039e019415647e183f60952003c00710e919ee003867a8bf7001c2fd47db800e22ba3e1c007162d1ee600389f48f53001c5c84133800e04ca3c7c00712311dce0038a1a84a7001c1294047800e011a3b6c00713011d96003886c8ec3001c47d4149800e052228ec0070a391d56003892e8957001c2554739800e2b3a0efc00703bd1cd6003890c8583001c16042c7800e0b1a398c007124d0b1600382c48607001c181472d800e2192038c00700e11ca600389108e4b001c45e46c1800e1b0238ec00710511c6e00388208517001c1454719800e23aa172c00705c90176003805c8b430fec2d0471385be2a42387c3bd072d105e20b80908e13001c16282c307461fdc58d87fc8ce313541a786708e0b0ad40fd818902d11bf621285dc8dbf001c36d82c1058a0e8c1da87f70dde15ec5ed469b8a420a5c2f7469987f6153c11a865f10e2228437a855592ee173a2a7c54f0aaa1a6224dc49b0d3501ce602807286b30d6403946b797c201ca34ec9cd00e51a5e49f80728cc72c7c039465b89362a9a321c99300e5151e24d85468c7f2344039463b965201ca304c49b135114f624d853c82b7056c03945fd917e01ca2cec49b1159166634e80728b2f298403945918e3201ca0c9c19300e5157e5c78072831f063c039425384a601ca293c81900e5011e02380728a47258c039451f8cc601ca25ac4b500e505260a4807283bb126c0ee451d92a601ca28bc91b00e513a658a8072899b2bf403944cb8c7601ca264cb0d00e5131e508807289872c6403944b3952601ca256c71d00e512ae495807283bf077c03944a9959201ca24cc64300e50c6618c8072892b1f840394481957201ca23ec63f00e511ee34b807288eb25cc0394419936a01ca0c6c18d00e506460c88072830f061c03943ff895601ca0c1c18300e50b8e171807287df147c039436b8a4e01ca1a9c52300e50cae28b8072863f11f40394189831201ca188c59100e50c362cb807285cb126c37e42bd898e01ca15ac4cd00e507ee2cc807283f313240394195893606520ccc49b0331065e186807282d312cc03940c3895a01ca055c51d00e5024e24d848080b311ec039405188ea01ca013c49b05c9009624d84e88047126c0cb402190c601ca00bc4c300e5002624d859c800f002400380170e6a17dc3948021004a008c18884090125008e01180170e6a17dc3948009000e17cc349851900b20d2c29f4025800e008400b87350bee1ca400484010125008e011807300a207b41058709097e29443874023802e1cd400480070be61a4c01380250a3a132418640218046005c39a8009000e17cc3498027004a008428e830d0996030a011c0170e6a17dc39489e905790086010807303f6005c39a85f70e5212e425f870904162402010c02109da005c39a85f70e52002400385f30d2613f4285850506221cb41a980ab00e5008600b87350bee1ca4028802100461c3c0b481f90e120ad403983470746238c15e41f9804a0084004820b03f105a63878051002e1cd400380090bee1ca444288670dc617cc3498587063e097415e84d50b4605a424b832a863f014400b87350bee1ca411c89e904bd0af600b87350bee1ca400480070be61a4c0288239004e0e8c53587fc856b066c061c0170e6a002400385f30d26014411c802713f901660038009002e1cd427685f30d2601440138025018613e403980590e5902ae028805997261c3a00bc017015616dc27d82b50ba9005e00380170e52102c1f74017815616dc187801700a2016401380090046001c22285f5166a1a4c27d851904e209b40dd870f09d6159423b8b3d02d223541d18b0a81570c7c055831082d3002400384b906d502ae004800702d202ac37783db080600442fa8693057a0ec41f5805114ae)) (q (ReplayFast.packedGroup 6 0x84442821116aa0904258816d07a60ff443886f50a262114273865f1142026426885f31096082c25a8751170620ec2ab88310aaa05cc2e586990ede195c337875504d61fac075826300ba038c21e81208b771494290856396f22e7a2abc593059e0d841de83eb07362f042e7843d15fe1694595805c8a2713cc5c944e789a2008410584e7096a1f342c9849889cf008404c85f310960e8c10584b50f9a299c5e08831059e0d8437c8aff07360d0c392843d173e149402e44b584ba27fa1fec16d00420ff424cc5f310950ff618886b70ad6082c595851c87a72d54258816d042200843d2878b110a26cc32e888f0be6212c18880ab0606211440284f314be12442a5817306e20fac2f5830b9062156c2b680da8607005c028869c84930c4405585ea82e700842f9884b051e0a6438e8725047209dc075866510ce29b2075c05f0fd600842f9884b042208e404287a5048212c40b980eb020e2682075c0210fd616a40758a6d07a61b420b9c16d0042171c0b9817d0f160c4435b82b5015618fc02c8149892a2de428740eb80421fac2d4881b0e4e188431c8a6d0cae19bc1308263036a01ec1fe80ea804300843df40dd85c63002023c0ab0bd1008642480dd096a0084023814882ff1c942ab805c82931e943c584070b7215ec04285d511c209cc13684ed108a1fac10988870cae197444a866f0df6223c43e84ab0292212c3eb85af04fa1624131896f01c606c40da817f0dda191c21286cf0a26177206dcbb109220e8c582404786c6101c2dc857b03361754470826d09da21144028bb10fd60e8c44383870cba0b244478490804312d406e884901b600843eb80470f160924181805917fa211427f8017113d0c0e2bd830b173e0c0c4fc44178a1a0c62197c361013b0b8c1868af8808f1f5c108875106da0214105804704e61dbc442865710ce225433788970dc6168c1d187cd075e13541b0852306fa158c1368b390a761fac42285110a3211ac250884b18060b7c13e85af122a19fc131809d01d2189a181c7d70ea216dc2dd860706162e7c3f5827d0c0226e441d4047841612e402385b7173e141c4e94047841615ec023884509760df418589f9173d011e25c850111c214ec1858663065500863a8808506061e2c12b80470f9a08dc32f88670c661b8c2d184b90416008425d88451426208c19788e0808f201c1b082570ea20214105826d0fd6221c32b865f112e18cc20b83a30a46011c26a85b709f62ce43318bb90a7621143b9851108d62a1416e84a0882f0d842d184b9004212ec4228a13077a2ce429143039482105c0cd857b010a12643f788670dc60c0c1d187cd06c2166c29185b709f61a2c2bb8a8509ce0abc32dc53f05da14ea291c57b06162d1224cc19b010a1fbc43386e306061f342cd84871029105e0cd87510af6021414a828905221cb414987eb0882221c43386e3041e0d3c18183a30f9a0ebc1b0859b017a0e5c24c865b05d2105c57a40db896a212406e80db02d614041c0c4cf0e32227a181c78b0b4612fc31d88048493084425a87a510920214393881b097e05dc52781a103e207bc1178657112a26cc121810b0c0a1c0c3fb85f881b7036c5a180db070616dc183857b0a45036e06d830304921f5c1c082770422097401d82330cae2254258820b09aa29c2331c4bb167221121c0c30b07020df615a837c87030c2c06d82490fae0f2c1c0856389da13fc5c9884487030c2c10584d50a762bfc45a851b00b90df610584fb065614ea124c38106fa0c2c12e857b0116004423f82250aee158c148872d049204cc01a80e08ac7097448e80b301ae1cd415b430381b615ec181852394561752181c0db0af627e206fc13301c1036e12e857b010a15b42b185b706162e7c1c383a301b6022c06f8303125a1f5c44288670dc6082c50585a2896b09c44244427869e14fa1fcc3a311190cbe59c830a84a315ec2dc8b4e82b7223c3058751010a017c1a7803702b607e4235887d11de25a427682c905ea0b74250851103aa136429f851503da1b3c19781a482b7271424c82fa81bb20c4042884901ba0ed40ad878b04a21f5c52f88450a02221451e865f067e133c45084bf16ba13a402882c90c86241424c425182b60374128884886cf28f419f4251810a28f43c58831067e12e425f880503f615e4280831909d2014441185d504e6106c39c83dd0aed056e06e8831076a0214424820b06ce1f5c12b826d0fd6221c32f88670c662284371833f0972008425d88450a02057c5ae8bb900221cb41138a37017100860c481fb02b60084128802915110d9e0428663109622ec19f83f90a02141c51588450976221432b88950df6021413687eb0b5e09f42c489150c0205b404c883b096a0d9c28886fd0a450fe604283b511760cfc25c86631096084410587270ffe206c29d851104da09c413987eb110a1e943b785af04fa195c32f86010f6a19bc37d88a1014202740d982610bba0f3c0da84270d661ac42ff867d07f20b2a331c211010a198c4424809897212ec24a46638b6a082c43382a50dc620ec19f859309722cac0038663097621142808bb88cc702ac24a8b790ff628aa2c8ca0f067d0a9605283b50cae219c44a86a10dc620441218a17067e127c18840dd90921d44152878b04ba082c2c888090fae198c4bc88b5056e08ac02e80dd09aa) (ReplayFast.packedGroup 6 0x168c04d8381102502ee13687e281370e8c1d883a70002205c0a2834b099e240423284350e3901d6199833709410086014809a80232e9c3ef40018002078c3f540018f7e008403a8845002202ec0008887100a17cc425820503f217f424a872509da03aa03ac01100ea149c000401180ea02ec3c5800101ae14140ab883b02b605b40bb87d70b3605ec1d182cf183615cc23c801100fe02f412a83db05260a54220417b8f7e160c05d878b02cf12fc55d415b82ae20ec03a83bd01761e2c06b84bf02b60b7403a80010a0a05762678c1b0e3201ba0adc0d70b0600042828075183611a43df89ab0949055e06b80bb0f160e242c584bf00ea00042828c1b0f7e1c643e68aba81af211406b87d70f7e02ec3c581770b0612f4010872704222214489864b114e195c32e85f309de073c44a88970c16090c3b481a302162bda06bc0750002055c04582a5002216540ad8295044a035c5b641578176055c07b816680eb01d40ab415b840a169a03ac7bf004220c41fd80750ea200041028085004202ec3c583b50be6291c2d1884b0972201425f8505092901d6010815b0fae221410885a10be620ec4258657112e225406480bb0f16206c3938075108a2014414819280eb0004102859301761e2c28284cf092a01d429d8543097e05dc28888b1078a0d0c04c8bc1173d056e0ad84cf0002056c282820505f214ec42585210266169a0adc021019202141fd80bb0f16211440286bf046e20ec32b865d10ce02dc44b86e30be6168c42583a302b609642f1877282af2b2c00040bb854a00040ae80bb039219ec0ff84d5096a12540f481988177078c3f580010f7e221c43386e30cba223c042815d0022055c42282a502f61dbc0ff84d506e20d6c40481e90a76150c2d1805d0a320d0c1d187cd01762e7c2c98bc086e32ee453985fc86b7000427e850b173e16fc392824908d612ec2c184ed004216a4443865d10e2219c44786f50dc612242e788fd0b460b241f5883107461f344f583599656001a0bfc5bf02fd0a9617c884a83c709a4000417b84de00020b9c1e70331055e0b0800180021efa0a4c051183504860fd8b2e81c708645fc40758aae146427c80750e4900ae59584ad0e3a1472000c021093200043eb85950056096414a867b15ba058a05fc56f16d900ae00087d70f4a00ac1d18a670f9a20c405f8121099e0b3c11b88710dea038c2768b7318350486010884509e617cc425823716ee064a05fc7cd14ce20c411b88710dea1974447859b004202fc42282cf07d617cc425812109da13e428185cf173e16a44fb828f0fd504861d18a6710621f3416784d50b36306c59c857302ae1c2403f80bd17822f0c21e8b9f00ba00e41fe40e380420fac2f9884b0b36173c45185a50fd61dcc14e89f715fd02fe01084f310fa020a015c0010fae0084042802b0f1617cc4258295046e219c37185a3100a12fc02881730abd00ae00087d700421e94015884509e62ec4058c4bb0107062412b8a030e5a0d62015c0010fae00842e385f31096095c10582950b2a057c0088227090e093c3b0808303c609d2000c0e304ee00043c58121029202c405f883105f200ac41d82cf077a0dc2015c0e3000204840a480b1054a1d440528211010a206c3ff87271176168c44286570cbe225435086330486074c0bd849f07260e541ad835d021a10a435986b50bfe188401580d0854b09dc3c580bf10620a940138940854b13441df830a817f134401085f31096082c05f82a50ea222d44bc805d0d362dc42dd42a584220214118865710ce225435086e30b460a9441d8557173e140c4e942a586aa029446240bf8042084410585f3109602142df80bf107616843b783d30ea20a9411843d384ba04e415b40b180021e2c09080e307460f4c418852914ce158c273803b09a20bf41a18b9f09f225ec2aa815f0ab2004412e80b1147e27bc070456384ee0b542738557173d155613b85548aaf00842f9884b0aab14642de889089cf09dc01085f3109602fe2c980be87fb0c8418e82fc87a704841d180010f16134418587cd059e0dc6000878b024213440718277004217cc4258593041627dc2dd86f915fe001c1a185bd173d0c2e01d815f01161cc20a4c0e304ee00043c5814902410be62f980208293008424c84d1015609242cc85bf0416158a090c0010f161e9407182770042171c4228513056a17cc425820b015616640a440eb90ce1b8c32e888f004202142f985a30922152c42583eb06e20c2c12440018f4a038c13b819b0002211440280ea80031e9407182770242008400080510be6212c12481738b32156c2df88208003221432e860b0cae2254108808510361c9c25f8177068e29440d1824303e207bc014810b0196186c31086130d5218ac0b983a7006200045e24173874620c416b83b905f20e240134121897203ac267884481d70214010888510ce1b8c2d183a30be6212c32e888f09e6144c2488a4504920b241b883eb0ab615b41c3883081c700843d28b5509620f4c1fe8513108a05b410584d10be6212c25a8751170620ec07184ed0a76150c5dc85190a420d0c00385bf173d038e01080850f4a22141088b55048212c40b683d307fa21c437a8513108a139c2f9884b0416134425a8751170620ec2c9865f114202642ab88310aaa05cc07185210ff616ea071c0850f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3128839086213a2313c4c1111910c6303857b07460edc1d7834b018a210c2ea840f06c213ec205843089d302143128839046e219c37185a3097212fc260885105ae140427446258f8e0ed407e860d097212fc26088510a02238402883eb0559188647a869f1192187e136887e81e30cac078461d8662227c20084f91695186e25c84c10a86214427c874a808f0c440234605866210045434447810a084c1188657112a2a7c22386f717522ba413c806302590ab658982c912960dea03ac07505590cee03a833a800701d400145ff80ea21ea21ac07508690f6603a83d88b6301d42d8416f80ea05ba0e2c075038917ee03a86748bc701d431245cf80ea2a822e5c075158904b603a812c8b7701d440645a780ea235a2d2c07515050bfe03a82fe8b2301d433e458b80ea18122b1c0750c41157e03a861c809f01d4027455780ea187a2aac07513c514a603a89de8a4701d4459451d80ea224a26ec88b067d12be2db85b9095e066c13884dd1731139e152840c89bb15ac2bc8618895f15ac2bc8619095d13160a28410896b002c0b144af8ba216e42db856b0af20034007869105822d4224cc72d16d9125e442879b132d11e62c089d1132d11d625787ba882f17d406243e5866e105a1f1c3e307c901fe2c9833307860e5a03ac07500fd119e09b805c88cb0d340a3800083d30ccc20740eb87820e5a03fc0eb069601fc0f4882b015611ec231c71d05320d042f7446185c60f04179445f80020d0438e445d878a0d6c02e84b7069a0bea075c07f01d5116e1a5809d08160b8c2648b4305e511661ed83e3070d115e1528331081d11561a6872480eb01d43db44538b260ccc55e44518862078c27d85d4889f0d2c20744458696150a03fc07f0f6d044e207840d0226051c220c05d0e3a10fe1f78540886f0f340a2840c8007000c26e44358b1a2d22219c25d0bf50b6618282d886170f2c1854431813a148a029c0530f5110be26a817a81bb0f1406e43d586860f520f1c09d03c510b602a8132883f111420f441b888a106a214c44508811076222843e80031194000441788be0002209c463000110462308000881f1174000440d88ce00020a1c1430001051e0a38000826b04d40004137826e0002205c42d0001101620280008807100c0004401880200020a2c1450001102622a800087770eec00043c3878600021e0c3c100010f361e6800087a7116400043c988b600021e3c45700010d361a6800086970d2c000439588a600021c9c45100010d6e21a8000868310dc00043378862000219ac42f00010cce21980008663102400042f98822000215fc40f00010a961a0800084ab1034000413b82760002129c4130001063e2278000827f0f2400040c58816000205dc13f000102761e3800080ff01d40fc8075017600040c7807f0f0602141a581bd04a60fbc38d809d018a103c0ab89e9103e1d242608366813b100c5b189e9157e207c3a4809d098a13042c842538696150429c871d0a0e04dc062840308622a520dec32b1331063e03a88130176000420581f910d61c6c15983ef12f9061e27f889e82af15e420b40c5801e003433b407f80fe000403a80bb895617d4415407f82ae0cd40c78749018a1f3c03f821107820f1c40b8813037a09f405d40c580ea020a03fc15704a61f3c0c7874900ea0ad403f80c502461c6c0c38475174e205a062c273083a025a03fca8100fe0314060830d05c62be408e836108c2104c04b418f80ea0ad40c7425382ae01d415a809d031f00ec129825d0f9e2394136809917de1f8a04ec3a30e920ed41d78813102e0c34171836111aa027403f818f0ced078e2b685b70b72148a0adc30d05c605a20abc82b00ea12aa07ec08506cd035e04285a281372214546876880eb01d407e8813013600041d8855301ae07dc3c140fd8136000403a846b103e11a460d850101d717dc413409b813620ac03a846b103e03ac4098c170fb6009a075c07508d6207c04d882b0aa603ac3a481570f0612fc12a888c81d70cd40428231076a195c3ed86a11741026e03a846b103e07a4042850101ae1e0c25f826d0fc61b642d185f50002026c3a4833f075e204c552881681af01d423580eb103d01d607e81e901ae207c25d808500ea1b2c464815a81fb035c40f84bb010a01d4363890b0d96232407e882703c61a3c3ce41e3910e09a43f140fd810a035c40f84bb00ea225c37085a31056095440986cb1192181c07e800117ca0eac3a488170b262cac0998007041e169c0f1425587620e9c00087db102d035e06b80eb0f0507a62f9882683c722143e7417b841612d2075c4d101d61d240bd80010bee17d4413882b041609741728501056e14ec290813282f703ac3a4815789a20f3401d8ad70416125c48040eb82ae197c35c817b0002195c35080850192134410589010a02140c41380eb10260ed426285f30fb620aa0bdc33506620edc2fa85f71056209c49b83eb04e61134094876682af055c00085f7104e056e13688870fc5055e268820b057e209c2f9888510561f3c12b87c281d715f416b8c171312009c16787d1180d035e04284bf00ea1b2c44b88c90dc2168c06b874917ca0cfc1d780011026205c2be84cf05ae0b3c3e889891811035e04d85010a06209c2fb85f3110e2214000882b0f9e05142d38b2d041e1ee204dc4bf010a) (q (ReplayFast.packedGroup 6 0x20e42fa83c301fd19ee0d3825b056d037e06f815184b605444a88735048f0a4c40040df81be04fc04585f50cf61a4a06fc85b0266096c06f8b210e6a01740d7824712f1037e12d80de8e4f1bac37188c9121623bc5eb88870f81037e49080de8653091c15b4209881a040c52640ff8e5a0824490813304b60f242f881c701fe0ca20d4c25b035200d4396824a8653013419486ec8e4300ec1e680e085d709cc175441d87b61072182c1c10ec50b4e18282a505a61034207846115c104d60a1813500b91c6e1b282c48e2f0d3402e442182861082389c89514c91c3e04282ad097229220c1c31f0306056a384c34b08251c0e04e867c8ddb0c141528413023e110a29cc441082504b60f8812c86bb0d2c29c40a786ba029c1c846d58a7600ec0b9c95102e51b4613687b084771ec413687c483a7051415b412184ae062409040638476074c442865f0c662ffc0688af100c617ea15ec2bd095114a605280a10aae14a4340871286f30b341bc89688d9f02144f6413b869604ec1e6840c8c4f0ec4313437f86fe214411b80850746197c43386330dc630642d187930976020c1de87df0d6b0eb4421437f8bee215c257857b010a0e8c35a85d5010e0dfc23b8b130d6f12e455d46b58bee2d6a359c08507f61aae1da8a47067d1aa604e80cd08191a3e2cd872d146e1db2345c4d506960bf2216c72f016e10b40884683856a0624263460988ee0ab228ac887038106e625f84c10372214226cc57b018a17520dcc6070af2270400b869708062d2c1a581bc80971eec3e9804b106e181c04d84d90371012e41c804b09de1f9c2e081b9897a1eec3e98177042220e4304871f0136221445385110cae197413b81d7112222543058515105e090c4d781a30daa02a4032858a809720e43dd82130b8e12f4446891309e61e8410285f70372051c137804a8cfb0d2c206449b8782126a33bc335008d19d624a80ab16f21504287834d0e4a1662292c403057e1c1a1adc13706b6000224dc34b0666119434d84670001076e106849a83b3076c0ec88f30a49198e37586e30c9a242c56c81a4886b017c21a464b88220c74000464781ce03a42ff42a385460d042f6463f840226fa0f4c3a3145a07a231cc30d05c6289a315c3c1081d1876360853e8c3704dc0a3805c8b9b102c20745c9895e23822cec507139511d61a582fa88430d3400043c9869a0f2441a41b986961c940dc805d068211d43dd808500020e8c21085a283730814290869b066a167429f82a50e0e16f429281b911e5167628584fd0e0d11d6102813700ba148434d8335078e298c29f850b0e0d108637588c904d211d2025c34d074600042068333066a20bc21083af00961d1c3a6452787460002222c4d50889136e2c983330bd911761d7882e87cb28f400a439981e2103400083db0d7500fe01f83cd07310b8600a87590bee0f941704399816e10641718399032211721dcc0510afa0b5c293418d879a05140c642e190a213041dc82e10b450ee616a85f7002a1d641d183b9107213361d38843099702dc12c814501c215d401b872d06010ee642884c107460b542fb80150eb209640a2834b0c8e10341f584010f8e29143d68205056e0a4414984b70e5e110a16ac5f7002a1f7c4e782d509d2132c4288759069613341dc87c7071711ac0bb8211122608bc2e48657112a06b41c5824287730ee435587c70d06084416f822f151a29f2266c14507461732265c5f7002a1d641f2c2d5028a13a41d1834b099e103400083db0df21c741ad8843004e0e9c452883885ab17dc00a875906960f340fc8145081a00041f583db0df208143d6818d10a2130431f418d869610340fc80510c3a18e441c403f83f20f341a584c9061a0b8c230841909960bec16a818d001e12dc513813507c900562fb8015007e17cc26682e109d2168c25c84c110a202741a580510c3a1032266c2e109d2168c25c84a98696110200ac5f31072005442884c105c20cfa16dc34b03f20f04171844108c2103450f82da802b17dc00a42e1810a1f1a00ac03f09d2005c2f988390192066c1a584a90b46167442184410c56104c21284cd066e1c742a0854307de13b4282805d00be1f1c3d68355046e1a6432b865f0cba1a84450865107220e3c05182e109b619fc0f78014899b1094421819b0c36110c102811f023a12d43e38693046e133432b8ba30fbd18e61a585cd8b9a1032220c147026e1102315c8390b9b01243e3459d802e0d2c07883c105c6118417d82d5169600f42058464895316144e78843078210642548716807f0ed401f86388a4f149c30c89891732152e1b184010e4100fe01f857d075e0edc2f98843099e0cb616b82cf131203361988401169500fe1d783b5076e0e8c31c862b097e16742f98737108621441a5836108d6191c205835b0e3a1f1c01f83eb04aa0cc43bb8b4b046e195c32f865d0a96225c319888f09da123429f82c90a22146c3b484a100ba1f7c16e805f0b360bd41ce85e30052026409280cc807f1f1c38e80c91582048c0a380bb00ba1ddc11b865f0cba18f4447848b091a13b42e682c90a7e03ec28d803f065a23b2323c34b08ca103c22b800107d6100409b8b4b0e3a017428d853f09fa1eb431fca450f8d18e62f988388c570ebc1db85f31086116e1b0830d05c61c3c0fc845a89d312fc2ce85a28863) (ReplayFast.packedGroup 6 0x12e458440e983561e5c3ca88bb0f4e001c0d587970f2a05fc3d085870b4612e42e485f507d60afc20189030c122162003c1ab0f2e1e54108817f0f42161c3d680070f460e9c1aa80e90f5622144e4886707d61b8c2d182e70d45001e3d6817f0f42078c3d5860d03c61eac2c981ab0f2e1e540bf87a10b0e0e2c1d883c90ef22214433820b0dc612ac59585a3000e12ec4818bb887170f041c543c983561e5c3ca817f0f42161c1d882730eba0fd452385a3097e12aa1c5c33309b60c16232872483c71e540bf87a1009203a424a83a3076a0ccc262873e82ff05fc3ca41938c36104420683410e2d05fe0f187ad02fe16d427487a703561e5c255830503262d7c1e4851903521de452f88a7075609dc44887a28353082c580419383c61eb427487a702fe12ac23584170af606ac3cb821109da296c2e98363085a0b24308417f83c61eb427487ab0bee064c0fc867502fe0a6438e41938f5617dc0f187ad03261e8c27487a703561e5c013838b0ef2082c0d4438b8b0e0e2c52f44e98afa0b5c37787ab0bee027419484cf1312064c1a58859114a140c013814883c717cc3d581e30972105c2fa84a9818a12a4381441789761bbc3d341e38be61eac20b85f30f5606ac3cb88bb03561e5c2c385a30bea0e8c0f18703069613640a2840f14b6177c39f4193877a0d2c199845308ae064c2074495876203a2194c09d0a950c16194830488f701c4000447586960002233c4bb10ee23ba1cdc9310f3109260a0820f00ed064e200885882ff17dc12485990ab616fc2a6885881d317dc23381ab0f2e161c24d87a306aa03a4091861b028a1a6c39f842511a503a624d87a302fe06ac3cb858701d21cfc0c985a30d7e1b841f586a117361c220c9c20b09720d2c222847b0a82138425d87a70a06216419a870900921e52074c17f0416097415b8725069a0f34074417f83561e5c2c387790bee17cc3d681930eba05fc2d186e30b661e520bfc4b9098212fc3d3831101560d2c1ea80f10a82216410781fd02fd064e3ca85f30f5a09ac3cc85f703561e5c3bc858714be221c02487a70cae219c44a86e30b4612fc1818193027605b43d1873f014a1b3a1c8c587097e233c180c587097e2332175c34b079a00020d5c1ab0f2a021412c873f04ae1de41cd82af05d61eb4180833f072212e426084bf0bee1e9c378849486030e6c3ca83010dd6291c46488870f3209b413587ab07f61d721c8c1ab0f2a021412c873f04ae1de41cd833f098212fc3d3834b0a3d0bae0d5839b0f2a095c3bc83010bae17cc3d5826d0f32221c43386e309d205ac02885c90a020fac38741ab8d2606ac2cd8add090e1a1a0d5c30107361e8c2c2835505d61b8c3498795046e168c23a81ab0cae197c3cc8275114225741bb83eb0722300c24286a38b921e9a1c8c2eb0d260c0423a81ab04ea1e8c2c2839b0d460d543d6859512be2b74212839101322f1c4b04693860209dc14a82890e5a0a9c15487ad0f321a4c3ca430187360e8c1da83b106011a4e2d785810426118c2fa834d0462195c43386fb0dc6168c25c85430a82174c299c5110dfa104a231c5f30f5506ae23a8795073609cc3d580490be617dc3d680bb0356118c38e85330682104a23ac22304da1eac2f985f70f5a16544b08b7b0b8217b40e3811d0e39043e087805c87371e543d0839b08ea0a443d685f30f5617d4062861b0e0506060c482b5030111d61cd87ad08ea1eac34980890416095c13985f5038e29d449046938f4211d43d5839b0f5a1bbc349873f0bea1d2606281450e051bbe2bd85c9099e0b5c20a840713122162349c7790f420e6c3d684750f561e9c26085f50af6031404e834b03c6175420784ed14b62ec42efc40b075e1e8a23ac39b08cf17cc3d6442d810a22ac1c3439b8f420e6c3d5842d08ea130c42c85f708ce153619882a50cf615b42ef83230a9919ee34d861b0825177e2ef8631868217c638e853e8a9b02741c344678b2a2cac1cd84670f55130e2de8b2688eb0e6c3d585950ab62cac494851910b2119e2fb861b08670cc4381442d8f420e6c3d58595052a16fc2f685f706690e6e14a85d70b6a257c26189290a320e6c3d384bb06520f245af843909da1e8c1d58bb0879315ec52d8859082a1752194c5b5065213621dfc16d13ca06221cdc7ad0a022da45af885886530cd452d4305818a02742274183856a060a180c3a70e7e132c3d142eb90ce2e5212dc1770d9d08264a48ac68403029455541e5880e263208fc0b7077e268c2cd836107362bcc18089b7085a079408f84b6835302740d44053869e014a0edc1db0e59071e0e38467056d071e0a382b683570adc05d8274835313541a584450a820bcc5ee84e11685069e18f82c68303095c149872d0e6a28020a8c2010c61037e26a80de81cb13540724143866a100c20940ff85ba1532074c1430411039601d83cd08e9038607480e50b4d00d601a814301c1037e39a8908815f0c143f64089811203640d440898112096c1238735177502260d3825b030a04cc19480df05120a54396825b030a04cc07081a703560604057836d01fe24240a880890be60baa0a8c095086609d207fc1850266069c12d8271038e17c407f85f7079103fe42b85f50791037e0c281330cf502be12d84d510b604cc0a880df0dde089c05780e112c203fc33d824a81ff))) (q (q (ReplayFast.packedGroup 6 0x9b43a283c1110e16bc1098be906b6195c38e8543099e1d4c235892506de06b2038c1f709f601ae1058444808f011c03581f706962692035c06b0a0e13ec3fa83350cf6141c27d87f5066a0d3429687250bdd01ae2da804703c6160c3a084d90bae07a2023c5b50bae011c27d845309b21d3c2c2847a808f01c4023855913f624ec3fa8535066a19ea023c5b500e2238425c853d008e17a42f685830a2214c4295893b033a128403586c50dd514f62eb8333066a1d3c3fa85850a0e056c23dc74103d328f423d407183ee114c25c81f9099e135429e80270ea611ac06281f70a3213ec1a5853f03da1cf42eb80710e8611ec2ca8abd031e198a038c5b509b20d2c0f485630696165c2da84d903d226942a181ed0bc21cf439a834103ee24ec209855900e217b22f0c58302ee12fc4994563899e13543a9873d14be1d020f4c1e90e9911ee3a68759069611ec25c85a303d319640f4845303ed11ee3ac834b0b2e16d44d2854308f619642d184bb0ea607dc4e0447b8666136c1e0847a8943168c1d1844e853b0bf41e0802683ef100c2b1406b8e520d342a1829d0e8a11143a9846b0e82084c04284b9069a1cf444386570cba225c44784a1091a0b7416481f707460bd403580008bbf09b42d9cbe90e89158e15f87f489d302ac3fd85b503f213240f185070fe9081e1038006891316dc43985451371065e0af86da82f309e40bc84b082131c94107834f032e1d0424485410bce17842f281088913155c14a87af0b0e12e426a85a30ef61b8444a84e8832f1c94107834f051e1ec414a87af0432161c14c829704ee12dc2b186650cd2225448586450dc2065c2f3853f0a8213b425c88dd09aa168c235877b074612245a38a7c832f1c940cb859f879a11920cbc725041e0d3c2cf82770e4a0a3c14a820f0f621ebc2fe8587043211ac25d85f70f8a16d42b18669112a191437085a3032e0eac3dd87bd0b26220c2f482dd1599158e2c3823f136605b4217877a821317a428885b30f7a009c14a87af051e1ec410c82770dee225437085570e4a083c2c185d7069e158c2d187c111ba12fc2a1877b0a0219c43e282d70bee04243dd45b38aae17a42888725041e0d3c1c585630b3f1f0446e85430a0216662fb87c48ac712ec23582950f5e1c9410785830722168c3bd86e31772242c53943b9880225aa0cec55b0ab217b44af87af0e4a083c02385c7133e12ec235857b0f76160c2f48511032e168c1c886e30ef6242c1b8419787460ec423241638b06278209ac34b0269056e2bd8415127504be2b18641025d03460bb819b09720674260815b01a2058c42885f5069611040cb82ad073317cc42742ad857e06f420187e4832f17d41a585cd0e06104c3a981971711058e25c817702da1a742b5802b862200aa068c17700a205b425c869d01a217cc11c82d50dd6055e46488850f8d03460b1817700a205b425c869d02b606740cd815710ae17d41dc834b106e110415683eb01a10c7e202859881a326b446080d0855b20dc3848197884a1bcc353860f01a1055e0bb805102da12e434e819b0966055c16b86251071058e0bb805102da12e434e815b0336065c25982c905ae055c41c81b904e61ddc31087c682af17240ab85010bea0d2c2d984030a86003c1028162832f161c3ab88570bea0ee441b83a7069603c441b83cd0882173400083eb084a0f6c54e8a1f05ba2b9a0adc4b902ee05b40cb815b0b3e1064420863b105e055c28080510b920fac3de870f07460ec41a584410731056e26084b90ea620f42ef83c5061a056c600831f0d49065e0b681770982065c25c860d0aca0c3441e87bd0c2221042e485010c760fac41783b50559184645d80148c1b05b40bb860d0b3f05b40bb84c1032e17cc2cf460d8982065c2cf84b9033618342638419108217240ab8271173217d4201460d898220f42fa860988b60b6a2efc4c105c620f2068c0a5075203422e6c34b086d16ce1a580f0877302741dc4303801e0034161419789720c0c41e82e30156065a2cfc843083221422c6c58d16050e6e1cd800682c30584003419992a206622ccc599057e2eaa2ccca9d04a61ab222fc34b08bd16461a08000826b04d4000457f843209f44b7455787460edc1d787bd076a1eec2ab8451818a15ec1b0834b0b9a11422abc3b50f760ebc3de83b70a9a1f1c1c585bd0b7e25ac19889b88a9b17cc3e2454b8b5e09f44cb86670bb9147e183830f103209cc20d44e984ee0a5414787af098b2ad43d844ad840a001a255c4fb0b3d125620a89f8892309a40034479867a155a230c34b08c1118e1a5849110fa0b24230c1f908c109be1378006882f09c400343c9910e15fa1cdc26904e21fc2173c4f109ea16420f1c4ad01561c7429d41b3897e11e20d5c5af04c606cc323417f903a1dea074c3ed0bfd001e003846303561e5c3ca888502fe1e8407483b1074e1e8c1d1834b06b61c740bf87a101d20ec41da873f028a0e8c0d587970f2a195c44a81e30ef20d2c20682bf0806216452d86f90a7e01cc267851101361e9a0f1c17f0f4203a41d883b50e7e051400381ab0f2e0974136839b0e4103a600381ab0f2e1e540bf87a10b0e03a42418a5f0ef2082c0f18b950cae219c35086e30b4612ec2fa82db088a0d2c3d18a5b0882100c2068413079a1094379873e83c71e540d587970b0e) (ReplayFast.packedGroup 6 0x3e403780570f820f341a585cd0ed200041ed86c70be6242c3e3807b1172117c198800714c625aa07cc7bd00df015c11c806f0e4603e400381170cae09a4536411780ae01bc39180f90062225c3b4883d000e141410281098696133c2a140f9842205dc25f858714a208bc0f781f10cae225444b86cf14ca129c2f9810b0bf60cf42e5406f897e161c0bb8211068e08bc32b8895112e1b3c1c684a680af009c0188069097e161c02b88410f8a0f341a5809b109e229441b83a706aa168c37183cd06961734267888107d60dca02bc05700de03e413684970fd103e6018834b00d20f3425f8587028a173400083eb018a109435f826d0a961f9a037c05702ee01bc3b486cb0cda1624368406f8f8200c4257850109b21eec0bb84bf06422dbc1a4405780ae210c018860702ee12fc03784d9107201ec1d3885106920c82037c4ed0a022264428405780de015c276803100d2226450983cd08060cd422740578062181c26c807b01f2172402b85250696188a02bc0570b9103e601884d9097e20cc3e08587074e2c2203dc23908d61da41c886c7074e242c0258a8a80df00c40bb84bf00de20f43de88850cba182c190406f81361ef2018c19b00620e8c1d883ab0bee01bc013882f10821ef404d883d0a020572037c5f700620ec4034806f090601ec3dd87c5152e0e0203dc06f0bea00c4224844b0bee0eac1d883a300d205dc25f819b0b0e19843658301094e11a416e82df0d0a18b403d8839106e164c13889370af2147c30c8a27173101ee33086eb042203240bb8587011e08bc08b86570cbe225431e8243178a01ec07c406f8bea00c41d8823900de20cc3b4804b170e1b1a037c0310bee0eac25f858700de0264084801f05760b7c33f812b0cca19a4433864506021da42a9822f0f8104ae0bb84bf0b0e090c45886cf04361b2c36387c10c9a242c0d1801311dd04260bb84a70d9619b412186cf043208ea037c3610bea00c42fb83a300d201bc095859311fe10f421c8109109e284c303808f06b21c740ad814113061d1a084c8cb0f8a042430384ab0bd6056c5e8412b90a2232c3e3406f86c20b741ce859310a21da40ab86ca80630d9437588c9110a17dc3e2806f06ca1b8444b830108d2225425f886102ee22c400d8587094e1da43718881069201a413687b1152e03240bb84bf0b0e068c18d85cb0d02185c01882df1836004c48387ba80df0d9437088970ed21f043fe830080d312fc2c381e300de01a45f281e300de01a41db834902ee12fc2c386e10dd6225444b860f1162129c430801b025501be0bb84bf0b0e02941d7830913a222c2034c1e903c612fc0cd8587062a01a400a833f0b4601bc24d882e80df01bc24d802680df0e8c037406983c605dc25f85870dc21bac44a88970c9a087445884230602129c4308473019612fc0bb864d003606840e780a10c1e0b7c33f8685000a162c016806886df013c329431583d20f7425f817703c607a41b783490336161c11c842d106e0cfc37086eb0dc60e4444a88970c1e22042a8847110c222c413b80a1034207b40e783150eea02ec1bac25f056d0c5654c8375062a0fc42d2442d897e05dc0f181e906de07a41a48177097e0c821a4c4bf0b0e0d221b7c3b507ba0dbc32488890f750f761ee80c50b910f762be8841099e0b5c19482cf13120dc61988a9c86df0ed441b83218a02133c1a588b70a8507a60f486e103c60d9432b88850aad07de427883308a220f20f4c1e303ee0c8444b8769109e05dc44a830103d2162413687ec86cb12fc2c385a2864312fc2c38be5076e05dc25f85870dc21bac44a88970c1e193443088b1094e006c052812b814206840e782df0d0a04ac2c54309912e1b842c383af0b4507de0f181f70be617dc0f485570721032e06581a283d305dc25f85870aa611ac42881e90dc2225444b8b850486129c13b8099014a0b7441e84db0b260ccc18441f783c6026c25f85870be617dc42888bb03d3168c1d7849b1079078e3a0899103c61d5c2f9875903d21d041088177097e161c44a88970486129c446849b071a1d3a0f4c93903c705dc25f819b0b0e01c40f18669112a19143708769094e168c3a982dd074628b4037c4cf00dd078e3a082111116161c0bb8211048602644d9827700e212fc2d185f50746217451686070eb2164c1b08bc10af617ac28c8545168610b20cbc071032e28b40f1875303d21cf426085de83d309cc39d826d0e8a082c0f18753032e1d34038874104262d84443874f0cba223c041887d09da17d45dc87590c0e0d620f1c1970e9a15e425782730b9201c451681e306421ce420d83dd0925078e26787410a0209b43a2821304e61cec03884b3162615cc5b0874f03c6095c1058bb90d1d078e39e84bf17d1065e0cb875305ae133c0f14197832e1cf426081e903ee15ec038826d0e8a17545f4848910b907de0cb873d098201c4276826d0e821d14109891317d217d442e84e90eb107a62a280710bea130c3ac41e38af617244c48544832f09b43a2825700e21d040cb8753110e1974447820b0bea1d643038b2b06e21d920cbc4af032e089c1b287810a8a17220edc57b03c906f61a581f9088101c603882710b9209cc49a418183b60602038c741069607dc038819d83f206f2038c0c5008e1d642c0874d069607dc27d83eb00e21cf425f86bf0e9e)) (q (ReplayFast.packedGroup 6 0x83c11d80cd03bd047e3e380050eb209642fb885701da09b43f98213111a0ec41d58839023e210a079c7c7010a2aec1d184cc81db1f1c25f84c10372214428084b302920b24310883881b31f1c51e82e0819f02740de867c817702ec00a40cd91722142056c1c10f61027e1988412810f13d42ff40618b2a0a8a00acbb70ebd000e23586e3121625a444086e1112e1b9c2378aad043e05c41ab89c3062e297400184f705fe1b32008c01f14fa1caa002c00500222762002c01110ae001400a8792800b004442b87c7000a048c10580610fbe0d2c22284d50a82138435488390092104c5d28ac080c3082c002812304ae060415b4015802a1bac4648bbc8023001413987770252004441c86250f26082c03088510a020422030c011107218943c987c7000a09cc3bb820b076a04a4091826d0fe602d422284bb0ba6020c56080d90fbd004600282730eee04a409180c50e0500163e3801113b209cc3bb809f0f260044124880f0e6e187c32b865f010e2254319863d114220e456d8a1d0c5e0ecc47a83f5074a2cfc083801301f6018401985230c2a184c31b80050c5203b40bc80ac810f181c042865f10ce18cc37185a3019a214447085011672021a066c2730eee0dfc06484bb01061f7c19786b4813f00442fb843110ad016651e8c188023004441c80590f2618941f2885680b3004441c8249010a0164428823710ce1b8c2d184bb05b6020c04f884280b301643f980111072082c124844509da140442b826b0d321dda04fcba90fbd016600888390416092439b8213110e08b432f88710c66228437a80cf088a13b428088570b52228c024834511fa0fdc3bb80bb15820d54223809f128a19ac3ef8555010500861528bd280230924042823b10a200840088ad508b5008604286b6802300441878249010a28f411d88510696168c25d81bd0d510046421809d004200442ac8059019a0b4c5a54059847621441a58249010a0cac263816d00b21f7c0c4879309822ec449984ed01e501661248ba6804308ec428809d06960924042802705e60b242334011908608ec428834b049200845a180110656016404281fb0e72120434184c70e361e4c0b68577098224cc27180f2804302741a582fd0492008211dc09d069615f426782d7114a0ca411d89891696009c281831884930edc1d783b5108620e412484cf047509261d183b7075e210c1da883908a2215c1db83b510720ebc421845b10a20d2c1d1835b0e3a08dc32e8867111e1b8c170879314e6111211dc57d0659086e1088a35176908162768b40840704ac348404b8f761f4c108804b122506660cc81ae83ff20f4572875283eb2ee45998670837f0e0c57d41518b0e226a003c151000d037e0df80de83df187400341e98c7e001a0f1c1bf1731075e0df84b483ab06fc5ee41cf8b5a001a0acc1bf02b1072e3608006839306fc48441c38386001a0ddc1f5000d01360df804c830f072c0034183837e143a0b5c1ff000d05960df816482bb06fc0dd415b837e05aa0abc1bf04e9055627e80068257142c00341258a12001a08bc1c9000d04361018006805f00bc54d402d8b0e05dc25f833f0dc22254375864d112e1a8401883b503460c6c0ea802d0a520a14121821b03ae19cc33f85530432129416f86f30bb60434143406380c6195c44a86ce81f3026439040d986aa08645d3860115d2049c09282790cd6148a05ac085110e21a419f406f80de152203dc4d3061501be03d877d00de0eac3ea83b70e8617d43ef860709aa164c1728b2b0f1d01ee03783b10fa60eac3ea8361076e1d0c1d184bf00f617dc3ee857b016a1f64235894707561f541d887d300f617dc3ee83a31702101c2db85f50fbe164c57f8358816b1c641678187170101ee1d887d3076e1d0c36b83ab0faa03e406c807b05da0ba41d887d307561f541db8743016a0c1c2fb85f50fba1f7c303827106b2023c0268248816b0ec43e981171702152203dc06f097e0ec43e983ab0faa0e8c46380b505920b5c3ec846b091a1b0c2fb85f511921f743ef807b087211fc5a140b587460bd41d587d5076e1d0c1d183b10fa6235405a88c706c2045c513831d070a10a4007876b08fe05542bb411787621f4c1d587d507462bd42bd854881b30eac3ea80d901f3164c2fa87de81b30bbc1d887d307561f541db87430746036446a406f876e1d0c1d587d5061a03740d381f900dd01ee1b0886f110e1f22037c3a3076e1d0c1d587d500de0c34171864280df0c3406e803b056a060c39840698aae1d0202bc1f10da500c603780310ed21b2c33680f8806301bc034803100ae0f0c0bb84bf0b0e1f0408b86690c16191425382dd02561f1c2c9833300f504ae2f983210f89045e03780f980d200c40a28057078603e43e385f3132e08ea07cc3330822000418e80f904ee0a3c26240f98b26136c4fb84de80df026c07c806f16aa08440bb8587047226c412189b302160a0c02b838902ee12fc2c388850cae197444b860b094e06840d1806508f103e603480310422015c1e181770b0e164c19980f9048626cc04c8277124503e61998593097e19a432284a705ba01ee1cb856d071501be428803102ee12fc11c88850cba219c30586e305aa0c8442b405780de015c0188069028a01ec24188dd079a0d2c2e6800107b61be42f9845f0f8d01ee0348031028a) (ReplayFast.packedGroup 6 0x136426b85c7005e1dec3dd87b30e1a155c3d8833f005a16bc37086e30f5e22041e7800309f616dc26c87bb082e1f0446e847702122c4c5ae82af054e075c56e82c080070cfc371890b110211ac40e8ab700060884043402f869600ac00280710b02171c04a823706ce195c32e88670e3e1fe43f3866f112e182c37185af042600bc2d183a3075e20bc1ad871d021214fc0fb851108d6244c2f184f50502038204ac1670f0d016e0238055028a011c139841709f60c1c02d83c306960d6c38e853f0a360174026874680b7011c04a82590112051413984fb0b6e1364015834b079a036402d824711ee065204ac02b000a13ec2db84d904da02542c0812502862ed411888670dc6168c1d3806b0f11049627d85b709b201ac3c34095812a04943dd84970fcd049601880af0f621ef41d381b2815f08dc32b85d90e2502563d787d30faa2ed41d3888c80ab0d2c0ce4047805600142c0804700aa02540578417024a17241368273055e0ac44b587c10ebe1ecc38687b106260a9427381530b5e104c29f83a300e2109428885a30dc21bac37186fb0c9a220448585dd005e285413f82810b4e0f3c04e87ba824b0afc4b540af882e00ac002858102ba02bc1b3819300e102be13981250b9209b40574193805600142c08abb028a059415f890e82bb01540cd8213111a0e8c0ae8071028a059415f81e282cb0e8c33e415d812a02d409282b10cf904960628524812b0154023802b000a16042e3809506260afc152827313f6172420b806104da00540a98071024a0f2432b865d10ce225c37d860b0dc600bc2d1833f07460ebc273840f03ee186c15482b3084a070429f85af0a220fbc0f3809b0bba11ac12687110502178a092c02b000a01c41368061082e16043d880690b5e168c37086fb024a09dc15382a90a6614fa070c26104c606c40704125805600142c085a30dd61934307815d024a09340b681a103da14fc0f381c682bb180c56881ed160d054e15f85cc812b003c006809504da17144b58213111a173436f4095818a094c006809480ab011c02a814380d61dea092c70d0f6616043d785a304fa0864370866f0afe06d40d540618ac215bc2ea405580aa011c136806b0efe084c1fc82bf054a00ac273840f028a04dc2218071016a11443c340558d22082c2228047808e141c007800d0dbe01540308ae3161625aa030c507001e003416182c7024a1404382816480ab141c007800d008e1b7c51d84ed03b1011e283800f001a0b0416182c5147613b4023859d00aa0e8c1d386bb138e11841a580e505ea2b8c23586910052122c0bb833880ab141c007800d05820b0c51d84ed03b20d2c0fc83cd05e5011e062813f0af6123a015c153008e13b4283805500c20ccc19a86bb147612ac015807f0b9a01c203fc3af1761018602a867b08aa0572015c5b5147612ec01540558ba6011e1a58047028a16d426c8153028601541f582bf0a4a003c006896b058a0b0c03f89f3043d01562e680478b6a136402380550696018433d834104da1c742a1844509721e1c3bd8167816a1dfa030c34b045e186c0a1805502a60afc035869080ab011c2da84d90696126c2cb854700aa1eec41783af02cd01561a5822f0b2e126c2a380470bae171c02a83a300c2083c084853f0a86144425c8193031e105c49d826d04e600542fc8701067e1b8437586e3112e2324440890b08460f244cf87b115160f3c173419382a619ec1f586bf043d018630d814302a616d402e834100c219ec15f896b068e2a1a02ac34b045e01540c9422f83fa29ea0c9c05d0c36164202ac49b0696054c02a820f0326150c1f5821f09721afa0f0c4bb03b3160c588415d8b6a17b42f785590a5a24ea0a9c5b50a3213ec0ae85e90ab224ec0ec83d302a5076628c815d060a17ba0e1c04b0f0d057628c84fb0c620d0427d85b507260d3449d805d0aba15640f041538b6a13ec29f81d90bd217bc2b284eb04ca070c0a9815c843f100c15f86ba83b703dc18f41c98e3a074a0dcc4010d21063633b800483131544242837682f7066c0ad40f9810a2fca076c08916c903662068b59000103361378014800b001406c80cd0312214206cc0d910ae03e43c9827301da0052066c17b10721f1c07c8793019a0844117865d0c16036442b8239111a0ec41d3884308fa05dc190418982f620e43e380f90f260334108822f0c4e297c1d38843028a2b040bd88390f8e03e43c984c10cba223c305865f1142195c44a80d910ae0324066873707d6100c15f8379169601d426440db8af6175427680da82f703e40bd815b01b2105c42b417b81b2215c1e582d70e32076c60d84ff0a1a2d2a06cc0f901b21e4a07cc17b019a1f1c108814504ba082c15b82770466195c44a80f90e1505ee06687c70bee215c0c48851177a219c33284d10a020974105853b02f605b40f384b1026627720c4c5f710ae105c105825d090600ec0bcc4d5039104ee1358014811f023c00a40f384aa0052066c0cd0f261f7c0448004819b1f7c3e380cd01e61fcc20b88570db20b82079c491019b033400a80f30bee2e72079c0f3000b00143ac40f3819a00544eb80cd01e6047e139801481e7033400a88570f8e012409d40cd81ee00143ac811f019a20e407981b9097e130442b818d10a103360a282590e92215c0ab82e104460a2437182b71216)))) (q (q (q (ReplayFast.packedGroup 6 0x18c001832714d21f1404e834b0b56213c27686f903a607e412c8b930fb901b6144828b0fba2bfc5c981f880c717cc005402b80560f6c0a282ea805709a42008ab28017002c0fa806d07b604d4134840107be000c055834b09da0fac08d829902ba00041d180c1105e1eec38f88370fa61d34442802b0c02228c03140c187d6030442087dd14b21f12060c58309da0fac02487bd0f5e1d0405286bf134e1a5444a86a1142e127c2a7824280db002c29784e10a560d2c1938003153a1be44b5809d001b0124383400b864e002c15d856d03c60774060400b801610041ef818d07b60924006834b09da000c154811b045e0ab4000871d0b3e150425c84cf05e201b40c38076801b000c420882f00921ef2005c32700161aec0aa800d107a000c42083eb05521e242608a450f79008e124800f848e1c72005c34b00161504107871d055a091c124400b83f2009c26a85370972003c272815509c6000c006832709da0fac08d806d079a0b0c123818f056e093c12c8569020207ac011800b01ea03ec07986bf0387070c419410180ba1d1c0268100831f0f3408d834b055a08ac3a38ab1064a0134079406d80da031208dc61b045608fa036c06d03ee08045da80fb111a03cc02d83a70e9901b615b824f03b2097a007c003001a0c9c27683eb03061f9400784b900062a74502896a801f0d2c2568540801b0d2c19384f9099e0c0c007800d0a820b0417982f7031e01b415f40c1801a0c0c0bc81db072e0e841e18249023607dc06042c587721eea161c145000214b41a682bf855a092215dc1790547076c002423f872a0a8c30d40918b06168c37086e3112a2204048817711b208fa159c5f3055f1e4401887dc855b08bc115805c855313541a588da837f0f3401d81bf0d150a3e14a818d03ca0a3a151c1f504910a8600187c4853f078c0ee87e4853b0514001872d069a00041ed810314d204fc0a281f70e5a0a4c1a6800101e20952012c72d05220a9c1a680250a810a660ec81f704a50a5e26086be852b07942b581e303ba0a3e18180c2850f09f40f2860701560a16127822f0e3a08ac140805c85070ec41d5882e850307e44c3427d8bea000a13cc1db02f2074213ac1f906b909ce1fd86be82af13541a5805d0e6a09cc01c8157053909ce39a84d502ae19c2138c15503dd09be0fa824e81ef03dc20d426b81ee107a026c0f70099005617c801484d3101400a413182620052080c1010029040e0818014827b04f400a413982720052046c08d002903be077801484cb175c21440258bae009212ac5d7088500162f4800484a717b4002424f8bd60012124c5ef0009091e1a08004848b0d4c002423b8876001211ac29f000908be14c800484570a5c00242218542001210fc4390009083621e8004840b0dac0024201851e00120fbc295000907d6290800483db146400240ab815600120f3c5e700090796188800483c716fc00241dd8b7a00120edc593000907662ca800483af170400241d1877a1bfa0dac58f17e906ce10681f482a30ebc0a8405783a2015a00ec3f5003900be0fd802e826b0f3409a4181852a06020d8c57b0929029e2c780a681e30f342654017802e03c20d7c55b0b8506ae12c824681bb0c3406e419d8b36121a0c9c3350009064619b805c82af0a9447c40fb81ee055a00ec12901f5006e00d801d0d9e1c4206dc57d0652027416b834b099e22944c4830305b215c406d417f810a16a41098a8e82f30ccc002416780760974105817881b317dc02480d9117602142e6849b0ea620f4068833e81cb17d407240d181a208020aec3c1081600020a9c3a90409050e1a7882c824b000c2a6411d8be620da087c13b07e500fe1a581bd05c60f0401f82fb081a00f431c8afe81cb000c1cc40e183b6005206dc57d06621dc206cc5f30009025e464888700d1024e20782a5091e1c1a048c7d30faa269c3a140098d1a1f72001c2730012000c04b4081881618aa02dc3b508b900ae41780a50fa5000e00184030b99002600184030b9a00241dd84508013027400184030b9216e401580050b0201c41368273002a136427683630af60c3c0f28a7506961c0c1648bed0122103c09b814705620aa40de808101260f8c004822b00b603141e4865d0e4e223c2d180db075e20f2062c7c100d205fa043c4b9097610fa030c34b0a81015615a834b01ca00ec2a083ff035d00be126824f0322043a001c003097200ac017805b00aa12ec25f804714261e1c3bd834b021217242bc81dd04da1c741f589890efe0b2410982350cbe2284483837b0f120e8c1ad4055800600bc25c80610af2105c257869700aa078a030c02f0006018415f808709820154348408789720d2c1564061805e000c02d8b89097200ac0438a1300c20d2c0de805505b617343e084130a861f94376883d00e21094221811d055e27ec346824f0fb1021e017800300b62e2425c802b098209141a581bd00aa0b6c2e684130d221bb43c48071084a110c08e850713f6150c03082af049e1a343be405b897203142e484a9008f12ec25f878c805f000c0178047000612e42544047800612e4023837d00d6141c2ce800f001a0b040d382c308c21c141a580e50d762b8c17b807100522ba43644047800600be25d8a1300d5000e02384fb00b601ac015800500e2015420b826d0b0209cc00a84fb0b6e) (ReplayFast.packedGroup 6 0x68c13d8064802713042c38277040208bc15681cb00be051c0df82110a2a070432b865d0b5205fc44a866f0c16223c1318261047a12c438589bb01ce041c0a6804f02de0dbc32781a5036e004c072404b80961e1c3bd80df0e79012e06680050982061403884ad009501c60a2861b0e9a07d4139824902f21d3a025c239056e097c038804b053e00e2038c4c107f601c414f824902f21afc3de4071809201c20c2c005098209dc11782ad0396051c0df8211114e0614446874d074608861a6842102f204d20c2c005098209cc0c286090e9d06fe14f834d040e09c415f819312d50616024834d086d060e0fb81d9039102fe0f581cb048e02cc05f829880cb01941b74157823600020aac0ab03a900660428019088d031e0638720829f07640c2822081cb13bc23640cb83da091c1c9827080e30f3433e406380e21d5a026c1d7046a09ba01cc1f905022de414a4005809a0012011c1bf0b9900160728023000a213c01c81ff00d60aa41a5806309c207d40c1861b02ae091c209403980460014427806b0552018c0aa812b03ea1f9430d81930e11008e0a787c1000a213c042878d019607640fb8023007207243a982370d66219c41986e30b460e8c1d782d90499072612c81c901f602cc4a740398f820014427814f0f1a032c0fb802303b212b406c87530d6620cc04e834b049a00e40c981f503da186c3f280f5866219f206cc25903a5032e3c68005109e1f043ec80d91066027414f88850cae197444a860b01ea1d4c0ea8347097e05dc065825a83ab0d2c0fc827500c6044a07ac34b013a1734159840100560cc407a87e48073001442784ad0a7e018c0aa812b0072103a0a7c0e5009a053c0ea82a3817607dc12b8a2483ab02ec079814f03ee1f043c68005109e20cc024802301fa17343a9414f81ca1f640a7804d01760754079c0f30e0507fe10582b5057507563e0875301760844002884f019a0214419823110ce1b8c02480d9067e1e3425c820b057601ac154834b03aa07d40f684130fca091c0ab414f811e20cc02687c1000a213c06fc0490b99013600285f7109d00e60c987e4800b000c2fa80030546053c3e0860705a61d4c1db8417000a1f64136825705321fb408f8213025208b40148a130476037a002c0051066000c1698753076e1f040a7811f02522e9c578883d0132284c0ed821f03a100163e086070006053c00287d904da0a643f68213023e284c5b082c6800b0b4c3a987c1082e000c1db86070546053c04288030e5608e4108888503fe195c32f886703b6284c44a866f11421b8c143820b0a0e087c5f28253000a12e413b8201055a08ac29687b509621fb402f8039014212740be81990b16157c15585cf0c6e01dc0d68263009a28e2169c2d305450b86100824e85b305e441e42a38f82053c170826d0ba21fb4109888d05461f6400185f50756284c14c82c7843e20f2151c78d05c21f0413687ed042622340a785d1000617d41d58a13053e20f410f82a2829f1f04042814f0b6e0b1c26c826d0fda0b6444388670dc60b842d183ab0bea20f40f681db05c70a9c12742e1808e0a1a16cc7c1058e09b40a785b7023e136404282d30ea60f242fa886703da1b8c105853b09722f92169c167082d0b1e00182d3050e0b1c25c80470416022412e86d5085d0b560b9853a858f20cc1d882c685a720cc3a9828700061f040a780fd0bea12e402381ed11bd0b0e0f6853a829f0b0c419857b029e1f9420a85d504fb09f430342c3829e1f9400183b1050e0b0c163cc1f0f810b0e25c899d008d053e00185f50006047c5af883307ea1f040a787d9042216e404283b116c2291c41e85a303b6087c25c825302860ab20a7c0030b72047c3e0827d05322d7c10f8833107a09b40a787ec8583064c14c4135826a103215fc41300c614fa14fc511006202aa011c4bf057e02ac011413d827a0172126c25308ae0a7a110c22104990afe0cd84b9008e0aee1a580ab0a81018612482470e3a018412482470e3a036c2e684d5069607e429f84ed01890ace0a28000820b0eac082805712650a9e15682a7084d0a5e0fb81d9049d0a560f280ab055a0a54114425582f2094a121c40106e108fe10782b6845302ac12741df9662077a017c1fb04b212b42fa80ab03ee093c15b856f028200ba0f5c1f7056d063e04482570eae221c56d879f0fe1063601d83cd04ba05145ab8b4c811b023436e4121842608443f881210fb9046608c825482bb00ac03541358056000429f83db04aa079a080c48302b502be057879081eb07b412385f081830f341e08757158e2102036c003090600ac1f5806d106e18240358841052e1e42036c00300560cc42008a9d065609d2015c34b00060c9c0158063153a13842d5800b0b0213b4154879100da03cc05d883701821d5c1e687c50002109407a83a7108203c430480af8fba02bc15940f5800620dc42784c1069620742d181f90c121b845148a0710810306031800300da03cc41b802b0b56213c1938a9d09c20aa43c884c10016160427683b50e2a13743e2406d8056018c00185ab109e0c9c54e84e105521e4426084ed0f8a2ec40368757075e08dc420865d111e118a036c063000600ac0e780fb000600ac1938a69013a0d2c0a2800100c61f1454e84e509c616ac42784ed00da030438e808b023208a413340c18056)) (q (ReplayFast.packedGroup 6 0x13e00d81c68097012c156814700260d340ae84128097004c0f382a8803707d41544013800a040402580130f220014260801b0f8a021402782990ab6075c0f181dd0fe22a7410984dd106e0cc444683a30125013e00987c5010a012c3c88005098205e442083af0b461bac4648047910e0e6a00dc04b00261e4400284c10fba006c02382490a220abc0f280a9040a094c30d81d703c61fc454e8219009e192c002858700261e44260804b0b46019404e81b5106d01961e08840809f0e8c1da8107106d011e2c384c1101609dc10082ad0fe2017c03882190b46054437086e310822254440890b0b76090455b809904f220da00dc7dd0b0e1e4440580c9084a091c0bc81cb10820ebc05285a30dc21bac44a86a10c1e217c0538277019a0dd424880d302461fc4568833a8027012c002801309e6006c023877d03ee1dec1a5804f049207d4055861b0a4e0782027c24702f21c743c4805b00fd011e0028047009e092405585130ef5013e117871d009d011e2c3824702f21e241d7871d008e016e25c84bb0575011e2d18aa90dd5006e002801309e6011c02d8013000a13cc123871d003620740fc82ba8037012c0648013000a011c00d817900ca0e8c1d787e902aa22e404b86c280cb076400284c109e6075c0268229018a186c40e8a0507d6059200dc005008e13cc00d805b849207d430d80ab103a0e8c23a401b800a13cc123817914a61c7402d801b0faa0ebc40e80ab0071006e279829f003613cc1d183af076a1fa439181d5043216a423588b902ee27c431a86bd03e2225407189b3043a0f441af85ca80b700140bc804709e6075c02d87d5075e2074030c1e50451016e0eb8005008e13cc064829f049e079428980c4808f13cc11782ad028e011c038881d069a02ac38e82be808f08bc38e817903ce0ab40a3822f09e602cc00dc81d0071004e02580c9002612b400d804f049207d405581ed0c361244023837505321dec0f180950d220a9404f404f84ee08040fb82ad0efe1df40a3834d0432000415f80ab008e05441e08788803700140bc8789019a006c24880ad0ef6084c2d08787013a039a00dc193048e186c1e381f503de09c410140138096006c009829903ba078c0fb8249000a1304066804f0aae25ac0fa80ab054a186c2c184130002168c1f583310dc61eec1e08881135a1ef2027c1dd03c6075c2ad84c10d660704109888d0746024c1a581568037012c00981d9000a091c0bc81cb019a006c30d83c700b61ef402681f50f62013c0f785a902a5016e002804b0026006c1e3861b048e08dc32e888f03ea06f457681ee8037091c0e580cd02f220940c984c10922006c2d186eb0dc6232444085150f7a269c3dd804f03da10cc4b5404f8f7607dc14b806103ba29e4162401b832605e41d183af00b61c0c07a80cb0d75004e00280c90026006c12481f50c3612b41ba401b8192091c0c981cb06ea186c1e3801b03ea07bc138812b150d006e12381cb02f2130400d80cd02f21ef403282730f75006e52984c10192221412f86570cba0adc248839f112a182c0de89bb0035004e00284c1019209dc11782ad0396051c00980cd009e0d3405f8071057e000420980ab07d604bc3dd83c1012102fe1a6819303ce081c1388a86809f0ab40a3805f045e072c100804f053e0d3415f404f8b0e09dc26081790166168c37086eb112a1a84326823d009e08642d48a9f13760dbc30187cb0b7502ce1d1834b0269004e156820109822ed4066888d00260ebc03881790fa901c61d18464809f10940bc87e9075e029442f404b800a04040258071009e018c3ee814503b207dc12c82b7021a072c0dd81df011f02cc0d58195044a2db2038c77d0e7a07640fb8259028a02fa027c04b000a1304027874303ee033404781370c3601c408d81f5052e09242ad856d03c6077420483c7070e1fd419181ee811f00143a081f7098212442d983a3011e092406f8299082207b43a681e306621fd2047c3a302f2064c32c834b0e9a103407a80cb0fe9013e00280cd009e023c06c87ae811f0514260808f027e03941248411025e096425681ea825f07b430240e5827e0514123819303960adc12c80f501ca2a1a047c145011e037c3e980d9895a036206fc085009208dc4548410811f0514123817903960adc12c87d307f6239a027c4c1040207dc3e487af042622341d1804e8097056c0254077811e20da027c22f0e3a037a025c00500961e4403181450f8a03340278077106e04fc26085870736221432b865d112a182c4dd81070152006e0bb801a820f041c1218410820f064c07a8a9c815307940ee8245049d01de52f83a3074e21040ed81790002094c15281e303ba2a72027c0630f8a0514399858704ee080411782ad04561fc428a81cb00be195c32f8a5f112a18f44dd870b0132013c41b8279108202a4097834d096e10dc5e78076809f0e8c1d3884102f21192025c04b009e1cf40a2813f095a037c07a80e7049210440f681b881cf03d40c9869101cb032c38140df828a08bc11082ac809f12b400280cd009613040098065110a19743058657112a013c30d81cd0922070400d81770379013e11c801300ca0adc027825e80cb0db414f806104920cc406582c4809f04fc24884c10b0e14540e086570cba225430589bb053e006c0bb81d4803708e400d84b10342) (ReplayFast.packedGroup 6 0xb6c4204023801617cc00180230f21001e00585f3008e051409f80070336006c00184ad01ea17341a5840100562a7429f80730a220abc12c8074808f01c402a800b0be601a400d8417069612b404e8063000a001c260800b0b02011c24885150382195c32e8213112e182c447888d075e2104304859b08c611ac47784ed059214fc28884a302c605d416e82df11aa0bd434280990052195446181a5024e07ca023c0630036105c003819b008e0ebc0058841015e1822023c0050982035c37588c90036011a042c3e7023101d614e81d2800f002c2f980030f22006c1a584d5000d01563e28035882e006e0058075024a01c400d807500c6001411b865d111e04041a58003000a01ac26a84ed005621f406785390c12020c41b842500130024420401b80e201d402a815b0112082c12e80030fba03ec0e98277051a0a2c01a801a80ab01c402a89750f89015602a80718be6002a036c0fd00c501560bd805500e201d400180630f2201b404187dc80db00140368003024202140678836810b000c405800b000a16041da888509ba195c32f88a107b2062430481ad06aa2102038c0550016160400280750006018c3c880bb041601c4372825703020ada038c0bb000612ec10884dd01e620da02ac07100ea000c3c8820b04ba0152038c00b000a11ac038821b0dca01d4001880b0f22082c12e813b04662e4c0e987f10cae13d413b85af18062254337870b04c60f5c0e240758bea002a038c0890eb501be0fd81c9051203ea034c0bb01e5019608185cc8063076c0f1821f04a5002e038800a805f07d429d401183ee0452005c01100160014032836d00ea1f14399808500d200c4260802f076e04a404f8c18805f1d5c3e284c1033602943ee84910fe21454109865d111a223c1d584ad005e2a2c420806f09da196c4d140a58f8a016411c819b055e14440bb846b04221d5c26088bb079603e41d5884103b60d8404b858d0cae1452018c0750f2201a43e2800b00620edc05280a90dd50296018800500ea1f14042800b014a2f92054c8c9110a1f740ec80a6806301d43ab80750f8a00140088791011209740b584910fe2221c32e888f006221f4276803b085e06a426a817280cb002c002806900ea019441b40a79192183c0c740a5897600c2032c7c500ca130402740658f8a0194018409f8dd61b8c464860f1216085c5bf823315a2154c10a82b880eb004420b401f897a221446586570cbe197400f88951142182c447837900e901a600880cc80c309dc21a82ac80b302ac25680388023004400580590b31012e098813c8023001400881e5001601640308069098217dc0558097015a084c44683b7075607e43ab804b108100c605580310f21018602c8085000a004400580690bee01843ab8c1901371bac464810e80c317dc0308076812f075c1704061815617dc1d880f90dd600e4464871d110e08bc3f881d700c101a602c8011001602ac01c820b1329016e05581e505090166008828680af1a344204031841600e2008c0570016001400885990b0612ec2fb8be70ead00462c180050976015c235800b0c0e025c0cd80110e1a1ecc03487411832031437086eb0dc613b427a84f1112e183c440811f02522b4401887af052e14440f684a302e201643dd81b104a225aa02cc3f5146203a2008c0570016001402c805b002101662c18058812f00140058057023e026c3bd8741025201a4303858309762f9437086eb112e183c04b81f704ae0a5c28883bf0d12092a04bc00b00ae001408f809b0e8201a43d7809f0da213b42c184bb17ca1ba435c86e311021bac30786e1112a1dec10587b30c0e2a7c05287bb0362135404b40a582520fd41d688f5079e035416682e70065027e002800b00ae026c2c1874109762c3c5f240978a76094404b409b8b0612ec5f3860709761cf402d820b0e862c2c5c98a2d09da06c412884d505861fd204bc1ed12d502561a18a9c80af059c04a809b012e015a047c607052e01be0fa808e80af001400580110f5e1664018c17700620a7c38685830976181c02b84ed09e20a9c12782490ab2076c2ea87bd020a107202bc4bb08d6122c0f086bd07460ec41d587bb0f7a076c1b0826d0b1a08640564011800a160c25d800b002201bc55d4011800a221402b8657112e004204dc167012a025c3bd80050976002c3be851316162e4c3c883b1075613b430381c30f1209440d881db0d2207b4171409783b2023c0fa804d052e181c07d408f84b207dc0ec8133047e023c02e40578422221404d88a70cae197448988950c1613c412d89af0216015a04ac1670272025c0ec81f704b2025204bc00b000a047c2cc84bb08d6086c5d983a307620eac03785130f2220dc420817703b60d842c68990812b0adc38e81fd011d01fe10584d500fe0ada033c09903a100ce30a86b1006610ac033844c812708341294091847603da03fc967033101c62fb800a80cb12ec027405b83b2065a027c3b107ea292a025c51701ba069a005c003001500d61e18bc90069006e0a387dd1082180406380628027076c12a400b8096004c105804f0026012c158820b000a07fc2c1805b00ca168c37088970016076c0bc8253049215b4288816305ba03aa005c20b003611141a5800b0825006e00d824703fe009c02e8071013a06ca038c1ff004e24f2032c15d02c9))) (q (q (ReplayFast.packedGroup 6 0x2c3c884bf009d002e00080350076002c2fa800c802b00143ee807b019a02bc3c882af07d6022c28886dd029617d40ed8005097e160c40587330002221433086570cbe19743758097112a18f432880d70fe2031408b89bb089613b4020851c801b076c006401182860ab4049802c801b001412e8089041603ec02681988013001400480270bee1d5c42087c510ba0034007c791097e307a006c7c50002003441b83f504120e943ee869f014e17d40ec400d8f8a0004023809900fa1f7412b800b0bea076433886dd01f60a6c05c40098bee00143ab858300021f14004800d106e0fd40078791097e1aaa007c59b04ae17d40fb8011033a1b72006c009000202bc1de800d0bea07dc007400980021d5c3e28129076e0e243ee8211002a066c004883707ea17d400588850cbe2bc411689c90c7a228435c80a106ae00741bd8043008a00cc33c8074802b00a40024009815e0ef4023802300021d5c3e28129076e00d42fa81db04160024578845900cd003e043803104d62bfc01e83fc801b0ef4023825715de008c0ce80bd052607dc22c826480132f2c1354001801a01940068001000a1f140048791097e034c036883680131d5c05d80d3069601ac41b802b015a104c0c9840b084a00940044001801a006400d8005001e12fc05d813b073e17cc109801f00022232007c005097e02ec10d888d074617cc00a800187460d2c04381650df2003c000401b801a00640cd809f01a61eec01c85f3003e008438e8247053200fc00d40218196008404e896a8033003405d802f00320144024804b0be60d2c0438413003e091c38e80cb00420274348401981760144024834b0032104c206873d0efa10941e0868d0f11006602480bb00d60d2c04e8073082610341e085f30276064c1cf87f5150e006435d405180a201a43c340518176034c035834b0056027403984130e0e17cc0c9404b8be60a8a012c00504ae00d4035820b013a009415b402f801a1dec05d806b069600ac04e8073082625ac2a68192801b0014006802f076217dc3e2804b01121e4425f809b01ad012e002800d005e17dc3e283b10fba012c1a3879080970034002803b04ba04e403f403784b2166c05b872f078a00dc2ba8498805f17dc03b402d8e3a00bc02e400d800a00b409d800d0b0617dc3ab87c50fe2084c11885f510ce07640fb86e3067e12fc3c882570416004415b86dd0096089c0a7402d82760034002802d000a0ec42c180350bee1ccc40587570f8a1f743f88bb5110e00642fa86570cbe210444a88a104162a7c1f680990dba0144056853b019e07b404a4051800a0da403c88870cbe228432b866f112a078c10f803101de09dc156806107d212c402f83eb02fa0b2c2d8403f8ad6156c052402d8bee1ccc40587570fba00b43c84039800a1ebc3d9870d0e8200b43bd400d801a159a00bc565002d0036002800d0bee1d5c3e287910b060edc25f809b0b4500a63ee89bd0f2212fc45d8be4802f15ac2b980710d5d003604c85f701190016143800d000a096400b802903ee00e40ef8141047d00e602c85f7030500a600b8005001a17d403781f901b5005e01c800d0be617d406e400d807200342fa800503f217cc3e2801701f6036a00bc05b106e018c1da81f90b02088c14480b101b60d2c11b80170cae197c35088a100520564133803f07d60f8401580c114d209d41ff8a1e807f0d2c0fc81130a720f04042402980b620dc0fc81fb00a202fc0b487e101fe2102006c5f500b6160400281fb00a207e4041813b01b215342f9873300c61fc43c883b50b5e036c1a58887002e195c32f865d001a1a8437d86331142182c29c8113084a0f044208907071e25c416482dd0146030c0b482f70a2205b401485dd033e287413f812c802b064c1348410800b035400180d5000a014405581f9069602cc00b828e800b005406a80050be61f74108805b106e1e44442865f114200fc42083a7135a22341f580d10b9a1d5a01fc1f9007d001600a80d50be61f7402d8837000a018c063820b0696032c01580ad082602042128056802b153401c400d84d2005400680e081bb17341a5801701c1036e1a584ad022e150a06cc05b023903562fa803983f202ac01c80b3041e0a52064c04f106d016e06c80d5019202b40f1805a81b317dc06940d58bea034a002c18d0009034e06d8004807f00fc00240cf86a20012010c0210009033638c80048197042400240c982920012063c2bd0009005e00b800480f701ec00240c598360012028c051000902fe20c8004816b2c4c00240b387aa0012058c1af000902be1678004815b16ac00240a98b920012052c6190009001e0038a96813f001c46e409d89f2001204cc15f0009021e267800480eb001c16840738a060012038c47700090156280800480a715e4002404785ae001201ac4d30009008e2be8004803f078c160401b83c607744b5400b82c20012003c483000b002c2fa800b000a001c01a811c800b01c400f80630036001426080fd0541006e00f80630036001401182a100060d2c3c881e90056073c040884104121afc05887dc8047006c00f8063000a0fac1508003095a0d2c3c881e909aa073c1cd8187016a12ec04381bd0a72014c0c8401f80e2001401184c100360a842e683eb0d7e007c20b87dd01e2210200fc3eb0192001c002801f006a) (ReplayFast.packedGroup 3 0x47c0004009808e0004043827d00a601540d880b504a2005a000c00b000a003400780090002009c043834b07820d6c38e854300560204056400f801a17cc0058005001e009c000c009079a00042e6834b010e287c15983db14d1003e00483c102f2076c23282ad0062004c2b681dd072e00fc181400d80022acc005c0d3001300142fb800b10820eac00480010f8a003441b83a50d3e220446486e3001e1e4425f80d6801f03b43e2400d800a17dc3e2800b10820eac004807b001d002e00485f7000a00043e2800b0112096401b859b016e1e440998141022212fc148818b044e1e14064400b800a1f140008015106e)) (q (ReplayFast.packedGroup 2 0x23a003c00b0012001400085f50b06047c007800700220ec41fa8a470b4612fc3be800d04222d843c44011800a1f4c3c3800d05060d1a003c001023e1ebc3bd8007013e02a40a1829f055a00b405980910491003e00280870002015412e803b04160b54217400d83b6000413e8055010e0042005c0091566) (ReplayFast.packedGroup 0 0x400180050016001c04480010bea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401275 : (runProg 6 (evenMask 217) (s2401275,get4 s2401275 0) p2401275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  intro h28 h58 h60 h64 h74 h82 h94 h96 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401275 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4090,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1221 120),Z2356,Z3322⟩,⟨(R u74 (R u65 Z421 65) 74),Z1569,Z2537,Z3645⟩,⟨(R u74 Z696 74),(R u101 Z1889 101),(R u120 Z2790 120),Z3888⟩,⟨Z945,(R u74 Z2156 74),(R u60 (R u57 Z3000 57) 60),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4121,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1254 57),Z2380,Z3386⟩,⟨Z499,Z1597,Z2615,Z3716⟩,⟨Z754,(R u101 Z1936 101),(R u120 Z2841 120),Z3922⟩,⟨(R (R Z992 u18 18) u28 28),Z2222,(R u64 (R u60 Z3069 60) 64),Z4008⟩⟩,⟨⟨⟨Z261,Z4145,Z261,Z261⟩,(R Z1364 u28 28),Z2432,Z3472⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60),Z3780⟩,⟨(R u96 Z801 96),(R u100 Z2048 100),(R (R u120 Z2910 120) u128 128),(R Z3942 u90 90)⟩,⟨(R (R Z1102 u18 18) u30 30),(R u100 Z2254 100),(R u121 Z3144 121),(R Z4028 u90 90)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1469 u30 30),(R Z2484 u128 128),Z3570⟩,⟨Z597,(R Z1788 u36 36),(R u101 Z2729 101),Z3858⟩,⟨(R u82 Z903 82),(R u121 Z2093 121),(R u121 Z2934 121),Z3963⟩,⟨(R u71 Z1169 71),(R u101 Z2311 101),Z3252,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1225 96),Z2366,Z3333⟩,⟨(R u74 Z467 74),(R u96 Z1580 96),(R Z2562 u58 58),Z3665⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),(R u120 Z2794 120),Z3900⟩,⟨Z952,Z2170,(R u57 Z3012 57),Z3991⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R u121 Z1279 121),Z2406,Z3422⟩,⟨Z512,(R u96 (R u94 Z1635 94) 96),Z2627,Z3725⟩,⟨Z771,(R u101 Z1940 101),Z2858,Z3926⟩,⟨(R u82 Z999 82),Z2227,(R u57 Z3112 57),Z4012⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,Z1386,(R u64 Z2447 64),Z3509⟩,⟨Z546,Z1712,(R u120 (R u100 Z2679 100) 120),Z3789⟩,⟨Z806,(R u120 Z2053 120),(R u57 Z2922 57),Z3949⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2262,(R u64 Z3160 64),Z4034⟩⟩,⟨⟨(R u7 Z342 7),(R u96 (R u94 Z1528 94) 96),Z2488,Z3577⟩,⟨Z609,(R u100 Z1847 100),(R u101 Z2742 101),Z3863⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u121 Z2106 121),(R u121 Z2938 121),Z3970⟩,⟨(R u71 Z1175 71),Z2325,(R Z3258 u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4102,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u57 Z1239 57),Z2370,Z3341⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u96 Z1584 96),(R (R Z2567 u18 18) u58 58),Z3699⟩,⟨(R u71 Z739 71),(R u101 (R Z1904 u69 69) 101),Z2806,Z3905⟩,⟨Z961,Z2193,(R u121 Z3036 121),Z3997⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4133,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2412,Z3433⟩,⟨Z523,(R u96 (R u94 Z1644 94) 96),Z2643,Z3752⟩,⟨(R u96 Z787 96),(R u37 (R u7 Z1962 7) 37),(R u120 Z2892 120),Z3930⟩,⟨Z1025,(R u60 Z2235 60),(R u57 Z3123 57),(R Z4018 u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4157,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1391,Z2463,Z3531⟩,⟨(R (R Z570 u10 10) u28 28),(R Z1735 u36 36),(R u120 Z2686 120),Z3823⟩,⟨(R u82 (R u65 Z840 65) 82),(R u120 Z2057 120),(R u57 Z2926 57),Z3953⟩,⟨(R u7 Z1139 7),(R u37 Z2281 37),(R u94 Z3193 94),Z4040⟩⟩,⟨⟨(R u71 Z368 71),(R u96 (R u94 Z1541 94) 96),(R u57 Z2499 57),Z3591⟩,⟨Z644,(R u100 Z1864 100),Z2760,Z3874⟩,⟨Z921,Z2128,(R u121 Z2942 121),Z3974⟩,⟨Z1194,Z2336,(R Z3262 u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4117,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1248 57),Z2376,Z3373⟩,⟨Z493,(R u96 Z1589 96),Z2588,Z3710⟩,⟨(R u71 Z746 71),(R u37 Z1912 37),(R u120 Z2834 120),Z3918⟩,⟨Z969,Z2218,(R u121 Z3040 121),Z4001⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4139,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1341,Z2420,Z3446⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2647,Z3762⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z1988 71) 101),(R (R u120 Z2906 120) u128 128),Z3938⟩,⟨Z1053,(R Z2245 u36 36),(R u121 Z3137 121),(R Z4024 u90 90)⟩⟩,⟨⟨(R u71 Z328 71),(R u96 Z1426 96),Z2472,Z3564⟩,⟨(R u74 Z574 74),Z1755,(R u37 Z2703 37),Z3833⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),(R u121 Z2930 121),Z3959⟩,⟨(R u71 Z1158 71),Z2299,(R u64 Z3220 64),Z4044⟩⟩,⟨⟨Z387,Z1564,(R u121 Z2523 121),Z3620⟩,⟨(R (R Z675 u10 10) u30 30),(R u100 Z1868 100),(R u120 Z2780 120),Z3879⟩,⟨Z928,(R (R Z2142 u10 10) u58 58),(R u121 Z2977 121),Z3980⟩,⟨(R u96 Z1213 96),Z2347,(R u64 (R (R Z3288 u32 32) u56 56) 64),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1222 96),Z2358,Z3324⟩,⟨(R u65 Z424 65),Z1571,Z2541,Z3647⟩,⟨(R u94 (R u74 Z697 74) 94),(R u101 Z1890 101),(R u120 Z2791 120),Z3892⟩,⟨Z947,(R u74 Z2161 74),(R u60 (R u57 Z3001 57) 60),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1274 121),Z2381,Z3388⟩,⟨Z500,Z1598,Z2616,Z3718⟩,⟨Z758,(R u101 Z1937 101),Z2843,Z3923⟩,⟨(R (R Z994 u18 18) u28 28),Z2223,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4009⟩⟩,⟨⟨⟨Z264,Z4146,Z264,Z264⟩,(R Z1365 u28 28),Z2434,Z3477⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),(R u120 Z2674 120),Z3783⟩,⟨Z802,(R u120 (R u100 Z2049 100) 120),(R (R u120 Z2911 120) u128 128),Z3943⟩,⟨(R u94 Z1104 94),Z2256,(R u121 Z3149 121),(R Z4029 u90 90)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1470 u30 30),(R Z2485 u128 128),Z3572⟩,⟨Z599,(R u100 Z1799 100),(R u101 Z2734 101),Z3859⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u121 Z2096 121),(R u121 Z2935 121),Z3964⟩,⟨(R u71 Z1171 71),(R u101 Z2313 101),Z3253,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 (R u96 Z1226 96) 120),Z2367,Z3335⟩,⟨(R u74 Z470 74),(R u96 Z1581 96),(R (R Z2563 u18 18) u58 58),Z3666⟩,⟨(R u7 Z722 7),(R u101 Z1896 101),(R u120 Z2795 120),Z3902⟩,⟨Z954,Z2174,(R u57 Z3013 57),Z3992⟩⟩,⟨⟨⟨Z152,Z4130,Z152,Z152⟩,(R Z1282 u90 90),Z2408,Z3427⟩,⟨Z515,(R u96 Z1638 96),Z2639,Z3729⟩,⟨Z776,(R u101 Z1941 101),(R u120 Z2886 120),Z3927⟩,⟨(R u82 Z1000 82),(R u60 Z2229 60),(R u57 Z3116 57),Z4015⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,Z1388,(R u64 Z2454 64),Z3512⟩,⟨Z555,Z1730,(R u120 Z2680 120),Z3792⟩,⟨Z811,(R u120 (R u100 Z2054 100) 120),(R u57 Z2923 57),Z3950⟩,⟨(R u82 Z1121 82),(R u100 Z2264 100),(R u64 Z3161 64),Z4036⟩⟩,⟨⟨(R u71 Z365 71),(R u96 (R u94 Z1529 94) 96),(R u57 Z2490 57),Z3578⟩,⟨(R Z621 u5 5),(R u100 Z1849 100),Z2748,Z3864⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u121 Z2109 121),(R u121 Z2939 121),Z3971⟩,⟨Z1177,Z2329,(R Z3259 u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),Z2371,Z3351⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R u96 Z1585 96),(R u82 Z2577 82),Z3701⟩,⟨(R u71 Z740 71),Z1905,(R Z2829 u56 56),Z3906⟩,⟨Z964,Z2194,(R u121 Z3037 121),Z3998⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4134,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2414,Z3437⟩,⟨Z525,(R u96 (R u94 Z1646 94) 96),Z2644,Z3753⟩,⟨(R u96 Z790 96),(R u37 (R u7 Z1971 7) 37),(R u120 Z2895 120),Z3935⟩,⟨Z1028,Z2236,(R u57 Z3124 57),(R Z4020 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4160,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1392,Z2465,Z3550⟩,⟨(R Z571 u28 28),(R u100 Z1749 100),(R u100 Z2689 100),Z3824⟩,⟨(R u82 (R u65 Z843 65) 82),Z2064,(R u57 Z2927 57),Z3954⟩,⟨(R u7 Z1146 7),(R u37 Z2285 37),(R u94 Z3204 94),Z4041⟩⟩,⟨⟨(R u71 Z369 71),(R u96 (R u94 Z1542 94) 96),(R u57 Z2503 57),Z3608⟩,⟨(R Z646 u69 69),(R u100 Z1865 100),Z2771,Z3875⟩,⟨Z922,(R Z2138 u58 58),(R u121 Z2943 121),Z3975⟩,⟨(R (R Z1206 u32 32) u56 56),Z2341,(R u64 (R u60 Z3265 60) 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1250 57),Z2377,Z3382⟩,⟨Z494,Z1590,Z2594,Z3712⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),(R u120 Z2836 120),Z3919⟩,⟨Z970,Z2219,(R u121 Z3041 121),Z4004⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4140,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1358,Z2424,Z3449⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),(R u60 Z2649 60),Z3763⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),(R (R u120 Z2907 120) u128 128),Z3939⟩,⟨(R Z1070 u69 69),Z2250,(R u121 Z3138 121),(R Z4025 u90 90)⟩⟩,⟨⟨(R u71 Z330 71),Z1428,Z2479,Z3566⟩,⟨(R u74 Z576 74),(R Z1763 u66 66),(R u37 Z2710 37),Z3835⟩,⟨(R u65 Z851 65),(R u57 Z2076 57),(R u121 Z2931 121),Z3960⟩,⟨(R u71 Z1163 71),(R u101 Z2304 101),Z3231,Z4045⟩⟩,⟨⟨(R u1 Z398 1),Z1565,(R u121 Z2525 121),Z3632⟩,⟨(R (R Z678 u10 10) u30 30),(R u100 Z1869 100),(R u120 Z2781 120),Z3880⟩,⟨Z932,(R (R Z2143 u10 10) u58 58),(R u121 Z2978 121),(R Z3981 u90 90)⟩,⟨(R u120 Z1215 120),Z2348,Z3317,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 (R u96 Z1223 96) 120),Z2359,Z3328⟩,⟨(R u65 Z427 65),Z1572,Z2544,Z3651⟩,⟨Z705,(R u101 Z1891 101),(R u120 Z2792 120),Z3896⟩,⟨Z948,(R u74 Z2162 74),(R u60 (R u57 Z3002 57) 60),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4123,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1276 121),Z2382,Z3390⟩,⟨Z503,(R u96 (R u94 Z1633 94) 96),Z2618,Z3722⟩,⟨Z759,(R u101 Z1938 101),Z2847,Z3924⟩,⟨(R (R Z996 u18 18) u28 28),Z2224,Z3105,Z4010⟩⟩,⟨⟨⟨Z267,Z4147,Z267,Z267⟩,(R Z1366 u28 28),Z2435,Z3483⟩,⟨Z543,(R u101 (R u65 Z1703 65) 101),(R u100 Z2676 100),Z3784⟩,⟨(R u96 Z803 96),(R u120 Z2051 120),(R u57 Z2920 57),Z3944⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u100 Z2258 100),(R u121 Z3150 121),(R Z4032 u90 90)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1475 94),(R Z2486 u128 128),Z3574⟩,⟨Z602,Z1817,(R u101 Z2736 101),Z3861⟩,⟨(R u82 (R Z913 u66 66) 82),(R u121 Z2100 121),(R u121 Z2936 121),Z3967⟩,⟨(R u71 Z1172 71),(R u101 Z2316 101),Z3255,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1227 120),Z2368,Z3337⟩,⟨(R u74 Z473 74),(R u96 Z1582 96),(R (R Z2565 u18 18) u58 58),Z3668⟩,⟨(R u7 Z725 7),(R u101 Z1898 101),Z2796,(R Z3903 u90 90)⟩,⟨Z956,Z2179,(R u57 Z3014 57),Z3993⟩⟩,⟨⟨⟨Z155,Z4131,Z155,Z155⟩,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2409,Z3430⟩,⟨Z519,(R u96 Z1640 96),Z2641,Z3733⟩,⟨(R Z782 u32 32),Z1957,(R u120 Z2888 120),Z3928⟩,⟨Z1005,Z2230,(R u57 Z3117 57),Z4016⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4153,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1389,Z2457,Z3515⟩,⟨(R (R Z567 u10 10) u28 28),Z1732,(R u100 Z2683 100),Z3816⟩,⟨(R u1 Z823 1),(R u100 Z2055 100),(R u57 Z2924 57),Z3951⟩,⟨Z1129,(R u100 Z2267 100),(R u64 Z3172 64),Z4037⟩⟩,⟨⟨(R u71 Z366 71),(R u96 (R u94 Z1530 94) 96),(R u57 Z2493 57),Z3579⟩,⟨(R Z625 u5 5),(R u100 Z1850 100),Z2753,Z3866⟩,⟨Z917,Z2117,(R u121 Z2940 121),Z3972⟩,⟨Z1182,Z2330,(R Z3260 u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4115,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1244 57),Z2372,Z3352⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u96 Z1586 96),(R u82 Z2580 82),Z3707⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),(R Z2830 u56 56),Z3908⟩,⟨Z966,Z2195,(R u121 Z3038 121),(R Z3999 u90 90)⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2415,Z3439⟩,⟨Z526,(R u96 Z1649 96),Z2645,Z3754⟩,⟨Z791,(R u37 (R u7 Z1973 7) 37),(R u120 Z2897 120),Z3936⟩,⟨Z1032,(R u60 Z2239 60),(R u121 Z3132 121),(R Z4021 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4161,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1393,Z2468,Z3551⟩,⟨(R (R Z572 u10 10) u28 28),(R u100 Z1750 100),(R u120 (R u100 Z2692 100) 120),Z3825⟩,⟨(R u82 (R u65 Z845 65) 82),(R u57 Z2067 57),(R u57 Z2928 57),Z3955⟩,⟨(R u7 Z1148 7),(R u37 Z2291 37),(R Z3205 u128 128),Z4042⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1551 u90 90) 94),(R u121 Z2516 121),Z3610⟩,⟨(R Z647 u69 69),(R u100 Z1866 100),Z2772,Z3876⟩,⟨Z924,(R (R Z2140 u10 10) u58 58),(R u121 Z2944 121),Z3978⟩,⟨(R u96 Z1210 96),Z2342,(R u64 (R u60 Z3270 60) 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4119,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1251 57),Z2378,Z3384⟩,⟨Z496,Z1592,Z2598,Z3713⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),(R u120 Z2837 120),Z3920⟩,⟨Z980,Z2220,(R Z3050 u124 124),Z4006⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4141,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1362 u28 28),Z2427,Z3456⟩,⟨Z535,(R u37 (R u1 Z1677 1) 37),Z2651,Z3775⟩,⟨(R u96 Z798 96),(R u101 (R u71 Z1999 71) 101),(R u120 Z2908 120),Z3940⟩,⟨(R Z1072 u69 69),(R u100 Z2251 100),(R u121 Z3142 121),(R Z4026 u90 90)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1437 96),(R Z2482 u128 128),Z3568⟩,⟨Z577,Z1765,(R u37 Z2716 37),Z3841⟩,⟨(R u82 Z891 82),(R u57 Z2080 57),(R u121 Z2932 121),Z3961⟩,⟨(R u71 Z1165 71),(R u101 Z2307 101),Z3237,Z4048⟩⟩,⟨⟨(R Z410 u10 10),Z1566,(R u121 Z2529 121),Z3633⟩,⟨(R u94 (R u74 Z690 74) 94),(R u100 Z1870 100),(R u120 Z2783 120),Z3881⟩,⟨Z935,(R u74 Z2150 74),(R u121 Z2980 121),Z3982⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2349,Z3319,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1224 120),Z2361,Z3331⟩,⟨(R u65 Z430 65),(R Z1577 u32 32),Z2553,Z3663⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),(R u120 Z2793 120),Z3898⟩,⟨Z950,Z2164,(R u60 (R u57 Z3003 57) 60),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4128,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1277 121),Z2404,Z3408⟩,⟨Z509,(R u96 (R u94 Z1634 94) 96),Z2619,Z3724⟩,⟨Z769,(R u101 Z1939 101),Z2850,Z3925⟩,⟨(R u82 Z997 82),(R u60 Z2226 60),(R u57 Z3106 57),Z4011⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4148,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1384,Z2439,Z3501⟩,⟨Z545,(R u101 (R u65 Z1704 65) 101),Z2677,Z3786⟩,⟨(R u96 Z804 96),Z2052,(R u57 Z2921 57),Z3947⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u100 Z2260 100),Z3158,(R Z4033 u90 90)⟩⟩,⟨⟨(R u7 Z341 7),Z1499,(R Z2487 u128 128),Z3575⟩,⟨Z605,(R u100 Z1845 100),(R u101 Z2738 101),Z3862⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u121 Z2102 121),(R u121 Z2937 121),Z3969⟩,⟨(R u71 Z1174 71),(R u101 Z2317 101),Z3257,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 (R u96 Z1228 96) 120),Z2369,Z3339⟩,⟨(R u74 Z479 74),(R u96 Z1583 96),(R (R Z2566 u18 18) u58 58),Z3670⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),Z2804,(R Z3904 u90 90)⟩,⟨Z958,Z2191,(R u57 Z3015 57),Z3994⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2411,Z3432⟩,⟨Z522,(R u96 (R u94 Z1643 94) 96),Z2642,Z3746⟩,⟨(R Z783 u32 32),Z1958,(R u120 Z2889 120),Z3929⟩,⟨Z1021,(R u60 Z2233 60),(R u57 Z3118 57),(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4156,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1390,Z2462,Z3524⟩,⟨(R (R Z569 u10 10) u28 28),(R Z1734 u36 36),(R u120 (R u100 Z2685 100) 120),Z3821⟩,⟨(R Z833 u18 18),(R u120 (R u100 Z2056 100) 120),(R u57 Z2925 57),Z3952⟩,⟨(R u7 Z1137 7),(R u37 Z2278 37),(R (R Z3183 u30 30) u58 58),Z4039⟩⟩,⟨⟨(R u71 Z367 71),(R u96 (R u94 Z1540 94) 96),(R u57 Z2497 57),Z3589⟩,⟨Z632,(R u100 Z1854 100),Z2758,Z3868⟩,⟨Z919,Z2119,(R u121 Z2941 121),Z3973⟩,⟨Z1183,Z2335,(R Z3261 u128 128),Z4060⟩⟩⟩,⟨⟨⟨⟨Z88,Z4116,Z88,Z88⟩,(R u57 Z1245 57),Z2374,Z3353⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u96 Z1588 96),(R u82 Z2586 82),Z3708⟩,⟨(R u71 Z745 71),(R u37 Z1911 37),(R u120 Z2833 120),Z3914⟩,⟨Z967,Z2217,(R u121 Z3039 121),Z4000⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4138,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2418,Z3443⟩,⟨Z529,(R (R u96 Z1657 96) u128 128),Z2646,Z3756⟩,⟨(R u96 Z794 96),(R u37 (R u7 Z1974 7) 37),(R u120 Z2898 120),Z3937⟩,⟨(R Z1046 u5 5),(R u60 Z2242 60),(R u121 Z3136 121),(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4167,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u96 Z1425 96),Z2470,Z3563⟩,⟨(R u74 Z573 74),(R u100 Z1752 100),Z2700,Z3830⟩,⟨(R u82 (R u65 Z847 65) 82),(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58),Z3958⟩,⟨(R u7 Z1149 7),(R u37 Z2294 37),Z3211,Z4043⟩⟩,⟨⟨Z386,Z1553,(R u121 Z2519 121),Z3613⟩,⟨Z652,(R u100 Z1867 100),(R Z2777 u56 56),Z3877⟩,⟨Z926,(R (R Z2141 u10 10) u58 58),(R u121 Z2945 121),Z3979⟩,⟨(R u120 Z1212 120),Z2346,(R u64 (R u60 Z3276 60) 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4120,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1253 57),Z2379,Z3385⟩,⟨Z497,Z1594,Z2604,Z3715⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),(R u120 Z2839 120),Z3921⟩,⟨(R (R Z991 u18 18) u28 28),Z2221,(R u64 (R u60 Z3057 60) 64),Z4007⟩⟩,⟨⟨⟨Z247,Z4142,Z247,Z247⟩,(R Z1363 u28 28),Z2430,Z3469⟩,⟨Z538,(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60),Z3776⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2909 120) u128 128),Z3941⟩,⟨Z1076,Z2253,(R u121 Z3143 121),(R Z4027 u90 90)⟩⟩,⟨⟨Z334,(R (R Z1444 u90 90) u124 124),Z2483,Z3569⟩,⟨(R u74 Z587 74),(R Z1787 u36 36),(R u37 Z2719 37),Z3854⟩,⟨(R u82 Z894 82),Z2086,(R u121 Z2933 121),(R Z3962 u90 90)⟩,⟨(R u71 Z1167 71),(R u101 Z2310 101),Z3251,Z4049⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1568,(R u121 Z2532 121),Z3644⟩,⟨(R u94 (R u74 Z695 74) 94),(R u37 (R Z1888 u5 5) 37),Z2784,Z3883⟩,⟨Z940,Z2154,Z2999,Z3983⟩,⟨(R u96 Z1219 96),Z2353,Z3321,Z4089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401275 ok2401275)
