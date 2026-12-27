import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2483656 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125357748158536) (lf 286725) (lf 286725)) (lf 127555161342088) (lf 123709085524113) (lf 1693418338057388088)) (node (lf 11879456905) (lf 12148170899) (lf 1827035) (lf 3408153)) (node (lf 7895918115861830975622) (lf 33539064504365) (lf 1892455) (lf 3457381)) (node (lf 123705863954585) (lf 112713432342661) (lf 1080994217999302828) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 90671650296583557193433100) (lf 1531272257522516036) (lf 140204578693311)) (node (lf 29139004465171) (lf 103366241058964) (lf 1826911) (lf 3424565)) (node (lf 972865490711134356) (lf 103916399665309) (lf 7047274597) (lf 3391859)) (node (lf 15235113123) (lf 1646665) (lf 132507192107241) (lf 116560312827956))) (node (node (lf 1368199) (lf 12819243183) (lf 9076770979996205891734) (lf 1024065)) (node (lf 86321931657349) (lf 1107986125593821334) (lf 15101321377) (lf 3522881)) (node (lf 1286173) (lf 140200551833775) (lf 1925227) (lf 11543830572)) (node (lf 12148121765) (lf 1794253) (lf 1007667) (lf 12214829110))) (node (node (lf 95117487743109) (lf 16174686381) (lf 5973286937) (lf 3178761)) (node (lf 30238650343447) (lf 94905178115550791936065562) (lf 8634112179769926238370) (lf 3539285)) (node (lf 14966595743) (lf 581699) (lf 59930565189677) (lf 15301927012)) (node (lf 15503515811) (lf 1679501) (lf 2023543) (lf 15435874368)))) (node (node (node (node (lf 1335429) (lf 14228774996) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 5839167571) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 12550824099) (lf 14967070875) (lf 3195163)) (node (lf 84628054252200188107210772) (lf 68723570860061) (lf 108203214782563847118798918) (lf 3408231)) (node (lf 123705863905425) (lf 125908377247941) (lf 140203907735787) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 15301836900) (lf 10000375941) (lf 10000375941)) (lf 130304812884133) (lf 14295802005) (lf 1148555360443678910)) (node (lf 46731190542357) (lf 93694038668630720082395158) (lf 140202833862875) (lf 3359031)) (node (lf 32437673631771) (lf 103916332482716) (lf 7584161893) (lf 3375481)) (node (lf 55528357404707) (lf 57729259970569) (lf 132507057856689) (lf 12080611380))) (node (node (lf 40133852274697) (lf 16040452267) (lf 48934106603593) (lf 794689)) (node (lf 117108257235077) (lf 31339772813337) (lf 1013431976446263456) (lf 3457353)) (node (lf 10537361549) (lf 1144019321196298398) (lf 8255299691) (lf 12483354682)) (node (lf 15369412773) (lf 1925315) (lf 13651140118577370775602) (lf 109963645616186))) (node (node (lf 918828892453707908) (lf 3691421747) (lf 123709622509769) (lf 3326217)) (node (lf 47832447049751) (lf 105015911211163) (lf 59930430971973) (lf 3490135)) (node (lf 12819095703) (lf 1630403) (lf 68726792429645) (lf 98966247473176)) (node (lf 8486322024707295297670) (lf 778319) (lf 974903) (lf 13422362691)))) (node (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 5839151123) (lf 17114816731)) (node (lf 10403094675) (lf 11363464596172608782356) (lf 14698586269) (lf 3178789)) (node (lf 88520954929301) (lf 35738221912093) (lf 131407143297191) (lf 3162479)) (node (lf 6644129827) (lf 8412670172895966150788) (lf 140203907735727) (lf 123156845821996))) (node (node (node (lf 13221666949) (lf 139654083887216) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486540) (lf 103367511432038939215151174) (lf 9408965512754617893054)) (node (lf 46732801187861) (lf 93696104730989123407757334) (lf 140202833862815) (lf 3522871)) (node (lf 87421711769747) (lf 35738356211743) (lf 132506789404873) (lf 3506553)) (node (lf 55528357404677) (lf 128106595147913) (lf 1085498367919390896) (lf 109963377180726))) (node (node (lf 13490004101) (lf 1450033) (lf 5973401673) (lf 3227907)) (node (lf 117110136348821) (lf 3825655833) (lf 7181492323) (lf 3178833)) (node (lf 6936696433977169445004) (lf 4362592313) (lf 16846266603) (lf 1597575)) (node (lf 125906229436549) (lf 5167947789) (lf 2023603) (lf 1597504))) (node (node (lf 1433759) (lf 3959873587) (lf 123709622493337) (lf 3244303)) (node (lf 118207768879251) (lf 9224227824150619963546) (lf 13134568224772871192612) (lf 3244383)) (node (lf 1318945) (lf 46734412161093) (lf 132507057873125) (lf 117657945423896)) (node (lf 11879637129) (lf 1827023) (lf 17114783975) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 1053944579064430763) (lf 14430134419) (lf 8389615725)) (node (lf 1220629) (lf 103366241173668) (lf 14295867549) (lf 3326247)) (node (lf 119307280507017) (lf 68723570810925) (lf 9076843046387410583718) (lf 3309935)) (node (lf 15235063971) (lf 127008023060679) (lf 8855513644349823500462) (lf 12080119860))) (node (node (lf 319495) (lf 3288719399) (lf 122610110881943) (lf 1040449)) (node (lf 117108257235091) (lf 105015642742935) (lf 9371950412022486253726) (lf 3350935)) (node (lf 120409073901723) (lf 105015911309471) (lf 16175145189) (lf 3391869)) (node (lf 12148056227) (lf 8560262142083443769480) (lf 974931) (lf 123157516910646))) (node (node (lf 7379382255801213173892) (lf 11879702701) (lf 5973385289) (lf 3350935)) (node (lf 7822230218758660702340) (lf 4362543129) (lf 15369789603) (lf 3391829)) (node (lf 6375596055) (lf 4362543153) (lf 16846250155) (lf 14228185172)) (node (lf 56628540137507) (lf 1679557) (lf 1859795) (lf 14227767360))) (node (node (lf 3288473609) (lf 3959840787) (lf 977398781112287384) (lf 3211543)) (node (lf 100615985488019) (lf 35738222026805) (lf 1062977070778040484) (lf 3514795)) (node (lf 35736342732825) (lf 55530236715013) (lf 132507057823917) (lf 131951596797976)) (node (lf 96768164659336) (lf 132505178579145) (lf 16577781943) (lf 17047249022))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131954818023496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127555161325704) (lf 132505178546321) (lf 2056315)) (node (lf 14026940553) (lf 12550856883) (lf 1794259) (lf 3424537)) (node (lf 7896026205551489900678) (lf 33539064504349) (lf 57731273482311) (lf 3506533)) (node (lf 88521223381137) (lf 125908377215173) (lf 1957999) (lf 102265050841116))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307651620) (lf 1531272257522515988) (lf 140204310388927)) (node (lf 46731190509587) (lf 1499191) (lf 52232909938719) (lf 3473717)) (node (lf 972861642219094152) (lf 103916399599773) (lf 57731273498697) (lf 3506547)) (node (lf 8338730055520019054755) (lf 57729259987013) (lf 132507192107217) (lf 117659824472116))) (node (node (lf 1630343) (lf 16040468655) (lf 9076798002144061472918) (lf 8389402689)) (node (lf 99516339658901) (lf 1107989974220062870) (lf 15101272273) (lf 3547567)) (node (lf 10478020867438799962132) (lf 140200551833759) (lf 7449976939) (lf 12080701492)) (node (lf 11611185285) (lf 1925325) (lf 811091) (lf 139650191573046))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 123709622509781) (lf 3211529)) (node (lf 47830836387863) (lf 105016045559987) (lf 1876069) (lf 3359063)) (node (lf 10671579287) (lf 680003) (lf 68726792478765) (lf 1015815)) (node (lf 12282355879) (lf 15906480269) (lf 1040503) (lf 16107044928)))) (node (node (node (node (lf 1597573) (lf 1015887) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 6107603027) (lf 8255266875)) (node (lf 1204243) (lf 12550824083) (lf 14698569883) (lf 3277083)) (node (lf 84628054252196339615170568) (lf 35738221977645) (lf 108203214782563847118798886) (lf 3457383)) (node (lf 1335331) (lf 125908377182341) (lf 132507192090799) (lf 102266124582956))) (node (node (node (lf 11074117765) (lf 15436054630) (lf 11074117765) (lf 11074117765)) (lf 130303739076749) (lf 972894631594852500) (lf 1148555360443547838)) (node (lf 46730922074117) (lf 93696104730989123407855654) (lf 123710025195679) (lf 3408183)) (node (lf 32437539397651) (lf 103915929829532) (lf 7047258185) (lf 3408249)) (node (lf 55528894275619) (lf 99135754527527676485877828) (lf 132507057660081) (lf 139650057355316))) (node (node (lf 9739988966106397196292) (lf 12819226791) (lf 5973401685) (lf 7584096321)) (node (lf 117110136316053) (lf 3825655861) (lf 1859683) (lf 3490121)) (node (lf 12684861595) (lf 1144019321196232862) (lf 7449960491) (lf 524295)) (node (lf 15369281669) (lf 1925339) (lf 2056439) (lf 12483264570))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 123709622509721) (lf 3244301)) (node (lf 84023517438318590189256710) (lf 7010609527555859234970) (lf 13134568226422340206660) (lf 3539287)) (node (lf 14966579351) (lf 1728707) (lf 68726792429613) (lf 100065759117336)) (node (lf 11879637157) (lf 909391) (lf 7986798679) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 14430150867) (lf 17114816699)) (node (lf 10403111059) (lf 11363446580124630417428) (lf 15101239501) (lf 3211559)) (node (lf 84122774184073) (lf 68723839311917) (lf 9076870068535266394310) (lf 3211631)) (node (lf 11208532131) (lf 1630279) (lf 140203773485287) (lf 11543740460))) (node (node (node (lf 13221798021) (lf 17046683772) (lf 13221798021) (lf 13221798021)) (lf 8707709974640019669132) (lf 103367511432038939215151126) (lf 1040509)) (node (lf 46732801122309) (lf 105015642841255) (lf 140202699612375) (lf 3359035)) (node (lf 102815008792731) (lf 69823350956087) (lf 16175145191) (lf 3539321)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 1085498367650955440) (lf 13893025846))) (node (node (lf 10268844169) (lf 35737416622125) (lf 48934106505241) (lf 3252619)) (node (lf 117110136283269) (lf 35737953542169) (lf 6913024035) (lf 3211601)) (node (lf 1302559) (lf 4362592289) (lf 15906726059) (lf 13422362631)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 2056419) (lf 13422362688))) (node (node (lf 927837191354318982) (lf 3691405347) (lf 119311307448473) (lf 3260687)) (node (lf 100615985504407) (lf 9224218816401005428890) (lf 130307497681093) (lf 3277151)) (node (lf 18144022470681) (lf 55530505183301) (lf 132507057873069) (lf 123155503644696)) (node (lf 15637733513) (lf 1958095) (lf 17114783959) (lf 15302418532)))) (node (node (node (node (lf 872488965) (lf 131955757547606) (lf 872488965) (lf 872488965)) (lf 1053944579064422562) (lf 8043744303020015894674) (lf 1711436586065690684)) (node (lf 15944596496403) (lf 103366241173652) (lf 123159933780124) (lf 3522861)) (node (lf 88520954912905) (lf 68723570810909) (lf 9076870068535266164902) (lf 3342703)) (node (lf 11476983971) (lf 7896134315035445444742) (lf 9372022478413690945710) (lf 13087703092))) (node (node (lf 581639) (lf 7449485359) (lf 9076798002144061571270) (lf 8523620417)) (node (lf 99516339626131) (lf 855784546461073558) (lf 1843297) (lf 3375425)) (node (lf 981871590655615122) (lf 140200551866551) (lf 15638241481) (lf 3416479)) (node (lf 15369281699) (lf 8560262142083443753096) (lf 974899) (lf 125356540198966))) (node (node (lf 1155085) (lf 132503030849709) (lf 48933972287513) (lf 3449251)) (node (lf 1237015) (lf 1531963) (lf 15772475619) (lf 3424597)) (node (lf 6375858207) (lf 96716463925156082222497824) (lf 9224444023324234498218) (lf 14362001415)) (node (lf 56628540203047) (lf 15906480325) (lf 1859763) (lf 14362001472))) (node (node (lf 5435957257) (lf 12282405043) (lf 1794139) (lf 3227927)) (node (lf 118209782145171) (lf 35738222026797) (lf 8707908163813707907236) (lf 3375461)) (node (lf 35736342700049) (lf 55531042086981) (lf 132507057627309) (lf 10201563160)) (node (lf 127555161342116) (lf 132506252353741) (lf 16577650871) (lf 116561655005256))))) (node (node (node (node (node (lf 1106053) (lf 13422788680) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 132506252353681) (lf 8389615723)) (node (lf 11879587985) (lf 12282388643) (lf 2056411) (lf 3490073)) (node (lf 7896026205551422750854) (lf 68723570860085) (lf 57731273252903) (lf 3539301)) (node (lf 123705863938201) (lf 117111478853765) (lf 110621361578709332567638062) (lf 10469507100))) (node (node (node (lf 11074084997) (lf 15033401440) (lf 11074084997) (lf 11074084997)) (lf 90673421238059478307602444) (lf 12544182333624451366932) (lf 140203773386943)) (node (lf 46732801122323) (lf 31339772698647) (lf 105784551419033653416149022) (lf 3506485)) (node (lf 972865490711134344) (lf 103915996946589) (lf 7584161895) (lf 3539315)) (node (lf 1351717) (lf 40136939708425) (lf 132507192107185) (lf 125356405981236))) (node (node (lf 1122313) (lf 11745452199) (lf 9076798001593970114710) (lf 925793)) (node (lf 117108525703317) (lf 9076653868811560468630) (lf 15101272225) (lf 3227975)) (node (lf 10478020867438799912972) (lf 860289795624386718) (lf 7315742763) (lf 12214255623)) (node (lf 15369347237) (lf 1794255) (lf 811059) (lf 12482773050))) (node (node (lf 95118293049477) (lf 16174686353) (lf 119311441764553) (lf 3227913)) (node (lf 47832447000599) (lf 138001528627387) (lf 59930162520101) (lf 3408215)) (node (lf 12819095707) (lf 811075) (lf 62129722662957) (lf 1106044)) (node (lf 15503581351) (lf 663631) (lf 974951) (lf 1015872)))) (node (node (node (node (lf 1204359) (lf 1695868) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 5704933395) (lf 8255135803)) (node (lf 1543675923) (lf 1482805) (lf 15101288661) (lf 3391773)) (node (lf 84628054252200188107210760) (lf 35738221977629) (lf 108203214755541699262988326) (lf 3506535)) (node (lf 2617548835) (lf 7822338331541218279556) (lf 140203907735783) (lf 11543248940))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 6936768500368374268044) (lf 1761367) (lf 1148555359906676926)) (node (lf 46732801155093) (lf 93696104730989123407855638) (lf 140202833862871) (lf 3473719)) (node (lf 10404224882845128286226) (lf 1564735) (lf 132506789404901) (lf 3449251)) (node (lf 29140078338053) (lf 99135754527523827993837576) (lf 1085498367919587536) (lf 12214337590))) (node (node (lf 9731907717) (lf 16040452263) (lf 48934106603545) (lf 3162371)) (node (lf 99516339626117) (lf 35737953558553) (lf 6913040483) (lf 3195211)) (node (lf 10537312397) (lf 1144019320927797406) (lf 16040960235) (lf 1105984)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 2023651) (lf 139650460008506))) (node (node (lf 1302673) (lf 3557187619) (lf 119311441666201) (lf 3162383)) (node (lf 84023517546408279781031942) (lf 9224227824150620029098) (lf 13134568226422340206628) (lf 3490139)) (node (lf 14966841503) (lf 1859779) (lf 59930162339885) (lf 10201071640)) (node (lf 11208532105) (lf 1712335) (lf 7986798647) (lf 14228676692)))) (node (node (node (node (lf 1597603) (lf 14228095060) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 14295916691) (lf 16846250171)) (node (lf 14161240211) (lf 11363464594523139899412) (lf 15101239453) (lf 3227943)) (node (lf 119307280507029) (lf 68723839311901) (lf 9076870068535266394278) (lf 3244399)) (node (lf 11476967587) (lf 56630687899719) (lf 131407411994799) (lf 100067638165556))) (node (node (lf 73735) (lf 8707709976289488437388) (lf 103367511405016791359471638) (lf 8523849825)) (node (lf 86321931657363) (lf 105015642841239) (lf 140202699579551) (lf 3391803)) (node (lf 102814874558611) (lf 96114251527134608856825886) (lf 15638257865) (lf 3187075)) (node (lf 10773348923200854310916) (lf 8560226109437932765320) (lf 1085497268139327664) (lf 116560447045686))) (node (node (lf 13490069641) (lf 35737416605713) (lf 5973401625) (lf 3260675)) (node (lf 6641530511650192507012) (lf 4362543157) (lf 15504023779) (lf 3342673)) (node (lf 2080595991) (lf 4362575929) (lf 16040943787) (lf 13422878792)) (node (lf 1368103) (lf 1712333) (lf 2056403) (lf 647232))) (node (node (lf 1187857) (lf 3691405331) (lf 123709622395033) (lf 3293455)) (node (lf 118208171548823) (lf 9224227823600260169882) (lf 125909316706469) (lf 3318163)) (node (lf 35736342749209) (lf 55531042054213) (lf 130307900350637) (lf 125354526933016)) (node (lf 11879620745) (lf 1712209) (lf 17114783927) (lf 1015875)))) (node (node (node (node (lf 1409359877) (lf 14362312790) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 1744981) (lf 2089087)) (node (lf 29138736029715) (lf 99517749035156) (lf 119860996178076) (lf 3375413)) (node (lf 119307280490633) (lf 68723570745373) (lf 9076870067985174806694) (lf 3482023)) (node (lf 12013854883) (lf 8486430125394151096454) (lf 1974385) (lf 109963242962996))) (node (node (lf 1122439) (lf 7449468967) (lf 8191327264458147414166) (lf 1024113)) (node (lf 117108525670547) (lf 1107989974220161190) (lf 15101321433) (lf 3408193)) (node (lf 981886983952629915) (lf 140200551866543) (lf 16175145161) (lf 3441021)) (node (lf 99517413499043) (lf 12175328519692063703106) (lf 1007715) (lf 126456051843126))) (node (node (lf 9887797121270329483268) (lf 16174686383) (lf 5973385241) (lf 3514795)) (node (lf 30238247673875) (lf 94902964506261946789871642) (lf 15504007331) (lf 3473749)) (node (lf 10805829783) (lf 1597507) (lf 1941613) (lf 14362402902)) (node (lf 10846928735012479320070) (lf 13758931085) (lf 1728691) (lf 15033172032))) (node (node (lf 5436088337) (lf 12550840499) (lf 6376087579) (lf 3277079)) (node (lf 118209782210711) (lf 35738222026781) (lf 1044961022799544484) (lf 3391845)) (node (lf 88521357631641) (lf 55531042021381) (lf 1080994218402152620) (lf 139648178307096)) (node (lf 1044931881714614408) (lf 123709085556881) (lf 974953) (lf 117661166649416))))) (node (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 1728595) (lf 8389615707)) (node (lf 14027071633) (lf 12282388627) (lf 1794203) (lf 3522841)) (node (lf 1253401) (lf 68723570860077) (lf 56631493189671) (lf 3359079)) (node (lf 123705863938193) (lf 125907571875973) (lf 132507192090855) (lf 10469998620))) (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 103915728511141) (lf 1531272257522401300) (lf 1148555360443678942)) (node (lf 29139004497941) (lf 30239992635415) (lf 105785658228184424664121374) (lf 3522869)) (node (lf 972865490711117960) (lf 103916332548252) (lf 7047274569) (lf 3252619)) (node (lf 29140078338083) (lf 57729259986953) (lf 132507057856721) (lf 131953475846196))) (node (node (lf 40133852209157) (lf 12819226795) (lf 1777753) (lf 925761)) (node (lf 99516071190661) (lf 35737953558581) (lf 15101206689) (lf 3408201)) (node (lf 10537361557) (lf 1144019321196298414) (lf 7449960547) (lf 12214919222)) (node (lf 12148056197) (lf 1794243) (lf 679987) (lf 13087752250))) (node (node (lf 112711552966797) (lf 1466419) (lf 119311441764505) (lf 3293449)) (node (lf 47832446984211) (lf 105015911276699) (lf 55531981545509) (lf 3473751)) (node (lf 14966579355) (lf 1614019) (lf 68727060930605) (lf 17046757502)) (node (lf 15503646887) (lf 647239) (lf 974935) (lf 17046683712)))) (node (node (node (node (lf 1335431) (lf 117661971955796) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 6107619411) (lf 17114816747)) (node (lf 1812127763) (lf 11363464596172608782372) (lf 15101288605) (lf 3522845)) (node (lf 84628054252200188107194376) (lf 68723839311925) (lf 108203214782563297027211302) (lf 3539303)) (node (lf 2886000675) (lf 8412634141899923931268) (lf 132507192058031) (lf 13087637548))) (node (node (node (lf 11074183301) (lf 16107143280) (lf 11074183301) (lf 11074183301)) (lf 8707655931444491223180) (lf 52232641470487) (lf 1148553160883421374)) (node (lf 46731190509573) (lf 93696104703966975552176150) (lf 123710025162911) (lf 3506487)) (node (lf 10404368998033204142098) (lf 35738356244535) (lf 15638257893) (lf 3473785)) (node (lf 55528894341157) (lf 99135754527527676485877768) (lf 1085498367919587504) (lf 13087719478))) (node (node (lf 10268778629) (lf 16040583343) (lf 6510288983) (lf 3195139)) (node (lf 117108525670533) (lf 4362543159) (lf 6778806307) (lf 3244363)) (node (lf 12684861589) (lf 4362592317) (lf 15906726115) (lf 1105987)) (node (lf 125906229502117) (lf 1679437) (lf 2023635) (lf 548928))) (node (node (lf 1433745) (lf 3557187603) (lf 123709622493385) (lf 3211535)) (node (lf 100615582834835) (lf 9224227824150620029082) (lf 13134550210374361710628) (lf 3211615)) (node (lf 8191210140627843104918) (lf 1613893) (lf 68726792233005) (lf 109961363914776)) (node (lf 15637733541) (lf 1695943) (lf 7986667575) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 14698602707) (lf 16846119099)) (node (lf 7748434236364146507923) (lf 11363464596172608667668) (lf 15101173917) (lf 3309863)) (node (lf 88520954929289) (lf 33538661785629) (lf 8781695141208057757862) (lf 3285391)) (node (lf 12013838499) (lf 98530627489893313900199942) (lf 140203773485231) (lf 102266661453876))) (node (node (lf 188423) (lf 3288719403) (lf 103367511432038939215052822) (lf 1040481)) (node (lf 99516071190675) (lf 100617327796375) (lf 9371954918371161129118) (lf 3277119)) (node (lf 120409073885339) (lf 105015911309487) (lf 132506789388489) (lf 3219847)) (node (lf 11611185315) (lf 8560262138234951729288) (lf 974947) (lf 117659958689846))) (node (node (lf 13490135177) (lf 62126769446957) (lf 6510288981) (lf 3326211)) (node (lf 7822122132367603810436) (lf 3825639449) (lf 15772459235) (lf 3375445)) (node (lf 4228112407) (lf 4362575905) (lf 15772442795) (lf 1695879)) (node (lf 56628003266595) (lf 15906513101) (lf 2056371) (lf 1695808))) (node (node (lf 1140957193) (lf 3959840803) (lf 1008925627905638600) (lf 3326223)) (node (lf 118209782161559) (lf 1548349) (lf 1062977070778040516) (lf 3342687)) (node (lf 18143888220177) (lf 46734143692805) (lf 132507057823949) (lf 126454038577176)) (node (lf 15637717129) (lf 101553901350691461298487312) (lf 16577781975) (lf 1597564)))) (node (node (node (node (lf 2483101701) (lf 139652339056726) (lf 2483101701) (lf 2483101701)) (lf 59926672416805) (lf 46734814781461) (lf 140204578824415)) (node (lf 46730922074131) (lf 846776247694688404) (lf 123159531061404) (lf 3391797)) (node (lf 720660063086346376) (lf 103916399665325) (lf 1908841) (lf 3359091)) (node (lf 15235080355) (lf 8486466157489704943750) (lf 62129856946257) (lf 13893009460))) (node (node (lf 1237127) (lf 11879702699) (lf 9076798002144061571222) (lf 1024097)) (node (lf 117110136283283) (lf 1107989974220161174) (lf 15101321425) (lf 3440961)) (node (lf 981886983952621714) (lf 140200551866527) (lf 1080992019110461640) (lf 3383707)) (node (lf 125906229436579) (lf 1695949) (lf 1007699) (lf 131953610063926))) (node (node (lf 86321394720901) (lf 11879686289) (lf 6510288921) (lf 3547567)) (node (lf 47830433718291) (lf 94905178124558541550665770) (lf 15772442787) (lf 3490133)) (node (lf 12819112095) (lf 565315) (lf 68726792478821) (lf 15033491552)) (node (lf 12282290339) (lf 1941709) (lf 1126035161941164210) (lf 15301640256))) (node (node (lf 10805715081) (lf 12148170915) (lf 12765696389844703002650) (lf 3375385)) (node (lf 6715326495144419672198) (lf 68723839311931) (lf 1062977070777794724) (lf 3424613)) (node (lf 123705863954589) (lf 125907840344261) (lf 1067481769849749676) (lf 94568469331996)) (node (lf 127554490237064) (lf 132506252353737) (lf 974905) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p2483656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c0d7856b0a56186c3e985bd07fe015c23a897309e121ae28f85890e9a1f5c3e8857109ae16b41ff87d3121a149c3f040e18fae1f4424b848f079a09a4070886b034a1f7c4c1c539130315c44bfc4d709f125f631f87dc87db0fcc1f685b292f7102421a4979804e07e224fc53709ed126e24f83c109352446028891092ef16ec2dc895e92eb17cc1f683ff07f6130c21f843b007e0da41ce883b0b1a189a432c4d50235159e18c845d015a0b5c31f87d70e9a1f744ba8291052e21942e085c704d206bc3e288f30f5a1f7c2ae85670fc614e431987e70c2617d419d862b0c5212fc25885910b6a099403949758632117405682d70c7e1f743a687d70fa21a7c35086a50e761cb437c872b0e7a1b7c21185b90b7e180430d863d0c66147c2ae856b0fc61f9c3ef89130fa6149c3f084d50b1a24341fd85ac9227117405686a50df21b7c21184090fb60b5c31f87dd0b7218cc3f384ad0c7a1f8c34f873b0e56180428f83ff12ea13240b8891292eb0b5c056845d08d212f43ed840908461b7c37c86a50522219431982690f8a1f9c3d686130bea0cec3154913815a1a7c352873b0df21a0436f8913084e01144b9c36f077525c62fd85de92df155410b496d836e083c116496b841e068a4b4c26500aa08024b3c26b060a0a524b2c7350c9a000a4b1c2cb0f59258606d84348ccb1c9c3324895912a108208dc5f10b1a144a02cc07f0046046c02c495f852221c4211495d861e1f9a4adc27d063e0a7a4acc10f10e60a424abc26b05f20a424aac269055d254e05383030521210e16082bf0496210a4a8c29d0bba10aa489c2d7015a043a269c5cb0579134626884d310992166166832f04e20d6c42c8946825716fc21140e184d2244a06ec0e101ba04aa149c269052521961828864929f072427e494d83aa0b024a5c2d3052d24ee1ba893a9293171c21148f38c3623cc211494781ca17bc1564945872a1432444c1df11111a1e28485830b611a0e39686828cbf197c343466f8cde01aa4a1c4cd0a112506065829a922f245c300493f847e086249ec5e70812180444a84228f8717a43e146cf8b8610821dec6cf077924ee26684ea927303dc220493786ea229249ac1c509f124ce084893181b60afa416c5e5105924be07d82c0925b179422c892b8a4e1802494c0f7057d249e32387e6924b077c15e492380ce08d2490c2450336086a342c6f90d09247e1c384fc923b186c2de84ec921f243c0e581ff09f213f41ed8027071921be0c0886e923703dc1608121024a008c440491981ee0b0248bc841051d245639f86e292270c6414746b78ce61c5c35b4911839607fa487c1cb071613f2486c58d0be220ec2898627095a0e6a485c4ad0c4d242607a843e920f161c26d8512920b097403949038ae2135c27b49018b1a079c28a48ff8f0a19043c34243810a090c03948fd81ee0e6422048fb899a13b247cc39f0a6a0e6a2a1c5430a8e13aa47bc409086501ee1d6807b0755215e2778857051d23d62c8825d0b6523ce39e86db8e5a1b6a478c20b00e623a6099833905dd082e10588e891df17ec15f48ed89b213e2366c6cd077923ae18f82ee91d30cdc17648e785f61f2a472c6491049238e19e833f00e5238625685f30c552206142888091bf175421f48dd841e0bca46dc6131065236612c807291af0cec15f48d58c821db2469c0bb0535234618582f90f15233e1008193040523360f1807291970c2c1878792919309840e28202918f0a2c14480168d1b1cec34648c58382098410148c38bea0d0c15f48c1873217dc220472f8e5e215445b48bf83be005a42ec85d0a1922f63f088b70fbd22ee1c184fc9173077c14282c0916f133429084ee916b005c1b38369076d22ce380871d0db922c62e882c2915f077c14282ba915b0904421c15f00e51a3e32f868e8dfb210c37e48ab8e761bf2454c1b905311f1e2ec84d90f8e10aa453c44b114b102421248a38be610fa450c3db0b691a2639b8688913f0a0405b829a913b2254300489b912a109a44cc78d04c21f8a44bc72b0c012256427872a9127191c3d347ed8fda005a3e3c0b9002d1bfe39686fe8e931f1c3a4801682cf14ec0e481fe8277059c09d48918196223e2e8829a911b0424354c6a90e7e19fa445c06b077a19bc39b86cc91130af416081690201221e20984408d63197c358488589aa14bc28a488390b61ca2440c287002d21fe209843e90fb125c24783cc90f711543fe487986261f4a43bc65f0d4d21d6209843a90e71a7c39d868090e31974352486f831201ca38fc71f0b9121b622586778812108a32cc06b0cb219da435c31910d306bc1474867833607a20e7c579039e13e232ec65d0dbd219613582908e731cec39c486383920a72430c66b0e51217e0ea81a503f5217637d885b8e7e1c1a42cc6bb0cd71cfc354465383321382095c00300d6193c39b866e80bb05140a1805d025619ac328c0030ca6194242bc6a310ab1c74380485384d20a42360c65f0d81214606d82ac909f1cec36c484d80060ef432887270d9d212e1e5849c8cb7196c3504849880a09942d946578006196432b4847900a211632087d290871cec39548418e5620fe39d869e907b09842d7483b8c1e18441e6417f830e05fc03948398c4a16c241bc53303ce08021e4c3c9002d113e227845f0ee120d616382cd0ed1) (ReplayFast.packedGroup 6 0x11fa035c67500d51956336806a87db19c403540038caa000a15cc3ed0571037601b80dc8e0f002c4874701850623c2268c36509a11b8e225893c8dbf0db43e346a7889a1a9a36cc53d12d11ade29088fa8b0b0da447c420b8506082a253c5391191059e02b816683bb00e40ee44a587d616121fbc3e909490fce1f484a6809700d4025439780760e5a1f2c3e507ed03b601b80ec81d700dc075424387e6090a1c6c3670719040601f8100820b00fc08240ff807e03fa081c03f020516661228866896f0fcc2cc41e9808207a21f8c3f1096d106e1b5841a871f0d9c1c7465386da194a270c36d09c112e61f884b8873f0da41cf439b86d20e6a2cdc3f30b350e761b4839c849309244b74059807a0162359c4cd0a151a9e20480e508650bc6178806a8c9f193c00146a1809a07e234fc73f0d65021604288ac8ce7097c46c464d89b2068a317c5d30a29126e07d82be8887000c0da864d0e6a1a421f0c73f0e3d096e131825b00e50efe10782ec869318541764347869201c41a34117809e0492070c0e1022e1e321a5c0530c5e049c1f0802900d10c9e225845d0ee10b0e2fd80fd057d0ade30082058e661cac361873b0d4e1b640a4c9490521045e3808149040a1a841a5874d0fa210741df849b064e1db415b886f0312078c46682c31102045c0e181f8864f05243c2831b01621a843e8841d077e126c22e82d7088618cc3e287e70c7a184c31588e10fc6120425f87db117e147c49e42b782920814350834b0e9a1f4420e83bf09e20a3433988cd05060a1444083270386013c0fc81e3056e086c08f8029045919ce0a4841d040a126c1a589870d3e19cc3e246a18bea261a34fc2830e9a1f444c385f50c260afc15e80ef03be005c030862f097e18aa1a5c701040a1e14058831b083a0efc24d814910fa1f14221876d06961d344378341130d110e304826b08ba0b5c4bb8633052218f43f3869f0d42244c3f1873b0e5a1f4c395873d125a180430d87e10a3e1574221434b840a1d3420e83bf02921adc43e87c500de01b41a5867390961074102849b029225cc2fa80530ce618243c280b10636101441b86e313221f8425e847508d612143e987db0c4e149c20483950b06108c47986d70dbe157439f86f90b6a1c1c35285390a12259c27287de90fb052419d8986907703dc1e24205840a1c06070863d11311ade4ba89868ce717842f3890d08d61f6a102c205109513ee14183230c2a08441764205840a25f43eb87d110fa125c0a487d70fa218cc3f385f510761624314420592fa052442587d70fa221f43a68987040a25d2274c57909fd052607081490f191276295860084631cac4964205880a237a0a4c6330c7a25f438080e10f5a1f4c3f187e70bd20b2c134845902921e1418d80b109d20a443ef869f0d4a15e439d86f90e561b7c300892d084e147c3f0836f09f5052613482cb0bd21f8c3a687d70fa2125c43e883b0b1205243e28609060a22642c4857311be16bc25f851f0c5a189c300832d0b9a1ca42ad873f040a1acc16f414990fa15cc19182110292156c131825b0bb601cc09982f2829321f4108861504620c8c0a444438b1a16ba21ec579038a13fa1e2c43d0b9e110a1dfc3bf078a127219ac3350d6e01aa178c7170ce50bae17885d705d51f0e2f187c29327179c2f487b685730ae445f499181120f84031849c87230d9c1c8498f8a6226362c685b29313050424e495f8162257a46fc5890ae616c2274c31b016209a416585e905221a7c35086a50e761cb437c872b0e7a1b7c3008423084e16fc274861a918f17cc256846911be18aa428c32d10a11c064c487ad04d20b2c2f48700829301940a488c705e5107e2e1841f09dd262e078843e931314f442547018fae1f44070863f0c7a18cc3ee87e311321f9c1ff88bf091e1e1418d80b105221a7c35289130e761be43b6872b0dbe1c0227dc1c509aa13ea070c0e1130f18cc3f348cd857e0af407988cc930b03bc08f48bf8b6616d41ef854d079920b62f1882c8acf015c09342b986ce0da41d940e192fa159c070876d0bea0ae42f385e50fb61f8423584ad01ee079c21f85dd05810ae64b9874d0fae087442582b9098206244c242b98fa21f5c3a688bf0bea1b8c26184bd130a099431783e1107618ac3138589079a123c03480290056047c15c81f8930b17d44ba862d0c5616442eb807301e60afa45fc5f500a6013c4408975057e0af407788be92eb0d041a180728dc71d343eb87d10bea049c092809901b603dc07987db0812108c36b873f0dc610cc25084c9080a0fec039883b068218aa4b9c74d0fae17d4223845908961f4c3ed8057095a03dc092843f03121774421491b81ee0492486c74d0fa2179c2f287db0fc2079c48d40e181c2212a435c9150e51212e31e87e28c5f014c044462d8c5e172c31640e192fa159c18c841d0eda1eb42f482cb04d203843c280b105221a7c352873b0df21cac36f870107fe0fec25f87d3093a1164241842312ea10243ed47018e9a1f5c380844708b2112c3e987db0a7a12b447a886f09911c063a687d70c02108c28f840911ea1f6c437846b10d513c61e1884a81c30b2c2f485670eda1f5c3e8897d092e123c0c283cd01c21a7c35086a30e761cb438e872b0e7a1c042788601088e116422587d30fb60ffc435c4ad099113c618c851f10d6)) (q (ReplayFast.packedGroup 6 0xdd421246a183861a82488c53b122125a629789688737010c1cd43378506078c19b82bc940b177421d47618a461d82444c0111111280e39c861a9403106407d8444928b148c266894493ff0dcc1bc884c93af0b040b482bc906b275c41a876c93fb0dd436d49fb8c260cec31449f9881202a447949f78dd21c0a36dc61b0e7a1b6c37f86ce80bf017c0a849f5882a27cc2ee829c93e706e40e3836a87b310ac1ec838e93e300fc02082c093df078c1a082bc804b07ec012820091130a14444404d84be01344f6c1c30405249614289249103220421a49eb83ce0b024f4c1a70ca10406049810093cf01444f2c1cb040522a613f88a893c70f6c1c849e1850a0a1c38849df87320eda4eec5910c5120d641a876a833b0674140871093b30c9415049d793ae27643d649d785a6275a4edc44d0fb527663cc82c90ed9275e41a879493ab015c101416380aa080a080c163020108261de820907d9274e25489d18c2218aa013c0270721192e14283688c87190c325882e810307ec04081fe925f0c6c18687e491d70a1c49748b184fa23aa2fbc83f0e720a3c2e0861a857722c415d451b8bee14d41cc851a939f185c3f849cd848e092c0d148098c2217cc40440ff879a004c00a836b06d21bd425685f3088a10ec23580fe939709a42f48916939302c437146fd8b76171437e8600938317a41658269062e2702443c0f70bf6119c44346fd8dfa13b24e3c0f302490576093815d024526ee4dd87ca847708ec11c850a938b079c2fc82bc93870b042ee88a2938306bc48b49bf86ea229a4dec58709b61452491c261124524d626a8579126921962968864937719043e249b98a7a16ca4dbc6b7136b1bf430049b380aa0ed24d8c729125926be39c884f084216fc30d405980b20a724d6c65f021926ae1ca84368d5b1bbc1f945ed8bda03942298395135610d42e385c3055e1ab428649ab8bda1bac37386b10d920abc2e2850c9353171c21a40ab813e02ac32749a78b9e10aa4d2c84f0841268e0b5810493431b2436e48f9894223e24cfc023005e07fa4a8c0cb12a12236446871e933b0f641c8494d84ce25324cdc409086126662e18508932f032421580270245265642d8508932310242118431109e1b9239bc0ad0e6d25de27588b3916610824b9c1af052d1e6e219879b021125be13f888891f323e43134967853a2544140827f12cd25a626a851892cf0e2c1b34245861e0bfc3cb41bd85fe06f210bc245042d252649e871d077f0a241df493d851604d417748d9928e236435342178336085a482c2651209244e0e0827d063e0a62487c3ff07751ab636486ac8e430f64390490d84f60b0247dc40f082221323f6c213034509d61de84a307d909ce13982750c9d1fae1c184fd0e93176421541bd85ee0c3c18983150f2e1e2c3c187eb039a06f43a487ed05020a6a47cc5830a111b3e36784ea91e313640e748d98dd21aba469c77f0ea21662460c0fb08322302452c44d1149232613d829c8cef113433b45478a8e0f82094c12902e6050a456c8ad0fc122fe13b84cf0cd909e613c840d0cd922b61ff898e9103170c286487d8b12183c31347eb85320a84140827f0fd50c1617f83050f3121ee205842090df11843fd486786c60d7c2104809882e177a3fcc049021d1fde2c6882a8fe70ffc40247f1901a005400580130e391a4640486908fdf17a43ca47ed81761fae06687488fa309ec14d46f386d60db42ef43f78f660bc4379867707ed1f1e056895686fb10941be864e8f67102c211449f86fe127a348c00b0d211d663eb87588f5f0eb427788ab0d8d1e7e36e885509dd1d763cf875c8e2f1ecc00a800b00261c5a3cdc9150cfd1e3e13d82988ec31334286475f881a108a3aec0150026002c3854759802a004c00587108eaf182c16f4755815a0a423a8c28111a51d3e2ec843a8d23005434847438d5e1ba421a474189fa13e41ed838c8b2717c42c985128e7f0c8c031822c8e7710142da4349841e0d2400a473784d21c7c148883f0d551cd639a887b0edd1cd622884610ee11cb61e2843f0bee0e7226bc4d70bbd0f1e1458289078d1c9e141833b0c260bb2392c04d01111c8e14482f28e431754215471f84d20ab237cc2690555145e28b85cd0a351a4600986f8836b25943288691077a15a40da470186461c02353c5ef0d4d005e3af80168e3b1d9438f47178e8e1c72388c74d0e2d1c2e3a187108df31d643f646f58eba1c2a376c7610df11ae63b386f48b331d0437645858eaa1ae21f7c3ef0b090f363ab83cc86d3010c1b4435d8e9e0d721f3c0410b310e7e1f7839e87370fbc1cd439d87de0e721cbc3e706c20e5a1e6c7510799005600a83cc8017002c1e6401380260f3200bc7f1002d1c7e3fb80168e3b1ebc00b47178fa2005a388c79b002d1c2e3f780168df31fcc00b46f58ff2005a376c78f002d1ae63f58016878f0f1c00b436986d2005a1aec35d002d0dae1b5801686cf0d9c00b436d86da005a34cc6b90d3119a635c866880d71bd403546678dea199a001c71700051a5639386948cf71c9c33d46c58e4e1b12366c7370d99193e39b864e8cab1cd432a46c38e6a1c4234dc6c30d3519b639d866c8d6b1cec35a447f8df211fa374c6f90dd11b2e37c86ca8d931c7438546758e3a1b222e4c7230b9119c639285c88cdb1c842e4447f8dda) (ReplayFast.packedGroup 6 0x285c3dc4467875a01ec025401780a216ec2fe85ff0bce17843b980f703ce28ec16088eb0bba0a1438387ed08ce005c32486450e221f8c00285330e9d1dce3ed8649102d16ee3b986490ed9005e0f386b9146e20443ff8017104200141ba89750b761a840d7879088cf03dc2338887132e0da2383c5db03ce1c1c4b44767806213f235cc5e30bce207c028877d0f861784493883101ee1d9c0f385330e9e1ae2493c5e3124d1ae647582c1050a1ae2523c403131d291602781269487184c49e4a3b83ce0aea41ec5331079267e0b6834491cb0dfc27e48718242049c07a805300e521be0c1807290af002c00980150dd903fe00580fe8c43175c2ea82bf0c4210fa41bc905106d061e07b846b095a0f141ce843f082617540c384b507fe0624264484b93e225d446645bb8b6e16ec42b474f809e079c15d82c1004a267c042811e8e0f14bc383451d809e045c0918085005e07e2028c2d700a2179428dc7e10c8220aa028c0510bd21eb428ac6410f81116e2c6851c80a3239428d85b90b7617840f38a3b0bce014428a87d90fb61f943aa84ad0d4a1d3c32e87d308b61f7c42588848a2b079c28a886e89b7190426d486f8bc2146c52184ad0e9e221432088708c5f1174437451d8a6618ba28ac6410b1a136e323882e87df14741f7851480a3179c51d88e50a3601443ed87e5095a136c425c58d1095136e2f387db03ce178426d8533109501462f08a4300a2190428d84ad08c6104c45180db0b7620142308a4705221a94342810902f22912523c0a7148b12543c344db8a2a136c25bc48d096d290e2f38a418c82207251fc533147b163428b462f8c5e242a51dc5e314731f9c51ac64110651d3e234853507321d3c28c4a238c8e1f6a472c8e50bd208aa472c51b0bc61784151895d144628d4182833b11c10c1614688e5060a0c3c3e248e591ca1f9251ac5e70fb60c3c51a461f8c3e0c3417c8782946f1f741878824944b19243f04a23851a174c2ea8613144a1f9418287c491cb0be43e548c18c92206631f87e48c3f1f1418187848b2717942f38818804b176c0f38519004a192a28dc8e512fa12ce32088e480a3079c209846511820e6429a851b144610ec28c85930966187c2ed84dd0de6014400548e591ca1f9251ac5e710390b1619d8283058925a60f3864b12d128ce0f1807294630e2427e464b850e192a25bc49308c612dc005801306d221d2517c46909910e2e0058013002a1bd21c4c38b07120f34009801506cd28b626c85de9457163448548d78506235a514c5310235289e00a8584944b0c3c17c822b0f96236c14185de944700fc0218440896b25d43158629096a281e2c8807290e316e42dd8829102a21c44024041807e010415d49df8b1a145222dc45b140d061e02184ad11c2189c0c389748ab3183c3f8420f8ab2068a033c20f00cd12de10784b681ff083c07f4905841e2412005c20f0015004e1078012802b083c00a4085841e02124bac20f12e9238e10788e2919b083c466425b841e096a421c20f10851c06107870080e7083c039417f841e05fa028c0510702277a115c22b0f8104fe0a88487027d28863e085ef1039287e46587e506321e32497c92f0f0e0c3c3c2495d92ba20ca438c45b0eaa21c4503467b90aa13aa076c67b01d9287640a8787093212443f849298bf60a0c4944a1b85a2251a4ffc1c713fd1cde072873688630e542184a19882a0daa4ffc0c7054125b607782c090bb17ec494480d8382256a3ebc1c105411c8e06d84448ce722ac49d42b1899a0e5442e893a846727fc351420f901a19043eb413784d20b1c1474067826e0c8c1078067036e0f7c11941378646003c0048137041e019c00a86730e450aa615885bb0551254e07087d890e721cc08448dd8812039421a43498b8a16dc155422b861e1eb2033c00f001204dc191806704560d220f0c1e112a519ce099800f0ce625b2115c20f001e002409b83230512019c031801511c6137c391861502ca1c041a689cd049e08ac2ad43c784fa0a6a09bc323026e185c1e388dc8ebf027c3af4a178c7e1f021ebc5b307ae16ba500c39d088927fe42a86b68427084c391498d8a5a263238cc06b0e3127f62b589fc8e471854391498b8c2e04dc177467d8832262a178c2f10cfa03b24b5c5770ae21fc2354c6a90559254e14484dd036e25aa4a4c57b0ae61fc20c3c06f030d1cde164873691fb003c4a447ed8bf623f23e3c2d712a5160616987c68afb137c3f643f78afa0f0c2c043e987d20fda0c3c043030d26661af89fe911b0b24446427587d209d24b7c5eb133124d62968934929300444b749118646252247dc36311f50d261448348908727c4421470792221c1a47ec46d11f92226007888893970b2c4e549238af6248a4a9c26b12a51a8612f86a09277148c49d49e78a76279a4f7c5f513dd242e2f9890a927317ec49c47ed85121fb224fc577093d23ae2fd88ea939f17ec500459389b6164a4d0c615139d0fbe02183ee873f010c1cf439d80860e72358c5cb0b9a091c127855a8ce3251c3588670884b1334204839508920dd428689a1084928562e687409427031c0e3829c942305740824a0f84220bca506c561094913c62e8829c896f12342498014830f12dc1ce84010992061c2784999922a216c4cc84349417173427c4a0983ce17e44b44a07815a))) (q (q (ReplayFast.packedGroup 6 0x183c308857c926319040d085e7089a1024196894f0f0e05e4054827b0bea1e6e31584a112621e6a4a7c64103420cb440fc6a709651bae13d832d12611a9e41785f50c52274c2c4857d892e1fc20d0c4b30c821f0407285e7089a06842e685f1105615f43c380a912c21a04342884f0e622294300836f0a3e14844a788288afb19043e081a10be20cbc3e5827d0a1e0cb41908a4305da0f9c354832104fa262c0a0829f11ee15f424b80148343190419787cb04fa143c072844d085a0cb420e862b09421a9c375865f12c21e1c19081a1103e2442527c45d149d1bce00986f2949f190440e8a4b0c8e1904308860f0fe2174c196882f096612b424b862d0f0e1634463882b01b617944b086850e6224b430088050a42127c41448258f0e125c4124a4d89fa20a2525c6490c82207419688e11049143e30987ca872f143c28583a7072d28060728872918f12b42e585d5118e2802503c62b0c5212c45034a49838e232209dc4890275207e066881e8837070414f41a18c26262c49e862905da106c12481a10bbd15562aa821688ff181c23f42f38c2a0bca507c615141d239e18a8a488f171e2c18988e6878f0f741e3473f889611643fe40b3816606b414b437f86fe1cfa51bc53d146d292618687a8902f205c14e4a3780ae2312519c9950e51037615582ad03b6076406e47eb870614ec0e484fd0fd617342e984d90085289e053885285e7154c1794a2584e2251a39fc57709fd0ba603182e90e7d195632a86d107c9288e2bb84f6917703943358915117526a633f8108917726a44a346df870614ec45d86df0fd5233e29e8905119d2866019836693e30a1438549eb8932124441043d980ae013c1ec41d1818e074414e49438a4e148440046a9838e250a01dc03b0072143234cc6990e350bc62b484ea811f055404782f08aaf17e44f5448b8aae068427042cd859a1aa44b043d1884e0f440a24095812a122a379c00b002a1bca23fc40b08fd1d1e2918746913f0c4c44f42b18bd60ac2425c5f5109519c62f7867092d317344b446d593e21b5244fc315113d1ef62f587bc8a3b001428e44b58bea12d2158c5230561223600b888c922f005c48b477d801e1df2012c5d1004918862fa862088b717cc22d47378bde1cda212c5eb0849276619189d881f30a1c07c49138bd6244a474c28311d11ee602a87b8928b17ac4a248218646208238fc0170e3d1be600b86f88bfb030c2fe40fb8bf603ea162c5f50589235e2fa88d6814b0294137c26f052100fe01f80fd00e509ce13982ac92c305e40548108913f0bfc122878b113e1e0a48cc5fb123124de2a784e08ec3102449b86d7072a24544b08760942f09a43aa4a058026002c51349ff839a256a174c2e902a123de3c380bb11ed0d961af836509d5276624784971043208430a801293af14f4482816303c607ea07cc0f90262025a0b1c53d120a058c03949c383be07ea4cbc2cf0f61253616787c08ec3216c2668761129a0f822fec0b50bf925a62e984dd14261bca4a1c1b90e39227e0e0889e922710242248430884b148c21248ed838206e40e38598837f06fc47648f791ee1e1a469c2d90ef50f1e016838c85e300dc17841bd85ee0c4c18a83c7037a0a6401789131152234a493c5790b6903ee20c80fb087d242629e85ac91ef033438e46d593ae24140fc46698cd21b52468c2d70ed9232e1bd84269167079c442489f8186276236fc0c90dbd221e14080b705391fb62958542878f0bdc1e381bc807b032c01e87ed082a0142437c03d0fd9209e006882680a30a740e480508877101c21d48318a42250a416c8a9113e27fc3884827816e1064078812300ae1cb23dfc0b90f7d1e2e3c982ff0f15208e07a83c490430a2c09a8a0f0025207e0e6829e90371744502434d82be0d3240bc1a509dd19ee36e85bd0cf51cbe49683750e5d20461ec803308550ec61d8839c8fff09ec01e87c30fd900f602b804f007a032c14e81b9039228641ec47ed8196048c14e8a13007e06e44f9836708551f0e05b80ef02451ef647b87bc8f7f032438843b780ae0e0c29d83b68f7b10dc1ca87fa8f7314f420183b88917122c20d4791870614dc1d9477f8bf603dc091812100fe210a325c5dd0c9624e23bec1b703f2096412f80728ef30bf417c87808e9f0014027874f04b2070c0f181f88eef193c34981dc8ee706e40e387108e9f013c060874e8eb7014c0c1811e8e9f047c0be886e8083010451982ba8e8f13341ba88b309dd052641f884f02911c1e186877e827f04fc0b281508d7302dc06387108bff17fc3f386370fb917fe3248639104d17f6060870a8bc300dc01d897b0eb516ee46587a906261e222c9c8d10f2e0bec3c44245848a0c143d4418783ce17e429985190bb60b044eb8119106d014614e81c707b1010e05f80d30de5005e2f080510bca17a400b8593105a1ddc3de80f70b76208c256846b078a010c0c345bb802e179451240178bd201442f086b9002e16ec4c9876b0e8e17fc2fe87be8bff11ac256858d0a6628ac22d88490c5a1754125890900e517f62f485bb0c8e1eb22ddc0170d7217840f385bb095a17f407b846b138517f62f086b9002e16ec0f3845b00a21de402886470ed916ee00b86b90bce01442f087710bfa16ec40d45fd83ce163429983ef1092176c42545bb8bce288a00bc5e9002e) (ReplayFast.packedGroup 6 0x17d415180a902f2068421684ad11c2242c51584b510fa0cec2c1882b0f9603b43f880770b420374399872b0d82213c1ad84230b8e04ac09440dd882e20ac256841d125a0374402817508d2202415a88a2825305e40d0812881bb24b4402846900aa243a03bc5e508ba02a40bc81a1040e03742de80770255081e2f2845d015205e40d085c50b8e108c03bc6d70dc2216c360807706b608ec128851f0e75037622e80a902f2068406e820706b61af4346884f07a103b61ef83cf0c8220ac2f28075085a1fd4405876308ba02a40bc81a101da03742de860b0c1a04ac1de86d70dc21b1442d86c10cbe01dc1ad810f04720e5a076c6410fea202c3b1845d015205e40d080ec81bb01d422e80a902f2068410380dd06b5081e22e81790342094439d851f0c0204a639487330d3e01dc11b82de81db171c13b84230dc21b0432f868f00ee0d6c087814504a6006c02e40dd8d761af435f869f0d1a1a0c16f812912c2213c211875f081603b410440478c8e011c06e809e8287149c37140dd8c82264c22e81a1103a136c3e080e512c219fc342866b02a61cc415483930c02075428f8505147a20aa023c0470c8220ba023c09f040e14542f984ad10fa11740548179034217a432087cb04e20b3406d80470baa1844222843f0fe211a40bd839c808f1f2c13887f5101623844858a2b0b2220ac0a1804701ba2012103c515013e19040c8c61311c21d944718405145620ac4858583067e1074482819104ce081c40284690a7a01542da82b9077605d440442078b8a17a422e892d0a4e1ca4399885b0cbe142c153896083231fd440585e9095a1174054817903420b3406d8047100a11a429e88a3082e0ae2023c5e908ba24b439487330cd6197c023417b87f6163429983df0b59011e023810e82eb13cc4f18009126d027e16c809e82a717bc45d414382be0d1204fc09f0c821e1c25987a90286136c056801702a61d54352883f0cba1cac22e86010a3e1d940ba880507fe23d40bf80dd10da20720bac5f5125a14ac41588290b1a22ca0a9c59d04d6143c3e5833b0d4d050e3d4801703421f0450b87370d3a20fc40e866b0e561be40ea845d0c02136c28f876508b620ac496880507fe037447a817e81bb0ffc2568a2e808f012402380dc827f05641f9411b8c2609f40a1409f89b6046c04f864104f60a8c2fa81070f0e117419087cb064a1e4c09f842d11fa23dc14e86a90116069437588290bce10244f787650b3a12cc0bf847d068625d4482840502a61804399872b0d3605ec0ba8253040e088c110855d00b61cec0fb808882f722ac20288bf099e180c27681430aba20e20bac5e708ba054c300872b109e1ca442d840500ea102421687f510161d8c20e810701561a4c33781dd01c60e8c312858108f21322055c0ab06f9054e28f85210fee212209fc4db103a17d425984ad092e050c2478558825f15dc29b85ac813f19043c38321064a1e4c40587630f821fd43e584db0c9212cc13885e908ba1e1c0d0863907fa207420480e5128e236435586af0cd61ad442786e90e5210d430086f70ce21834095809f027e05d40bd83f303221bbc1038689025e0b7209fc1a10f0e117440587630f821fd43e584b309b60ff440e827111b212844a386af0dd2039420485e9086a19ac39486010a3e1bcc34286ab0d6a192431c8859021a095412983a7032220140a983ff11ea0d1208dc11b04f6190409f87868287123c0a1447d8afa1a9a09fc7510d520a6208dc1a10c72041c23e842d0812113432087650f0e1f0451080e50966136c32c87cb04e2236450d84a10d561abc335884f0d0a1ba4394897b0c020e4c28f86f30dee19c4301812b0132046c0b8817f010a043412783a70fe616ca08dc51f0f36176c13f828102361c7409f882b005a00ac2908a4c8f370a7c0e488290a42123c41585f102851bde28f83930996140c08d882a8de7125c316858906a519662168a210f0e1d94204841d11b6196419e88e302fe101431284970992123c3f884790b121602312c4a10c4a10cc48a87290c02147c424465984fa1e1c177893d0d52051c14f45818a7a212223ec6410f0e207425984db07fb15f41d4c4ad0be6189c2c4849706a7123c3f841438c4e162424b82e081ff123c24b858901fd023e1f48a4080ef02a432f810f015205e432f868f12c2050c0a28077011d06860d0863914690d3e37e89168343068405682d30c820cb422e834f0bae172c287832f0b021f0435283530d0a24ca1a7c64108ba1d940d080ad05a6005c146832d07fa099c2e8834f050609145258755085a0d4c26d84b30d4a20fc3148959140e101432e872b0b1a01144538601073e0dbc28f83a9076a20121fec64108ba068405682d3002e0cb41a785f507fa1e1c525817908121e6a1fec641069e0cb4323881e87d32384259434f8c821f040d0834f01ca292a1a7c34f08ba02b41698a1706a621ca1a8c3fd04be1c920d0c35103410f3619787c085c30f3437941a1949e19043d4864703410646427866f0cb20fa405586f704ee0fcc306847d0cda064417046eb84f623f40e488f705390e8e2c1858d0d6620aa0d0c641105e06842fa85e7089a24c42e986110c1e1fc44a7878701521bac4b0867f0d021a1448a884f0e6225ec452860107260e8c402849f105228a4290882a929f24c432084b30afb)) (q (ReplayFast.packedGroup 6 0x8ce13482cb10d206bc11942ed84d20c344af413b8ae216b2007c00f0e99004630986290c56004412482ed05d60a2c09d401180220a2409d82ee82930c6c0a4431388e60eda179c46d123508de16b852b0dfa08da178c04f13c9027e0ef809e85d302dc4c242df8ae215dc005426f91561ce448e409d813a09ba16ec0570a6a07fa15ac02d07ba0e42012c533004a2712078c41901e211020abc411081e23ec4cc82f081d70abc155815701d50a4e14080bf00a109de2c1899484c7098c16a82cf0f29098e4b18798844f005c2f387a284130c2c4b942078c120f820ccc4a11355065e30489fc832b1e7c4df419186421e120a7c26b035e0c04147412984f6218a06ac263025206dc0c8802f00220354062832a81ab053c06a419388c21272094c2630f3200bc38880b90eda0b5c017871104c61e6404c819105ee069414b883f0e5602f405c876d002e1f94195863f038a089c3ee87df0c7a1f8c0948986832309e43f3819104c61e6414987df04761f8c00b802f013206943a587d511a202e406287110f0a0b2c0c58193036e06540cc81970f5a1e342fa884b04121c9c18b88b90db21f843e280db01ee1f4c13587db052a11441ca869d0d46245442a84350d6e22f4208840f0ac226620c8c2630f320a4c3ef823b0fc600bc04c81a504f21f9c0c8878d03a6064c0cc8a1f052e1a8c42a82b4832309e43f382dd0eda098c3cc82930fbe08ec3f18017013206941308277052e20fc3958191025304a43ed84550c021484456820685bb098c3cc82930fbe08ec3f1802f0132069405c80c50e221e140c981b703321e3418b82970d46215415a82cd84f21f9a15ac2cd0fc214cc15a42cd8d6e15ac3f242b58be2277a149c23b04c61e640178099034a0a4c0e281bb0f1a1c4405c80bd0eda1e1418b88d1052e20fc39587e3002e20643ee87e5130e04a43ed84550c02081c1c182b507fe243c24681f505710ad6237897c852708ec29c87e284f318cc3f2427784c61e6401781b70e2202f4497426787820f2c2bf4263817e1dca122c4510c0108ee31e87e4847302fc4ad42378a560b5c23089168457077c3be42138a72249a105c86b0c0108262fa85331201081e3e9839b0a4e14ac3f088650fbd06f6508812283431e2c3f2878d060e1f120c8c97d0fc905fe27a85de82f7072429c820282eb06242ff41458bce0e54293850c80b711442f2805b1289050e1f58719094904d61b08363086904a625685f310fa12da08dc6411029040e2bb85b481ff15d44bf40ed8bae18c206ec2870935036629e81c5070613a2056c389144502ae0f38a3e813f06ec0fd408f835e04da023ca0110a5001631c8005008e023c4ae87aa811f18e40028047011e1f3417f8832811f001431c827d008e06f4419400585b20012031c0630e0e1e22031c31106161e02002c047000a184c308860f048a1e2c32087cb0fe2011c17e878705ee070449184da800b011c0028063011e1f2c17e8786811f0c5417f878280c7011c002892f0c821e1c188879300c61ea419d88b1020e235c1f4810080c712cc32380050c821f042f48787015211740d0806312c20b3434085c7109e108a031c0050c8220bc3c380e503222072002c047000a1e2c03186410eca12cc26d80ed04c6101424b88df06a5018e03184b280f318044308a1a80c7001402382450f1619043e587c104e217a422e82f70342070432384db06ae018c130881d01ca286c46c86af0cd6128434286e90e520424086897b0c0202640228393074e147c14f88050de607f42ed827f1452092c0f44063875220ba002c4b3008e00141878765143e0bdc03c82830676082c27d8701131624440bf800b00c60d4203cc047000a0c3c3b28a1f015a005c22e82f703421074115808f067e238c03c860109b60d5c28f8849013e03fa03cc76511c60cfc19e828d020e1ca4399866b10ee1be414981d5034a1a8403c89d901b1023e0028047045602b422e81a106ae027c047407980e605fc12f82e8801f19043b24005800a003632087a8800b12cc13e804705ee041c00285cf0be617d40558497091e003414f8079001d00360a082f7019a02ec0a3800d04260052055c14100ce07044ad80958c8223da007c6a9062623b2006c0dd11ed001626d827d008e107405582f7092e123c170887d0b1212c425f800d0b6224141308004801b153c17980950bbd00160068005001e1d9406ec3130b3102ae256811a813f03944464079826a24f404b833f0205011e31c8047146901de03988e313b9016e4418600808f0b642598647013e1904023882f00b6174c30186110c1e143c3f8807700f205ec41540798c8220743fa880b0ec602a403c8829093e050c40240798bce102422e80a902f2068426685210c021ca4399872b10b61b0432f884f117e09e41ad8961021e02ac03c823b01c619ba03bc6410c22183c3f8817b0c82184430787f10a1e1d9415180dd07be1904415842d0fea202c3b1807681bb12b44ba88c70c5a164401f405b813e19043b2882f08ba011c05480dd103a179c076806d080a04a402d8a47131a2014414852b113a26fa02dc09f02f2011c320882f01ba20743b280ed00da04a420280a910560e7c43686e30dc2149c3478805028a01543dc805b098a0222094c765120903b62fa8975140d037604f86410fea202c3b2876308ba) (q (ReplayFast.packedGroup 6 0x1cc02981750c6d0b6e17c85fb01ee22e416d83010c3e1e34221874f0e210be617b85fb01ee22e43aa82db05f20bf417f82fb0eb61de42c984430e9e1c2a3adc79311ee1f5a3aac0f70c7228e446b889f0f951d4631c87aa8bfb1e042fe875a8e4b29043ed464d80a601ca2e6c23d05d9110e14389190832078c07c420588b20814496426d84da110a2c2c0c714910f8e02789ec86af147c29285270a42200c3e98801047e0d5c1f1858503960bc4132852f01e6173408f86490301173606485cd006218e427f8649100e0b7c255851713a10f8e293852510061484400851f06ae129c3e98007050e03bc31c88071186212c297864d016a19240c483e28c9b047c324818886af014c027823f0b0a0a1c42588070c721f4a11fc28503be06ec326809f047e14bc13080f305760ce44c08218852b10141ab402b80561c92135c26b052918de092863708d51cee3d385390f4917362e6873a8e9b015c23a81248e771d9c50a4737902a032438e472d831206040394727882a0daa38cc60108122252383c189080212ca380c30d144d159e23a85668b6b0ffc2d6419183221f122bac1cb0ae911ce02b8473024d08de0d7856b046d0f8e2028053011216d41f18068871b0fec1c646fd802e25522cfc0a70636005c22e82050a09150e1ca84cd06ea1ca43958731122a216c45586cb122625ec4a28509127601ec1d58159047a150c2cf81428df314f41ff83ba8def0bcc07b817510851bae2b685610dd51b3e22c852b06ea1b3a23ec3dd03ce11f2379c84f11561084213840b081a02bc20f86eb83521a8a374c72b03ff213c45586ce83a30724004804f05e207440ff825d03d103e607780b50eb603e4039467f8a7a19fa370c1af13951b7e29383f9072a28ca27bc0f3023d0f4e27b83d30b591b36254858e8d8b06c41bc84ee8d7f039c21a46bd8382079c1ee826103f51abe357881484b7096c2d846bb87fe0ee235ac40509651abe32087d8899314f426446ab8a5e16ca25bc3cf096d0fc624483f08d4f2604518413b87fa04ea2c7c3e70b1d1a96249848d0e2d1a1632883ec82af1a140ab46a38d0a213232ac6850ca91a4e34288fa866b1a1419a468d8d0a222a340c6850d9919be342866e80d71a1403543ed8d0a0fb20dac6850369134634284d0896f079c25b42a78b8a0a9c0a245078b4a1a021f0c9150cd617a422e840901ca0f8421a8507055d1a2629c88f08d0b1f54320880a8d07216c39485048d0312c4316467f87fe0eca33dc1c9110d196e2d981f10751194e0e489808a1f17cc256887c89930ffc2da44bb8bd61d82023c2c9008d0f062f5865285db00e43bb42c7858e0bb2056c3c1015910c62f5843087f317ac287405b8a46016a097c3f9025d023e185808e887b14e421e4477897611da1f8c4bb07e112ce26484b2831306242594181830212ca247c48f0965123624684b2898b1314259446388c612ca235c46b096511a623484b288eb11d425944c7898e12ca261c4c30965101620284b28803100425943ff87fe12ca260c4c1096512fe25f84b2895f12bc25944b1896212ca255c4ab096512a625484b2895b12b425943fb87f612ca249c4930965125e24b84b2892b12542594185830a12ca25ec4bd096511c623884b288df11bc259465981322642189c4730625194e306886b0a1d18c618b88688c4b1184495460d88a210c224cc4991341182e16b82d50ed917fe13589168bf3034c4ff425f84be096403945f18a7a27522e0c28712d904ae39c884f063a04aa2cdc5390e8115d629d891e840f09c410340ab8156127c02b839a899f10b41cd84ce86270e0c02b8575062606ec0e5837d0a36104c05c842a8b3313641b64233863215ac11944b389661f722cac1151219074613d81d08b1f0e7c313458d87ba0ea216ec1e705b90c0e0798072852b0c0c14a4587872a17ac4bd89f71275160648a885b11010fde10e83f6801f003c50c4077801e01da2bec00f0fd515d600786de8aaf003c4674163801e058a29fc00f13ad138600784e08a6b003c4fa4187801e061a299c00f10e1127e007849e8087003c0214531801e27ca297c00f120914b6007896686cf003c1b3436d801e0db228dc00f11690f2600783c886d7003c1b54519801e1cb2042c00f0109145e00789748a27003c4714511801e233212dc00f04b5090e007824280e7003c039450f88a224aa282c45d0c011406320871c880714f420189b2874f0f741e781e7074d13ee05384f58636214a279c0b1063613cc14a86a50cb6197439e812b8256186a279c5c10b8e23ca245c50109150b7616e851a804b009428d40ab8156146a276c9070a3513864b4851a89bb155c28d44d5938a146a267ca090a35061e0c3851a876314041d844b7910a146a25ac83d0a35127e41b851a893b28ec28d43ef87de146a0f0c1e10a35126e49a851a88fb26f428d447990ca146a22dc98f0a3507960f2851a8883144428d43998732146a20bc58f0a350ff62c3851a87d7165428d43e989ba146a0f3c1e70a350f9e2f8851a87bb14cc28d43d18a5e146a1e7c5f90a350ef6298851a876f14041f341e98a0207a21d4c5170a350e9e28c851a8747144c28d439f8b1a146a1cec5010ca50e5e28084e08723135428d437d8a020e7a1b0c5010b350d5e280853e86a714041ce43518a5a146a177c67b0841) (ReplayFast.packedGroup 6 0xb3c16c815680970e542288649099a14ac384870d10b622ac365872909d60eac03d83f90c8e15b416c83e50cd2119a01dc1a9072a114426685e50a562514284823d007601ec36386cb11561cc43f683f90c8e18e416784a50d32020201dc945072a14ac2f284cd0a1208f40d484510c9200ec16786010e56012c455856509d500ee1ca85e50a1208f401d8451010205c434b8363026a01ac0ac843080970e5422884cd0bca14ac394872b0e62245442d88ab0d9600ec28484eb07561fb42b6869302c2195201ac649099a14ac12b825301c606c40d4821f02861cac45584eb099a14ac2f281430e52216c01d89450e621b2c48a866b072a11441af837302e20b3c01a83af0caa05fc1f2815b02b209cc36940358a56133422881430e52245442d835f128a05c416783950bca14243358035009605fc1058111054e10d2105c5c7082210bc32882ad06620fb20bfc39508a2179430684370822194407483ec82870d641fc404b806a0dcc1af839508a217942958693009609d41ac83c0809700d433286510096037c16c820b0869038e1298257072a114426685e50a5609ac1af837306f2090c31c83590c02016c36f87290e561cc401c891511561b2c35b83af0ac20a14252814300961c4c07184a302fd038e1ca8431086e103c071868c850b15841b9835f0cc619940bf8275081e10c2135c4510bca0d64055424384a6095c2288649099a1794295837307ca1b44361863906b2180436f872b094a22ac2b086b6841f1334394885b007618e42a1420188c621d20bfc5610ada1a020bac52b0d8905c62f283950a1208f401d808105da1a5c208806b02c310d40ac860c82af020423386670d2d05362b68561109e14ac1ba88670de504f61ff838c81d719e40754123870a034c21540f981f21e3208ac5c302ad04462a4854682070cc415640f98c821e4a076c0cb08e5018602b8060815714844da88b681130a14516408783aa1acc0f340818a12143411e81dc80eb1754034c413082a173c13d8531053a032c444804280c314ec101405d889a15ac4fc404d89be083c2ef4033806625e2007c53d010100263248069001e03b4004804d010d0026007806d01da097c324818900a601a400486390f5617d401787a10f4a10b423a879d009a047c32387a70156101403a8088809b014c036822b04be0624077805d0e16079c026806102460222076c649001e0624029806d00d2002431c87ab0bea00bc3d084090f4a10b432387a7015614bc202837d0bd6133404482b508061e742248523072a018c03a811f01b610d42c386e70aba1b243434075805e026408a8029084a22e438581d50b81018e0c480530112049c0a6834a801f18e43d585f50c92212c28b85d70c5218ac25880730b22224a004c0690c92002406480b9018a1c2c03a800f01e60444115806301da040c091847101f20d2a091c4010529040e03180750012032405c870b03be080407cc265112503b603a800f01e6127c44940638012032405c8062801f002406480b90e160a143248471010e003a03ac009019202e4385828500a6003a004c64908e20024029807500e603cc0c0812080eb002402780750f5618cc3d4407583c617d44f785c113e1002632484710246049c07781890012018e3858285001f212c3a840098c9211c40ae8127031201cc0f18185024603bc03487a5005e10b40048075034a003c0e189a70e921e240318337092612343cb87a9001618242b5861b0e7a1bfc35b83eb07dd01d6324847102ba049c0c4807303c607e412184c10f5201d431987aa81bb17742e7851080d3191c03440b58d021ab2034c0690396013c00384e30c921e9c39d80dd016a03cc0c0811f00621d4427f83430a0d01a631c80688103015c23a86ba80d319243d5808103be1c2c14380ef1186212c02981890bfa050432387a7080a14bc25380ed00d20222076c4e30f4e1cec297810281031eac2fa84e30b821c2c04086470e75020614281bb0102212a06ec2f1013e1c2a05ac52f047e0bc438540758bea145c076884a80bb03cc07780530d4208ac385402f805e017439285fb01ee11ac03a864b1232078c0f38087108601cc3a6816d06a620ea043c0530312049203ac72508d601742fd80f7022e14740c482b31085017639285fb01ee21742ee802f08d6192c21f8117095e0624020402f8c921c9416d87250bf603dc45c805d0e2200bc027812500ea14740af81e300e620640c4407581ee217424e85dd06a624e2017c04f05e603e4236802f0bf603dc043885d057617740f1843f02c201cc29f8074810f1474042815f03c617c403980758fc619140c4405d8e4a03e404c813d0f32005c3e7874b02ea17ec07b828711d6106406e80b5017207540f387850fb20be402b82f308da1bdc0b88843010a03c431088d700ea062404383930f8a115c0bf87df0a421334286870f0e1221dc347884f04d6232c0d781b3035601720bfc53b040605fc1dd42f98e4a23ac0f3841906a60b6c49c40f98bf603dc45c82f90e220a1c47580dd0efe078c0f3846d06a603e217cc0f7009e048c16dc81908d504f62fd80f7117209ec26e890d11de1ae40f1877f08da0d4c07c8a130e2103e63bf846b01ee106407c8097139e059424483f111ae04f20bac2f705f220b417c85fb01ee1e6416d87c51252235c19b83390fce))))) (q (q (q (ReplayFast.packedGroup 6 0x19241c183391009004632086391472136c023800502360b4c00b86490706201429c8011107e1cac31283910442137405685588023190447f8639051a0bb451c82d30f8e1c043e580110f8101de2548a3880db011c002811b08c2117c423838309b5011e324804711fe001424a811a80cb17ec07e84af087d011e0328179014e001408d82d300be005c32086490c72136c51c8077041220fc395806d08aa011c30080bd0f8210f426f852e80ef192426d8639147219040bc80a7000a046c169805f002e01dc13080bd0e521ccc42d88770cbe214c01d81090f82036c2fa89fb058a160c21e8086817b064c30088050a42116a03bc45500db190440e84db0a1e019e249848d0fe10196320882880bf0c3447f830f00be192403b405f860a0c3447f806500be0c3c185806705ee0f0c1e58211070a0d5409980ce80cb0c3447f830b060a019c18782f7081e107405e83af0e3a019424c8a1d042205f4038806d026623a417581510a260d320bec30b060a0c3c207841d061a287410888ff05ee019c1d780cf8e3a01940be40bd819e02f438e40b387f62282008c5f506760042056c3c3015900e605980a513d20a3a01bc03700721bf43a242ab865e0aaa0c7c2d5031d0ede1db822e85f30be447f4321864223fa110c47904420e6a1c1c48d08de0e0c1ff85370f22240c2498160895b12b451c44d38bae134a279c96b105d13be06584710a5913a603b88fe8923124447f4185895a0612270c40f0fc9137e25883430c59137630886cc897702a405387a0848b14ac12244b587fe16ca253c3dd0b59053622c884f1156053221cc1b10dd50b9e396846b0a650b8e31c87de859b02c41658853108224b2145c0a90ced0a2629085e5136d08b620087d28387038c3ed41838c821dea02fc05f05160a2438e82890516017c320871081031e644a987e480ef0504040405f818201dc0c1805f03860b3202fc18300ee03042eb85d10c72017c51c41c38bae174402fc05f0c55060e03b80c105160a0c0278182830b18cc51c4183824e047c21c89a280bf144c17182e700bd05f612f81c3045901de0c1818502fa18fc3f285d70ba218ec32180771471128e00b87ee81a3034447f4273872a1602013c3b3077209cc013414d829a1b3a025c4cd0a42112c51c85f5097626fc301804b0dad116e1ff845a89371b3451c4419835e1062244c4cb099a0e9a23ec63904f111ce0c288fe88db125449740c5818a23fa22bc52b0dc1113e24a88fe86071cb4093812100a60c0a226c72b07f1110e3bd881d144a1f2a21ec5210a520e7c159442f91fa10a206fc0df086907861f481e1085302fc0698500884b031c522441b87f6096a06fc1590169026e06f809b02110ce63128338879f09842644195879e11f202ec31d00b9040e29184cd084a217c0ca40e981d2040a20cc56b09e5103e3bd8005102910063b780050ff5087600a821c806310a4018899c80f317a4168807887e3148429483e505650fbe20680a308450fb617d87c487d71eb43da80050ed50f8e13e82fb0531055e0ab8812843b004c005850082af055c3ef419586ea065207cc3e301f1018e10e806287d3203407c425b84b603e21f2c6bd01f10f862fc80f887a71a2407c425f84be03e20f0c1e101f10efe25a80f8802308740084267843a099a115c22b01f1084e10980f8834308740d04239847203e21ddc41b01f10ebe4f580f881ff03fc07c438d887a03e206cc0d901f10e1650780f8870308742aa4369946e03e21b1c21d0b750d663be80f886ab208407c434b843a287a19cc49b01f1019e03380f8866f252407c432b877e03e210bc21d042d092610e82488653087449f432592b603e2191c4a701f10c7e46280f8841b083407c425984b203e2108c21101f10c4e10e857e80cb019407c4215843a085210cc21d043108be11780f883a708740e94235846a03e2180c21d06510bfe2b980f885fb15ec07c4229845203e217dc31f01f1070e0e180f8836f06dc07c41cd839a03e2130c26101f107060e080f885f30c8c07c42f3864a03e2176c21d06550b6e0e4852c82e3102422585e905a205c41f086710e52140c30042b58bb61382159c4db0fc50a5629d8312845b08b407c428586ce10aa13ac02f0f5909ce1c0899c84d7124c12bc48d0eb1094e31c876c8463213c118424383922392112c3bb08d20df2111c57707a50886256858e843f111c39a837d089e19fa105c57901f1075e14c80d5053501f603e87a8839f12343ae41c58bca20c203dc3ff00f5063e16c8769059e05fe00487948103123c0404175890212ca0b8c40901ca251c226874282c30054005801306d1055e00287748287073c07c413587d20db2071c771000a203a055c1c501f1020641287f080fb19043cc404988ea11bc024407b8e5a12ca035c4e901f1012e2f58395122a216c47c891280931e84002876880771f1c4dd401b8e621b2c399865f00920ebc03e810c80030e5422884cd0bca14ac01d8001036205d413587af01561bec382801b059e216c34d8081128a14243238695047a18e41aa8715044208942a284a480770e5422884cd0bca14ac01d826b09de02ac37d87050e060b3c16c885b0d361b2c0ab8467128a1424323818f0cc2075c31c835504461b0c506403b872a114426685e50a5606a4025803b0dce245433a872907f2) (ReplayFast.packedGroup 6 0x154423e814682df02dc05c8130829720d42388130828f0f74162833f067612fc0b686aa822f0f741ef847d087a126c043800b002604d2012c48d004a1a9204fc131031e095a043c43d09360b1420b40438e2e00961678758803f0f7c012801f032a00ac13085a5096e0c4a00fc043003e024401283df010e082c2b88063090a121c246834d026209ec14c8141022e15c410585390b4a027c0fd824903c60bd41a382c8810f1794021801f012200941ef855d028e14840a580630626121424682610d5e045c2c185a103f6078c04383470e120a34455833d12760bac29f822c829702442a8854d022d051e3ba82d90fbd045e31980408087007c04883df090212fc031854d008616cc2978633061d010e1ef801f0902018c2b882ff0a9a15440ca84bd0122182c012853d022e12f4240818507be018c2a880630c6619041468799111209ec46480430792262406641178a7a147c003838f0c660a34256833b043e0b240d089bb0c8218243cc87df0fa605444fe86ae8123234c3f2402b87ba079c0fd402587be0094246806308fa00aa031c21d0eb100ae146801f0ae215442a682ff06760cfc17682eb097e130425e84ad00e614bc1b088890056074c13d8042804b069400f83df0aba1abc098827b038207241898157032a15442a686b70df6245423e828d067e128425f84ad061e00941b083270582036c3de81c2804b07bc0f585b2803f0f7c03180250262007c0e081b9038e072418982670792262405b80ef08e60482012c063004a1ffc0c787e501aa0c0c31982ec803f018c01283df0d5e04c404883e505ba065400f8312812300bc22585e7085a0df40078847072a11f417680910606128432c4063804a00bc21683df088e12f423884750d5e04c41cd8409030e211c031847d012300bc2ae828d05da0bac039852f00a605ec10181f90b42075419f82b105560a4c42b40638d5e06940e081c90e8e0c4c17185510a9a0106146833e804b00bc21680910a5e00941be800f108e018c08b84c5098611c4098827b028e14440398041051a078c07781190c721dcc0fc4147805e1abc2048451004a1574029817b05d2051c10181f90b42075419c82b105c5051e0d2802b03721d1c3764131831e020208bc0630122045c39686b500e5045e03181e309a611f4146833c80c70244297802f085a0f7c24084bf097a0d04146811700c601cc28882e50bae0cea08bc2ff066e03ce3208758812300bc2f38071030203cc15d849d0e9a22bc423839508a2024422786af022e05bc25084bd1322026418141178296051c098811f009e07b438882a1031d0246079818107be024425e8471088205ba048c0f3115e127415d818100e20f7c18189c7022e07cc0f88091073a05ba048c4870122262438880cb031d0e7603884bf061e16cc2a68346872f09ec3f28633051a126c19e85df067e0bb41ce83970b461cb4464819f0b2a12ca224c4b302de11c40a58441890e262221ec2c50ba60aac149841782c20e8a089c41708821b6403940d584f21efc0ef80c913c2035414688b902261b5420ac23b0fc5100e3ed845501ca17a43e9839b03261ca4335815305520e540ea83fb85aa1632136c41308c60a3c256826d0a310f9e31e86330fc60b541dec3bd0b690ebe164833a8757160c19c439f861a0cfa1ccc0cd01761c421c2c39913b60e4c1cc88dd0fb50dfe25084ad12261f6a112c34d06aa1d620b8c32d05d60c140af87ad0f8a12cc138860908d205c43ed40558a7a0ffc039852f06fe0154059822486ff14bc29e80b308050d8629789b886b30b9419d43018b060b54266823e8283050418040d78282035a179c2f311fd0d5624b88fe869b123c47f4147828e23fa060c0c111fd033606688fe817702ec47f40c3818623fa0a5c14b11fd04c609888fe868f18741b043438c3a0d1a1a0c61d09710cfe3138a38867b18ac51c433b8c5228e219cc62d14710c3e2588a38861b165c51c430b867a28e2182c33f14710bb61a08a3885d70d0c51c42e58b2228e216bc58914710b561cf8a3885a7188c51c42c9867628e2162c3e714710aae3088a388527183c51c428f8be628e2146c5f5147109ce3098a3884db119443f420f8bd6083a12ac31d13f901e622a8078848717ac139403584aa00d211fc5eb0dbd08861ee865a84330b2427d421384e20aaa074c5ef01d101ee23a807a83a314e40e8421185ae167a104c4490b0d05f62f28624829302c40a44151882a0a4a036c18f00d904ee29c823e80c30724030413788ea1c1a099c3510275048e29c865282370984109410f80be04da07ec53706fd033e0698a48817b09ec26a405185b2014204ec461108d01a629d8242809b172c06580bf01a61db4388805111fa2064026405185a21eb2026c41308c6019402885d703ae048c0268721053a125424681c10eb21854180404d8bae075c2e585d301aa02fc38881df124a01340d189cd05ca0864039805506b1014623184130bae172c028829301aa034c38881df009a124c034406d8f320b2c13a4069890a1d62021c7ff00d223f40218050808f1f6c3ef87d30812250c2258375072a0eac4d286c6803f133c0174011800a046c00886490929004632087f50ec6136c036804709c60b4c02f801711fe029c0bc8011017a1ccc43b865f013a252c148810f003e09b205ec0050236)) (q (ReplayFast.packedGroup 6 0xf7c0a587fb089601643fe80df0b4215342d285a305ca00c20a5c2ab05262812098c05b026211643574131803e157409886010e56052c1ba86ae829715740ff86ae826316dc2dc86af06ea25da090c80510522054295845906ea07fc39586010b6e16e44bb411d8bce1c6206fc4ad051e0cfa02dc44f091a007c1ef855d00b60bfc19b885702c2002c00a8013140a040c1ae86f50a56179c22886010e521cac48a88ab0e72047430d86030b7a16fc302860709d6037c16a8146823b0c543ac41198bce14ac22886010e5224542df86050c0e037a02dc05b01cf20a432087de80b70f7c189854d0aa2039c02d814706a6045e08187da80b7113c1ef83130a8215442a6805b01ce051c18e83df0626007c4a1811707f21f4a08bc4cd0a821574394872b122a22ac39c84eb06ca186c2df86070fa6037e2f38451072a0dcc06f83c080b7007c2ae859d0ec61fd4402814706a613342f28103103a114402d83f9072a08fc144818d0e5208f425281b1122a1c5434a865103ba104435f40e787be0c4c2a685510a82007c2ae859d0c821d8c3fa8805028e0d4c26685e502062074228805b07f200041ca823f05120634394837906e608f425289150d261c5421a86950ca2039c0ee4103895a0a3c10040c1851a0eba04fc48d069a2054058820480f309c403c409784f625c201ec5390079016631784590edd010e24684710196002c00a801306d60a12018c72d012d0096021805909c2007c02180590d5e027c17283df0a9a1694031834d090e121424080250b461684018845d08b20c9c04b876d08020a3c19e815f0262058a018c09f11aa0b54172854d0626168c2d285a10aba0014054812b0e5624b43e981310062058c4f38217033a05c417a81410531027e129800504f101662a683df004a0c4c2d0848d0016004c2cc81c90d4d010e1ef854d004a0c4c2d2854d0b4204c401e4025804a09ec105804300b2032c4a082291191016602c820b004a010c2d185a50a9a168400f83df0aba1abc31c82e505aa1cb42f280970c8220a419b85210902180403d872b0ce6201204bc44708b212cc24082b9140901661058025008615341ef87590902121424183968087153400f83df0aba018c2408485091a0d34357815700a61db43f28633051a0b5419e85e50a420b2428287c50e560c243048a02804b082c2d2854d0b42007c1ef802500620754031848d0d5e0fac0ab85e90086014e320840e8087160c3b687e50c660b5426685210d06142a012c5a50a9a16841ef8025049a00c2012c5a50a9a16841ef8025006304c40fd402583aa1cb410585a30a9a16841ef8131063e0da40298073004a0a8417382fb132600c425e816b024100c62d18583003e0f7c259844702321124196834305aa250c30087290cd6216c28584cd06921eea012c0cb00b1007e1ef801f006216842a685a50b46025c09881fb040609340c280250e5a010c02cc0c3023a05d44c44043806216842d283df0a9a025c09881fb049a080c00f85a300860c4c0c2805300e61cb401282a105e626242408485090612cc23e811905aa11240f482d304fe067c2ef4043830a00f610185f1110e013c2778102806300f41ef8031013d00f61ef8031003e00f423e83390902010a01ec05907be00c4098803d022e0304130825d0b5214bc2d5831302da074433d807b096611c4081c5990e8103061ef8031026200f408b801f0aba17c408185390182075412581e9020a009400a847d0d5e1204242833f051e19043ef87d305621f6a081c117007a0f7c01881310be20d4c02c801f0b6607ec10183f5097e1014261824b009e01cc0f48169033e005409083c5091a02643578741008e0b3c4cb87b702061eea098c1c906260702060c059007a00c400f83df0b4e14e418981c103f211f40218481090a12cc19f811d09e1016601e8031003e0f7c260847302f61cb42d4853d0a720c4c0e0802508fa262419c848504960cfc0fc85d100b100f600f81848063007c0c2857107be030400f8031071e0f2c04b803d08e613140b28988807b0f7c1e58571003e00c401e809701820e3c2a88131029612f4238847d13120cfc061888e829705944c480c3024e07dc150413187be0f2c2b8801f00620bfc01e851f0b4e025c060838f026212cc0a58165819614d4408895082970bdc1ef86af131211f419084ad0e7e0492098c2f70a3e0f7c22384710d5e26241908125820a19044dd87df032e1f4a082c94d0fc9025e00f8262807b007c2b8826307be030401883cb022e025c1fa84bf098600f41e48151104e1abc02382cf0a2900f613f81b9007a0a72064c18f12c500f601e89890185025e0bd80c10aa6153c2a883cb003e0f7c2d9852f019212f4238847d13120ce419f816902ca17442e78097023e030c0a5409783e207d408e81a3012e0f22064c4b302d60484092816f03e207d41e481a304fe098a018c53d030a05ec23a80570ace00c437c40c1830214f400383cb022e007c1ef8353030a013c0648131097a11c4235847d13120ce4060811f02d20412098c131030903260c2804f000e130423984c5131203240de842d103621bc03641818796007c1ef8185009e060426284c3097a11c423e85b30672262429780c102d2047a0c2c0510eda0b3c3b54181826205ee0c084c70d5504c60278425024e03240984117822e) (q (ReplayFast.packedGroup 6 0x17a413a40eb8f32032403680b1085a18f43f1889903621f4c1cd804b03ce0fea057c1a90f321abc0cf80e70c7a1f8c00f852b06ea1164057876d0152226c0cb40af8a5611641ba811d0f9e1d2c08382750bd21804394872b0cd6213c45581950842109c43d83ef0abe15a42e380af083e06d4340818d01d506a6357819f01ce0c6c058863d0fc622640d487d303630ffc29e83cf0b660bfc17e82e505aa1d642908077042201ec3b641a9802e14ac22c82b6833f02040e082f3054222a41cc419d85aa0efa00fc01f0fa5065e282817d0bd20f943d6419586ea14ac0ff418788e6030c2b3418185560a4c10e417b8a961292033c2d700cd05d6060816f0bfe26ea0b7c0f5103a114440283ff00e205b2021c493008503d60aa846b095a0a3c06f85d5055610fc19b806301ea106a0b6c01304b504b6146827301820b2409682f482cb0b940b2416b8ad60dd417789fc82d3124c0aa848d00c5055614982d701bd01c6038815482cb0bb419c4163844e03dc25140c184e603020afc2ab09350566127830500e5055e139830b06b1007e00f83ce82ab0c3c03d40f781ee09b20a6c28d05060b240a382bd01b607541214033806610aa0a5c2d10bd21154072860110c20aba0a4c32d086e25bc25083aa828f0a3416482be82630bb415e412d87020af2046c32d06660232036c06d0c1500f6063803d0fc9031e2f385e9005e1f0201ec6390c9200f426d40b788d60c3c411403d816e1aa406588150186031c01e852f04ba0c3c03d8805025a20a42cc859a825b1d8c02c403d816e1aa4065881501861d8c2f8803d100a0164414408d84e60bec0464121895a040c19c83930b06071416a40f38c7a0aca071c02507ed0036256833c8017175c2ed80050d5e0034140827f0a0203cc324848d0926002c32086390c8e20bc071801305ae156a079c00d04f609f400286af0c821924079806682230f343e540f38bae17442ed863909b6009416b855b06760cfc106899e81c709fc13e85d70ba20854124824706750036008800c816b110c3e5832f0fc9028e1d180df0735027e32387e4811b0fa4195842880b722a421440498372270a013c41d004e11d42704027883a016c1e183cb13120ffc02484e30a7a009c1be87e509c218e423984ad0965016e20e83ff009214842f284e3004a13a4010805b0c021ca4395885b109e02342c181c50726027c29e8026813f11d4234877b05162072046c02507fe242202dc3ff08ba112c3bd881d095a01ec17285b104820ce2024c04900420b5202cc52b08b2053444b40498092205427187f50ec6009402c85e3077a2014090852b08b20dd4300872b109e22ac21084270816103421c841e80b3012440a8025077a2014295845906ea047440e80df05560a4c03183d5094d0126249848d0fe20ff40108293028d01062d780258026007c010c6390fc9007e31980138006004c172801f0902123403d80530026007c24680250101007e00980250b4a15342d0800307fe0f7c3f882b90eba11bc348821d01c1004e1ef801301be0aac14980628027000c00f801309021214246834d09360cfc1be85d100421abc225804100920474371836f013202a402c805307fe11d41d9853705360a74133822880b3003c3b640498d5e0ce41ff851f0b66090403d84e10c821db40b883608083000c009848d069a121424d848106720084357844b081201041ff801f0102016428f85b3010a0904259807b00920b1c1f5405993920032010c7db06fa003c07140138e4a004c01080590aa2051c00183ff0b66007c1be800f0bce0ffc1b0830f0672010404283050966111c23786af02ae13841f58409099a14843008729040e26ea02cc53d000500c614682ed067500861ef806280270f7c2b880628007000c2b883df002600c43f8401380b2004c001820b003e157423d8481090a0d3424d804101be008418e88450bca24b422c87290e5626bc48a885b109e1ce41af837706e219042f083ef0c36134430286a30fb61eb40ec8144804317943b187f5100a1f0440e892d08b2149c3718409023a0e54394802101460f041b8891510b613444bd823f02b20a9c08880b480b3000c2ce805909e6123440a405980b600c6001857107be03ca009c0030ae2082c00f83df0b3a168401282d506a60164018808d00261fec2468a04811b073c35740138ae2082c00f83df0aba0c6402d82df0d220054009836d0d4e040c0d2838b0bee113202dc48d0d5d016640284f30f520d3418b809e80630b5417280250b06000c0af85710416007c1ef855d006201643ae4031925a1cac39c8459083a0d340a4831d0256186c04c84bb0b7a1da411f82e70f45000e07383df0006147c4a182d5087a051a001c55d003e016c09081310ff6057c02d83df02ca0f2c4c482ff0a82007c09880310296058c06f87fd0bce180439587390e621ca43fd811d0dc61574090800310f209ba001c91506f6008404c80df0ffa10243a987e9034a139c0d48169094210cc04686a30006181c23f868b0c360554183812c82d30cfc02085d10f620a7c10383210f91059600f805b026200c41ef814b02c6037c3fe85e70c021ca43fd86e3013210242ae812106262814240834d093601044e484cd05121ec43ce81a5040e0c943e4416380b604c43fd855d003e0484012815f8f3a016632080e08063) (ReplayFast.packedGroup 6 0x201401384da801310b40178105051e11ac256867d08b200c4354803d0c8e0634159400181ce005c014881d008e0a34004827b00aa1cb4000880508ea015c21287c3138e1c742ab84da80030e841ba839b0002079c2e082b5074e136a004c81d0012063c32381af056600cc4028057001e01c41be849e80670e843978301073600ca023c81d0896031c0828031007a011c402847500ae159c0ae872d0c8e0acc1ff82e506c1011e40e844b074214ac1ba839b0c02000439582c51156191c159830107ba0e8c26585db102d00c63e0807d06c6191c22b86e105662014290806c8053190400b401f87fe00c2002c0170d5e00140c180e7002e007c320846b095a191c159801301ea00a417282d500e60d4c05b402983121ad200fc0530d5e00a401786410c8e0acc0098805003e063c0e083e500960264464401f8a56112c2f3801e8053264c3208105103a112c32382b30052004e1308013099100a6402852b003f18042258301041e0efc0af8336802f01643f2801702d203ca00bc059008e00a400f876d002e1f6c22a805d0f3209ec0eb80af0281017600b80470fca0c74073856b00b2007c3b681af0c1608dc31e834f0fa61f8c28f806e80b300a40738017003e011c35787e50eda117420c879904f618f43f1805d095a025c29780eb00b21f4c234853f01f61dca02ec76d08ba10643cc827b0fb6017430487c5015f04b40808146808f113c11d87e3008e0554112409785d60b0a02ac28d015d011e357823b0fc6039c00b87e50ad600a43ed8097008d00a6014801f030a1eb43b680e70fca18f43f1816900aa14f4037c3ff002e124c246806e80ab1f6c07284550bd21f4c1cd819306021ca4335891500aa0ce4196815305520e540ea858c80ab12841878077086e14bc1ca80548053039c00b801f0eda06143d685e90d5e00a43e9845d0fca15ac05980a9025618f4372872b0fc6141429e83ff0a420b141f3838505aa099c2768221076a0f6c3ac40b381ce005c00f876d030a1eb42f486af00521f4c3f2863d0fc6025e29e83ff002e0d341aa806f81c61d6416b85ac80531f940c9872b06ea14ac22e856b03fd007e00f847100520a3406a830300de078c17684d301ba0f6409384c1067900a600f801701ce00a422780970f3203b441681410e5a010c260830b061a0ce204bc7ad0fca18f411987e300db0ffc16a803180e20d82014c7ad003e11c400b80e70fa614ac0148451089e27043cc8151006100a607387ad003e11c400b87db051e12b433e802900da00c600f8773006101b63ed826d01b61e6403682690c621a74335885b0e3e0cb409084148053113c00fc7e501ce005c2b586af003e00bc2258029008f112c204842d01ce1f4c1cd852b0c7a0dd43f1848912ed007e00f80170f5a0b2c3cc8047012e18f43f183ff001e0df4038811306c1025e0c384ad026e025c0a0882c812f12b4147827301be056419e40478d5e005c07387d30a5611640238059863a09542df816a808f1abc3e9863d0fc6007c3d682cb0f32039c00b856b008e1f6c1cd8059058a0f7416a83a9074607942e9882d067e0cec190830f0689016610482a50561015616283dd05aa13b41eb8758808f007c3d682cb0f32030c23986af0fa618f43f1845901ce14ac00b828f08d614cc0ab81a1024900a623a80570052106431e87990fc61f0c03887730a7d00a601486ae8067079c2c6401f8d5e1f9408e80170e96039c00f80590fa618f423a80570fc614f41ff80710df20d8429780b305ae0c4c264401f803e1f4c014c18701c21e6200fc0e70ad60474295837508b21ba430040178fca00a400b81c1003e00c40c280cf119201d401d80bf009a040c2318065012e1c4412f813500920ec4115403188e2032c44387ff09e214d414e83d90bae06f402184ad073e0b9a00fc017038200a407380310eda18f43f1889902d203ac01d87ad0066007a01dc0cf11920a3447e80bf0e2100ce1d0839b0fb60c042f384550c021ca448a866b01ca00cc1388947008e052a019c3a103821f141f6827307c208e4388832b065a100a018c47101961ffc443853507b218f402181bd02aa1f8a00bc02901ce1e6400b80d700621db4305863d0fc622640b480eb0fb61154300873310ee00ec10c82730f5a0a3406082c902ae0cf416b830105aa0c3c03b875900aa1f4a018c799005211c401880c9051a0354181806f04b2078c17682bd01ba00cc4f040318c7a1f8c00f80e70e961f3c3cc80d70c7a1f8c44c80eb005211c409887db060204543d680d50606078c17684d30061045600b84510c021cac39c88ab063609a44e581ab036604642af861909ca04543364119804a186c0ce85bd023213aa098c15504d503ae28f85210a560b5425a87d281af113c01440af83c604c2023c32d03aa0ce40cc858c8053039c357819f015e03ac31e87e31132011c0c2801f07ca13341f8827b051a1abc3b6845d015207041d0837500960d4c21387db0dba12b40aa83e3119221544e780d709d6008c014855d0daa248411740478c7a1f8c44c80e70d5e067c05780eb038217c43e9852b06ea116408e83e3105a1f1417b86090db615740ce84cd06a606541ca842d0812011c21083f50dae09dc2d84195823a1f6c13a828f095a11ac138818d0132109c32e843b0b910636173829d05ca175c06f411d8bce)))) (q (q (ReplayFast.packedGroup 6 0x17b40a9865f021a042400d81d903b60cc404d801d0d09008e007844e8023000c32080030ef600443d440138c82000a007c64900050016237806e800708ec3b6847d0fc6000c305805100421e64146808f04f6007c14c8013001e2064011814104e60b240a3812d000a0402011c05900fe0234011813c801f023c03a800f009a0222009c01f04f60a64063808f0052004a001c0170fc617943b6874b0f9e11f4015803b0d5e117440c87e5000602a4019822d06a6149c49686e30e521ccc39581c310b6197c427812b051e12b404a84270f66108c2b78563080e170c340844501b6042c08483a502e61424286823d0cdd00ce3b686af08fa0204063801f01ce018c1558077004a005c1ff803f0992017c29781710679000e00b87e308fa206401d86af00420204063801f009208b41a9892d0e5224541bf803308fa000a019c0170d5e24b4394866b003e179423e803300be01ac26585d30bb2176c19e8087067e0cb4047829f0b061eb40c8823f04e20ab439181c28093039c1a680628077005c01587e30eda11f43f2881901c60d4c04e87d302061f6c02487ad00ba0c74039879908fa007c01d4073802e05f43998877014e1f1c14880a10f89017640c844e8093005c0be8729122a0e5429385e50e9601e4051402b802e00ac3f180270eda01fc024836f0d5e11740548819079e08b411884268093005c3f1826101560084013847d00e600cc1a987d309961f9431f81030b5e025c3ed402b8fca18fc3f1802708fa0084055807f04c200ac1e78083010a0f1c2d7805d045e0b9417c821a80571f8c01080ab00fe020c24880648053021c190802b03be012419481a2802700a41798012815b11c406c4079802e245429385e5072a01e40728148814703942f68153086e006c0ed815b066901b6036899a8143171406080978b0608fa04ac1770ff1021601581b70065004e04285db0056004c1b6406d827e25ea00bc8c108fa01b400b4087812a0e62042c28101760eea036c8c108fa03cc04b82d507ba028c1ff80850192021a00bc0ad0142005c051806d09c1028e051809705aa034421e40a3858a025c16a80a2815b136c3f2409f86de00c202ec05d078e08d200bc47d1182005c159809f08fa2304056401787ba038c00b402180420aca056c0a1017e03cc00bc097015a0b5400b808702aa0e6a05fc0e301e5003e06980bf001d00062cc800081cf03f400040ad815a0002071c38300010386279800081bf260c00040dd90c6000206cc2db000102ae055800080d301a400040898112000206bc13b00010186030800081a3088c00040cf83a20002066c6a7000103260998000818f048c00040bd8cf6000205bc575000102d61e9800081670bc400040af852a0002050c3d10001025e1c8800081270b7c000408f82520002046c11b000102160978000810703fc000407f871a0002039c0d9000101be2be800080d706fc00040678e820002032c3890001017e505800080bb01ac000405b89ae000202cc3230001012e0b38000808f13f4000404583760002021c1cb000100fe29b8000806b0e1c000403389f20002018c4ff000100ae26c80008053050c000402784160002010c5390001007e0e48000802f0004162839106a202b416a84ed010d004e0e680cd053d003e21487108003003c0108000801f18cc000400d84fe0d9a000c00d0c920002006c81900010016147800c8003000400b801f0022002c00280290f521f0414680cf00ea00ac227800f028209cc16481470bbe02f4492848b06da024c17a400f8016015403a81070382002446484ad04da118c032803f085208ac041807f09650026146842f1191001600b801f05b2039c00085e900520014013831102f2136c0b4881d08aa0394004846f0a7a0ffc018852106fa18041dc8733008a26b2004c81d01ca115416c85e909b6002c08388050736064c18087290e6619ac48a86c1016a09cc004835b065a0cec19c8199058900261288035001d001600b801f0052000407380050026136a002c107001600443d4800502f217a416c880503261ca433584db02d2207400480b480630b5407183bc803f005c00f81828057016c3e8401f8002005c0738033031e058c018817f0056191c15986410f8200bc03380c11376053c41f872b048a007a015c017006600c40bf805f0002058c0c780e700521fd43e0802f01ee113c32382b304c2004c0338805073605bc060852b091226ec30081750e521ccc0d281ab0366216c43b802b12ae051411f80a10b9900ce0008471019614d41ec812700861cb42608293061a0ce419f808504961ac444881f901c608a2018c017059e0a8c00080e7006601f4323808f04d20acc34e866b10b619040188047103a1144033801f803e2012023c5e904da214409040338002005c07380290f52009c32382b3002600cc08180f506a60b52019c8050a561d8c3fa8647056609a402f82cf0bd20a8c40e839b08a20c0430089cb0e521ccc0d581b30cd61a7c43b82910142195c38d80330f96044410981d507f613340ed823f094a05ec3ab403380660c2c1828073080a05b2019c339061e12fc0b64027889e0002007c49b058a0b541ee84ed07ae0b82004c45301ca078404683e9072a02640a989a8800b0bcc06883ba8003005c02980050d5e005c0738001085a00bc01481050012) (ReplayFast.packedGroup 5 0x245443b86cb12ca193c33086ef000a01b41b7847b01c200c2003c01b0c92003c00380110565004e001846b051e03c2008c009002201fa007c01301320acc00d818f0c92003c03e86390047000c00b800d0bca00bc00c844b06ae211c30087290e66053443b864112ae1f2a009c2b3001e004c00b800d0006192431c818f0bca00bc06b80190812112c1ab88470c020f041ca8729094224540b2897b0e5a036c08f804f0a01004e00782b30026000c01080d70e22013c059825d0a5e1cb427b4013800600243f2800f0566008401780d7085a18d4388828d009e02cc297826505d6057428884770bb602da007c00f04c601f400d8649001a005c31c834b05660084009818b008a006400e86410fea1f0440282690a4e116449682cd13961ca43998731004606b4335891510ee1b2c40e8039014a10241ca80e908621bc44b283f30cc211ec00280e1013d006600180710a5e00942644013802e0034010863906960acc2f28013003a190440287f50f821c742938459125a0b3413480190086272c39487330e62069c48a88770d9600e405286f112ca1984011881d072a0014036836f08f6024c018402382aa13a200ec017001a00dc3a9866b1361004e001847500ae004c28d401b80120202009c003009e11d401a86f8801f0acc00780030042098403f80d701f20d9a007c0090566009c010826100fe23040078011827a0232007c003002e02ac027802d076e07f2006c6af0013002400180cb118202b2004c0090c8e01f4001801711820acc0718353001a031400488e7017202640c7841d001e1cdc40280d70f82214c31c883f02061cac1fc881c801b0024323800311820acc246800908e2008400681a5008a010c03e87270856019400886410f820c0c12e858b0081004600b88c10566038c1a98009031e043c41f872b001e20141fc863902062072007c6410013000c00b80af06a600243cc88c10fca003c04c80c501aa098c3d684f50c6620fc081872b07f21f6a007c7990fca003c31e800d85660084006400f8006230423887e50086003c3d689e1060618cc02a400f802e000c46081a508da1f9405783530012149c4e5863308a2045a006c0031182123423880df019a01943a4400b802e000c15980bd019e007c010800101ba003402340098006005c05787d2800b00141d68467035a007414b4005820e000e00280030c820242002c00500a6000a002c0030306003c001800b0026001422a848d103a000c23e828f0826040c24981610302016a002c0170006008c009800b001e004423e801f000a0d4c0818009002e05e4402881d0a4e05f41ca87630fea1f04394873301ca)) (q (ReplayFast.packedGroup 3 0x1a41b3863f04ba14bc00a84ab004d006e002801b0566191c00284150037006405a807f003a0d9a002c0050c8e006a00bc14d002d000e01e80028053030c001402780f6000a012c02f0005008e0308002803b000c0678016803302f400140138b0a000a006c86d0019002600480668023012c001400f88960032003c525002d0016001800f0566006c0c78649000a03bc143807d0c720034001828d004602640588055057e11cc175864d023d001600d8649031e003c003836300fa005c006863901160acc2f2802100320d4c320801d00261fd43e08805103a09a42938459125a0e5448b87290e661cc40d281a7035a) (q (ReplayFast.packedGroup 2 0x26400f878f0002001c00d87e5028218cc00680170dad000e00181050c7a0006002801f0032006c15980210016037c00e8029000200240238011004601a41b3819b0a5e09fc45480150282185c09c82f508fa0c12001c0030c8e08ec001c2b30036001400c801f0042037c00e800b0002002402380030046) (ReplayFast.packedGroup 0 0x10c8e0014001808f004a004c00c871103be00443e9800f0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483656 : (runProg 6 (evenMask 217) (s2483656,get4 s2483656 0) p2483656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h96 h110 h122 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483656 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4108,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1021 84) u92 92),Z2055,(R u60 (R Z3076 u58 58) 60)⟩,⟨(R u71 Z366 71),(R u121 Z1271 121),(R u110 (R u101 Z2304 101) 110),Z3433⟩,⟨Z541,Z1505,Z2594,Z3780⟩,⟨Z791,Z1751,(R Z2805 u126 126),Z3962⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1097,(R (R Z2138 u46 46) u58 58),Z3253⟩,⟨Z446,(R (R Z1340 u92 92) u122 122),Z2382,Z3566⟩,⟨(R Z595 u92 92),Z1532,(R u60 Z2649 60),Z3835⟩,⟨(R u65 Z856 65),Z1818,Z2886,Z4025⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),Z2220,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z477,(R Z1391 u92 92),(R u110 Z2465 110),Z3619⟩,⟨Z652,Z1597,Z2700,Z3902⟩,⟨(R u84 Z901 84),(R u101 Z1891 101),(R u57 Z2925 57),(R Z4048 u126 126)⟩⟩,⟨⟨Z285,(R u84 Z1221 84),(R u60 Z2243 60),Z3351⟩,⟨Z499,Z1472,Z2537,Z3715⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1672 1) 37),Z2760,Z3928⟩,⟨(R u84 Z947 84),(R u110 (R u101 Z1940 101) 110),Z2999,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨Z386,(R u121 Z1279 121),(R u101 Z2317 101),Z3443⟩,⟨Z569,Z1510,Z2615,Z3786⟩,⟨Z802,Z1755,Z2834,Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4156 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1120,(R u110 Z2161 110),(R Z3259 u128 128)⟩,⟨Z453,Z1362,Z2411,Z3572⟩,⟨Z602,(R (R Z1550 u96 96) u126 126),(R u60 Z2658 60),Z3858⟩,⟨Z871,Z1834,Z2898,(R Z4032 u126 126)⟩⟩,⟨⟨Z159,(R u71 Z1171 71),Z2225,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z481,Z1397,(R Z2486 u128 128),Z3656⟩,⟨(R u110 Z687 110),(R Z1602 u96 96),(R u37 Z2714 37),Z3908⟩,⟨(R u84 Z905 84),(R u101 Z1899 101),(R (R u57 Z2929 57) u58 58),Z4053⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1239 57),Z2254,Z3359⟩,⟨Z512,Z1487,Z2553,Z3722⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1698 65) 101),Z2770,Z3942⟩,⟨Z969,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3003 57) 60),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨(R u65 Z418 65),(R Z1311 u58 58),(R u110 Z2362 110),Z3488⟩,⟨Z573,Z1514,Z2639,Z3818⟩,⟨(R u1 Z830 1),Z1763,Z2841,Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1126,Z2191,Z3263⟩,⟨Z459,Z1366,Z2418,Z3579⟩,⟨Z626,Z1559,Z2679,Z3863⟩,⟨Z883,Z1854,(R Z2909 u128 128),Z4038⟩⟩,⟨⟨(R u84 Z183 84),Z1182,(R u60 Z2231 60),Z3321⟩,⟨Z485,(R u60 Z1404 60),(R u57 Z2499 57),Z3689⟩,⟨Z699,(R u64 Z1613 64),(R u101 Z2734 101),Z3914⟩,⟨Z910,(R u37 Z1912 37),(R u121 Z2938 121),(R Z4066 u96 96)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),Z2262,Z3385⟩,⟨Z523,Z1497,(R Z2566 u58 58),Z3753⟩,⟨Z758,Z1723,Z2780,Z3952⟩,⟨(R u84 Z1002 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121),Z4090⟩⟩⟩,⟨⟨⟨⟨Z35,Z4142,Z35,Z35⟩,(R Z1073 u69 69),(R u121 Z2106 121),(R u64 Z3160 64)⟩,⟨Z440,(R (R Z1336 u92 92) u122 122),(R u110 Z2373 110),Z3506⟩,⟨Z581,Z1518,Z2644,Z3824⟩,⟨(R u65 Z847 65),Z1799,Z2855,(R Z4019 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1135 7),Z2203,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z470,Z1384,Z2434,Z3613⟩,⟨Z641,Z1591,(R u84 Z2686 84),Z3874⟩,⟨(R u84 Z892 84),Z1869,(R u57 Z2921 57),Z4043⟩⟩,⟨⟨Z189,(R u84 Z1209 84),(R u60 Z2237 60),Z3328⟩,⟨Z490,(R u60 Z1413 60),(R u121 Z2523 121),Z3708⟩,⟨(R u7 Z723 7),(R u64 Z1624 64),(R u101 Z2746 101),Z3922⟩,⟨Z932,(R u110 (R u101 Z1936 101) 110),(R u121 Z2942 121),(R Z4070 u96 96)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1254 57),(R Z2273 u124 124),Z3424⟩,⟨Z531,Z1501,(R Z2589 u122 122),Z3763⟩,⟨Z770,Z1728,Z2792,Z3956⟩,⟨(R (R u84 Z1017 84) u92 92),Z2049,(R u121 Z3040 121),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1022 84) u92 92),Z2056,Z3105⟩,⟨(R u71 Z367 71),(R u121 Z1274 121),(R u110 (R u101 Z2307 101) 110),Z3434⟩,⟨Z544,Z1506,Z2597,Z3782⟩,⟨Z795,Z1752,Z2806,Z3964⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4148,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1098,(R (R Z2140 u46 46) u58 58),Z3255⟩,⟨Z447,Z1341,Z2395,Z3568⟩,⟨(R Z596 u92 92),Z1534,Z2650,Z3840⟩,⟨Z859,Z1821,Z2888,Z4026⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),Z2221,(R u64 Z3280 64)⟩,⟨Z478,(R Z1392 u92 92),(R u110 Z2472 110),Z3620⟩,⟨(R Z675 u46 46),Z1598,(R u37 Z2703 37),Z3904⟩,⟨(R u84 Z902 84),(R u101 Z1892 101),(R u57 Z2926 57),Z4049⟩⟩,⟨⟨Z287,Z1224,Z2250,Z3352⟩,⟨Z500,Z1474,Z2541,Z3716⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),Z2762,(R Z3935 u126 126)⟩,⟨(R u84 Z948 84),(R u101 Z1941 101),(R u60 (R u57 Z3000 57) 60),(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4128 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R u57 Z2070 57),(R u57 Z3123 57)⟩,⟨Z387,(R u121 Z1280 121),(R u101 Z2320 101),Z3446⟩,⟨Z570,Z1511,Z2616,Z3789⟩,⟨Z811,Z1758,Z2836,Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4160 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1121,(R Z2167 u122 122),(R Z3260 u128 128)⟩,⟨Z455,Z1363,Z2412,Z3574⟩,⟨Z605,(R (R Z1552 u96 96) u126 126),(R u60 Z2661 60),Z3859⟩,⟨Z873,Z1839,Z2901,Z4033⟩⟩,⟨⟨(R Z162 u20 20),(R u71 Z1172 71),(R u60 Z2226 60),(R u64 Z3284 64)⟩,⟨Z482,(R u60 Z1398 60),Z2488,Z3658⟩,⟨(R u110 Z688 110),(R Z1603 u96 96),(R u37 Z2716 37),(R Z3909 u96 96)⟩,⟨(R u84 Z906 84),(R u101 Z1901 101),(R u121 Z2935 121),(R Z4063 u126 126)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),Z2256,Z3375⟩,⟨Z515,Z1494,(R Z2562 u58 58),Z3724⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1703 65) 101),Z2771,Z3943⟩,⟨(R u84 Z997 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1067,(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨(R u65 Z424 65),(R Z1312 u58 58),(R u110 Z2366 110),Z3500⟩,⟨Z574,Z1515,Z2641,Z3820⟩,⟨(R u65 Z840 65),Z1765,Z2843,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4167 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1127,Z2193,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z460,Z1378,Z2420,Z3589⟩,⟨Z628,Z1560,(R u84 Z2680 84),Z3864⟩,⟨Z884,Z1865,(R Z2910 u128 128),Z4040⟩⟩,⟨⟨(R u84 Z184 84),Z1184,Z2232,Z3322⟩,⟨Z486,Z1406,(R u57 Z2503 57),Z3690⟩,⟨Z705,(R u64 Z1616 64),(R u101 Z2736 101),Z3915⟩,⟨Z915,(R u101 Z1932 101),(R u121 Z2939 121),(R Z4067 u96 96)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1250 57),Z2264,Z3386⟩,⟨Z525,Z1498,Z2573,Z3754⟩,⟨Z759,Z1724,Z2783,Z3953⟩,⟨(R u84 Z1006 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4143,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1075 u69 69),Z2112,(R (R Z3183 u46 46) u58 58)⟩,⟨Z441,(R (R Z1337 u92 92) u122 122),(R (R u110 Z2378 110) u126 126),Z3534⟩,⟨Z583,Z1519,Z2645,Z3825⟩,⟨(R u65 Z849 65),Z1813,Z2858,Z4021⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1139 7),Z2217,(R u64 Z3274 64)⟩,⟨Z472,(R Z1388 u92 92),Z2435,Z3614⟩,⟨(R Z647 u69 69),Z1592,(R u84 Z2689 84),Z3875⟩,⟨(R u84 Z894 84),Z1870,(R u57 Z2922 57),Z4044⟩⟩,⟨⟨Z247,Z1212,Z2238,Z3333⟩,⟨Z493,Z1447,(R u121 Z2525 121),Z3710⟩,⟨(R u7 Z725 7),Z1627,Z2748,Z3923⟩,⟨Z935,(R u101 Z1937 101),(R u121 Z2943 121),(R Z4071 u96 96)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1265 121),Z2276,Z3425⟩,⟨Z535,Z1502,Z2590,Z3775⟩,⟨Z775,Z1729,Z2795,(R Z3958 u126 126)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2051,(R u121 Z3041 121),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,Z2057,(R u57 Z3110 57)⟩,⟨(R u71 Z368 71),(R u121 Z1276 121),(R u110 (R u101 Z2310 101) 110),Z3437⟩,⟨Z545,Z1507,Z2604,Z3783⟩,⟨Z797,Z1753,Z2830,(R Z3965 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4151 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1102,(R Z2141 u58 58),Z3257⟩,⟨Z450,Z1349,Z2404,Z3569⟩,⟨(R Z597 u92 92),Z1543,(R u60 Z2652 60),Z3841⟩,⟨Z864,Z1822,Z2889,Z4028⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2222,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z479,Z1393,(R u110 Z2474 110),Z3645⟩,⟨(R Z678 u46 46),(R Z1600 u96 96),(R u37 Z2710 37),Z3905⟩,⟨(R u84 Z903 84),(R u101 Z1895 101),(R u57 Z2927 57),(R Z4050 u96 96)⟩⟩,⟨⟨Z290,(R u84 Z1227 84),Z2251,Z3353⟩,⟨Z503,Z1477,Z2548,Z3718⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),Z2766,(R Z3936 u126 126)⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3001 57) 60),(R (R Z4077 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4129 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨(R u1 Z389 1),Z1288,(R u110 Z2356 110),Z3452⟩,⟨Z571,Z1512,Z2618,Z3791⟩,⟨(R u1 Z814 1),Z1760,Z2837,(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1123,Z2170,(R Z3261 u128 128)⟩,⟨Z456,Z1364,Z2414,Z3577⟩,⟨(R Z620 u5 5),Z1553,Z2674,Z3861⟩,⟨Z881,Z1842,(R Z2906 u128 128),(R Z4035 u96 96)⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1174 71),Z2227,Z3317⟩,⟨Z483,Z1400,(R u57 Z2490 57),Z3663⟩,⟨(R u110 Z696 110),(R Z1604 u96 96),(R u101 Z2729 101),(R Z3910 u96 96)⟩,⟨Z907,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4064⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1244 57),Z2258,Z3382⟩,⟨Z519,Z1495,(R Z2563 u58 58),Z3739⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1704 65) 101),Z2772,(R Z3945 u96 96)⟩,⟨(R u84 Z999 84),(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4138 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1070 u69 69),(R u121 Z2100 121),(R u121 Z3149 121)⟩,⟨(R u65 Z431 65),(R Z1313 u58 58),(R u110 Z2368 110),Z3501⟩,⟨Z576,Z1516,Z2642,Z3821⟩,⟨(R u65 Z843 65),Z1773,Z2845,Z4017⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1128,Z2194,(R u64 Z3267 64)⟩,⟨Z467,Z1379,Z2427,Z3591⟩,⟨Z631,Z1577,(R u84 Z2683 84),Z3866⟩,⟨(R Z887 u20 20),Z1867,(R Z2911 u128 128),Z4041⟩⟩,⟨⟨(R u84 Z186 84),Z1196,(R u60 Z2233 60),Z3323⟩,⟨Z487,(R u60 Z1407 60),(R u121 Z2516 121),Z3696⟩,⟨(R u7 Z716 7),(R u64 Z1619 64),(R u101 Z2742 101),Z3916⟩,⟨Z917,(R u110 (R u101 Z1933 101) 110),(R u121 Z2940 121),(R Z4068 u96 96)⟩⟩,⟨⟨Z334,(R u57 Z1251 57),Z2267,Z3388⟩,⟨Z526,Z1499,Z2577,Z3756⟩,⟨Z764,Z1726,Z2786,Z3954⟩,⟨(R u84 Z1008 84),Z2011,(R u121 Z3038 121),(R Z4099 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4145 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,Z2117,Z3211⟩,⟨Z443,(R (R Z1338 u92 92) u122 122),(R (R u110 Z2380 110) u126 126),Z3563⟩,⟨Z587,Z1520,Z2646,Z3830⟩,⟨(R u65 Z851 65),Z1814,Z2859,Z4022⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1148 7),Z2218,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z473,(R Z1389 u92 92),(R u110 Z2462 110),Z3615⟩,⟨(R Z649 u69 69),Z1594,(R u84 Z2692 84),Z3876⟩,⟨Z895,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4045⟩⟩,⟨⟨(R Z270 u5 5),(R u84 Z1215 84),(R u60 Z2239 60),Z3337⟩,⟨Z496,Z1468,(R u121 Z2529 121),Z3712⟩,⟨(R u71 Z736 71),Z1659,Z2753,Z3924⟩,⟨(R Z938 u20 20),(R u101 Z1938 101),(R u121 Z2944 121),(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1268 121),(R u37 Z2291 37),Z3427⟩,⟨Z538,Z1503,(R Z2591 u122 122),Z3776⟩,⟨Z785,Z1732,(R Z2801 u126 126),Z3959⟩,⟨(R u84 Z1019 84),Z2052,(R u64 (R u60 Z3057 60) 64),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4113,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,Z2064,(R u57 Z3111 57)⟩,⟨(R u71 Z369 71),(R u121 Z1277 121),(R u110 (R u101 Z2311 101) 110),Z3439⟩,⟨Z546,Z1509,Z2610,Z3784⟩,⟨Z799,Z1754,Z2833,(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1113,(R (R Z2143 u46 46) u58 58),(R Z3258 u128 128)⟩,⟨Z452,Z1355,Z2406,Z3570⟩,⟨(R Z598 u92 92),(R (R Z1549 u96 96) u126 126),(R u60 Z2655 60),Z3854⟩,⟨Z869,Z1828,Z2897,Z4030⟩⟩,⟨⟨Z156,(R u71 Z1169 71),Z2223,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z480,Z1395,(R u110 Z2476 110),Z3653⟩,⟨(R u110 Z685 110),(R Z1601 u96 96),(R u37 Z2712 37),Z3906⟩,⟨(R u84 Z904 84),(R u101 Z1898 101),(R u57 Z2928 57),Z4052⟩⟩,⟨⟨Z293,Z1235,Z2253,Z3357⟩,⟨Z509,Z1485,Z2551,Z3721⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),Z2768,Z3938⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3002 57) 60),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R u57 Z2076 57),(R u121 Z3142 121)⟩,⟨(R u1 Z398 1),(R Z1310 u58 58),(R u110 Z2359 110),Z3458⟩,⟨Z572,Z1513,Z2620,Z3792⟩,⟨(R u1 Z823 1),Z1761,Z2839,Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4163 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1125,Z2183,(R Z3262 u128 128)⟩,⟨Z458,Z1365,Z2415,Z3578⟩,⟨(R Z621 u5 5),Z1554,(R u84 Z2677 84),Z3862⟩,⟨Z882,Z1843,(R Z2907 u128 128),Z4037⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1175 71),(R u60 Z2229 60),Z3319⟩,⟨Z484,(R u60 Z1401 60),(R u57 Z2497 57),Z3665⟩,⟨(R u110 Z697 110),(R u64 Z1610 64),(R u101 Z2732 101),Z3913⟩,⟨Z908,Z1905,(R u121 Z2937 121),(R Z4065 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1245 57),Z2260,Z3384⟩,⟨Z522,Z1496,(R Z2565 u58 58),Z3752⟩,⟨Z754,Z1712,Z2773,Z3948⟩,⟨(R u84 Z1000 84),(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z436,(R Z1314 u58 58),(R u110 Z2370 110),Z3505⟩,⟨Z577,Z1517,Z2643,Z3823⟩,⟨(R u65 Z845 65),Z1787,Z2847,Z4018⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1132 7),Z2195,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z469,Z1381,Z2432,Z3610⟩,⟨Z635,Z1590,Z2685,Z3868⟩,⟨(R u84 Z891 84),Z1868,(R u57 Z2920 57),Z4042⟩⟩,⟨⟨(R u84 Z187 84),Z1197,(R u60 Z2235 60),Z3327⟩,⟨Z488,(R u60 Z1410 60),(R u121 Z2519 121),Z3707⟩,⟨(R u7 Z722 7),(R u64 Z1622 64),(R u101 Z2745 101),Z3920⟩,⟨Z930,(R u101 Z1934 101),(R u121 Z2941 121),(R Z4069 u96 96)⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1253 57),(R Z2270 u124 124),Z3390⟩,⟨Z529,Z1500,(R Z2588 u122 122),Z3757⟩,⟨Z769,Z1727,Z2791,Z3955⟩,⟨(R u84 Z1012 84),Z2035,(R u121 Z3039 121),(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1089,Z2126,Z3251⟩,⟨Z444,(R Z1339 u122 122),(R (R u110 Z2381 110) u126 126),Z3564⟩,⟨(R Z593 u92 92),Z1531,Z2647,Z3833⟩,⟨(R u65 Z853 65),Z1817,Z2862,Z4024⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1158 71),Z2219,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z476,(R Z1390 u92 92),(R u110 Z2463 110),Z3616⟩,⟨(R Z651 u69 69),Z1595,(R Z2694 u124 124),Z3881⟩,⟨Z899,(R u101 Z1889 101),(R u57 Z2924 57),Z4046⟩⟩,⟨⟨Z284,(R u84 Z1220 84),(R u60 Z2242 60),Z3339⟩,⟨Z497,Z1469,(R u121 Z2532 121),Z3713⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),Z2758,Z3926⟩,⟨(R u84 Z945 84),(R u110 (R u101 Z1939 101) 110),(R (R u121 Z2945 121) u122 122),(R Z4073 u96 96)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1270 121),(R Z2299 u46 46),Z3432⟩,⟨Z540,Z1504,(R Z2593 u122 122),Z3778⟩,⟨Z788,Z1750,(R Z2804 u126 126),Z3961⟩,⟨(R (R u84 Z1020 84) u92 92),Z2054,(R u64 (R u60 Z3059 60) 64),Z4107⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483656 ok2483656)
