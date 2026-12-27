import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131952670539816) (lf 286739) (lf 286739)) (lf 11879702701) (lf 119311441764553) (lf 8523849851)) (node (node (lf 116558702772373) (lf 14362992726) (lf 116558702772373) (lf 116558702772373)) (lf 33539064504349) (lf 53332690034775) (lf 3178785)) (node (lf 6375596059) (lf 125908377247941) (lf 66528037642343) (lf 3375457)) (node (lf 96218610196643) (lf 62128917192781) (lf 9298240007367613317292) (lf 12214919222))) (node (node (node (lf 92919001391241) (lf 109963242962996) (lf 92919001391241) (lf 92919001391241)) (lf 3959840803) (lf 123709622395033) (lf 16980476124)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 103916399599773) (lf 140202699579551) (lf 3522869)) (node (lf 53328528793629) (lf 99135754527527676485877828) (lf 136904835915977) (lf 3285391)) (node (lf 128104984289447) (lf 5839167571) (lf 9372022478413690945710) (lf 16107233392))) (node (node (node (lf 1302663) (lf 13893025846) (lf 1302663) (lf 1302663)) (lf 34638307680279) (lf 53332555817045) (lf 17114579134)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 12819325111) (lf 123709890896033) (lf 3408201)) (node (lf 15100813465) (lf 1925325) (lf 1925227) (lf 3408249)) (node (lf 90673421238059478307602444) (lf 103367511432038939215151126) (lf 132507057660081) (lf 117657945423896))) (node (node (node (lf 5570256915) (lf 139650460008506) (lf 5570256915) (lf 5570256915)) (lf 8120606761) (lf 139103053766869) (lf 3162383)) (node (lf 85837127663781805736230924) (lf 104466222547104) (lf 15638241477) (lf 3424597)) (node (lf 95119098552483) (lf 15906480325) (lf 68726792233005) (lf 3383707)) (node (lf 12819243183) (lf 66526963769431) (lf 8121147495) (lf 131951865233436)))) (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (lf 11879686313) (lf 136904298930391) (lf 8523833451)) (node (node (lf 47830836387863) (lf 1867983) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860061) (lf 69825498701855) (lf 3326247)) (node (lf 10805829787) (lf 56630687899719) (lf 66527500754985) (lf 3490145)) (node (lf 127005338443943) (lf 62127843385361) (lf 69826572574823) (lf 13422878792))) (node (node (node (lf 900803498022609030) (lf 117659824472116) (lf 900803498022609030) (lf 900803498022609030)) (lf 3557072917) (lf 8265118743802991411352) (lf 139104060407996)) (node (node (lf 2214797333) (lf 139652339056726) (lf 2214797333) (lf 2214797333)) (lf 12684992669) (lf 1843297) (lf 3522875)) (node (lf 53328528744465) (lf 128106595147973) (lf 132506789388489) (lf 3408241)) (node (lf 1044931881915957384) (lf 5839151123) (lf 62129722695761) (lf 17046757502))) (node (node (node (lf 927837191354318982) (lf 15302311990) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465886920854) (lf 68725718605853) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 138554572243056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819292335) (lf 1013431976714764448) (lf 3162443)) (node (lf 11208532131) (lf 128657491869900) (lf 16040960235) (lf 3506553)) (node (lf 130304812884109) (lf 122609976533143) (lf 8892402629997261095088) (lf 131951596797976))) (node (node (node (lf 46730922074131) (lf 13422420040) (lf 46730922074131) (lf 46730922074131)) (lf 1531963) (lf 139103322218701) (lf 3293455)) (node (lf 103914386137229) (lf 12752126112) (lf 1892455) (lf 3408215)) (node (lf 125906229436579) (lf 15906480269) (lf 139104127639725) (lf 3506559)) (node (lf 16040452267) (lf 66526426882073) (lf 8523800663) (lf 98967321215016)))) (node (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 11879653521) (lf 136903762043033) (lf 8255135803)) (node (node (lf 84023517546408279781031942) (lf 17047347326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723570745373) (lf 105785658228184424664121374) (lf 3457325)) (node (lf 10671579287) (lf 127008023060679) (lf 62129453998121) (lf 3408231)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 110620845065368920025317422) (lf 14362001415))) (node (node (node (lf 24740957888517) (lf 131953475846196) (lf 24740957888517) (lf 24740957888517)) (lf 12617949332) (lf 1794139) (lf 14093884496544902529118)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 9298010295745849426076) (lf 12986944728738332016672) (lf 3547567)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 128108474212521) (lf 3506545)) (node (lf 58827831877675) (lf 12544200349672429731860) (lf 13577312605488510795824) (lf 98966247473176))) (node (node (node (lf 5436219409) (lf 138550679928886) (lf 5436219409) (lf 5436219409)) (lf 104465886920854) (lf 68725987057741) (lf 3285391)) (node (node (lf 119857371906203) (lf 139654889193596) (lf 119857371906203) (lf 119857371906203)) (lf 17114325151) (lf 1892581) (lf 3342667)) (node (lf 1368227) (lf 6241755205) (lf 1925291) (lf 3375485)) (node (lf 3288719399) (lf 118761685827734) (lf 1007735) (lf 92369446043676))) (node (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 855787295844155546) (lf 139103053652125) (lf 3277079)) (node (lf 6936696433977169445004) (lf 680003) (lf 13208400238713586106406) (lf 3539287)) (node (lf 125906229502117) (lf 909391) (lf 139104396091597) (lf 10470088732)) (node (lf 1450033) (lf 66526426865737) (lf 7986667575) (lf 109962437656616)))) (node (node (node (node (lf 1630343) (lf 139649520484396) (lf 1630343) (lf 1630343)) (lf 8855234388183685070992) (lf 136903762026697) (lf 1711436586065559612)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 16980091067) (lf 123710025195679) (lf 3375413)) (node (lf 14966579351) (lf 44535120453701) (lf 128108608659625) (lf 3441003)) (node (lf 3288670247) (lf 132506252353681) (lf 140203907735727) (lf 1867783))) (node (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 14967087323) (lf 14093884494345342271550)) (node (node (lf 972865490711134356) (lf 16644866168) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823216705567) (lf 123710025212065) (lf 3227975)) (node (lf 10805813393) (lf 876635) (lf 136904835670185) (lf 3473779)) (node (lf 102816082649251) (lf 120960776315028) (lf 132507192107217) (lf 109961363914776))) (node (node (node (lf 11879456905) (lf 15302344762) (lf 11879456905) (lf 11879456905)) (lf 3691323417) (lf 68725718556701) (lf 3416479)) (node (lf 51131384602653) (lf 9371806279240076607646) (lf 1892515) (lf 3342673)) (node (lf 29140078338083) (lf 100344827939109294114897932) (lf 68726792478765) (lf 3473789)) (node (lf 4228243495) (lf 48934106603593) (lf 1007667) (lf 102265050841116))) (node (node (node (lf 46732801122309) (lf 136352864600136) (lf 46732801122309) (lf 46732801122309)) (lf 103366643761306) (lf 9298167940976811278492) (lf 3195163)) (node (lf 2214846487) (lf 11953832472922519257092) (lf 16040911015) (lf 3277151)) (node (lf 56628003282983) (lf 1958095) (lf 9298240007368016167084) (lf 11543830572)) (node (lf 62125695672337) (lf 53332287234073) (lf 2040024) (lf 117659019165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136350717116456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702697) (lf 136903762043093) (lf 8389615723)) (node (node (lf 116560313417877) (lf 15033172047) (lf 116560313417877) (lf 116560313417877)) (lf 68723570860085) (lf 69825498701915) (lf 3211553)) (node (lf 4228112407) (lf 125358017413317) (lf 62129454243913) (lf 3408225)) (node (lf 100616656707747) (lf 53331750395921) (lf 1957999) (lf 12482723847))) (node (node (node (lf 110511187435657) (lf 12080242740) (lf 110511187435657) (lf 110511187435657)) (lf 3959840787) (lf 136904298930329) (lf 16980476092)) (node (node (lf 1677910037) (lf 131955757547606) (lf 1677910037) (lf 1677910037)) (lf 12685058221) (lf 8265145767599913156766) (lf 3359031)) (node (lf 53328528793625) (lf 99135754527523827993837576) (lf 136904835915945) (lf 3309935)) (node (lf 792726454291169416) (lf 6107603027) (lf 1974385) (lf 16643981319))) (node (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 68725987057755) (lf 140203706269886)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 12819325103) (lf 123709622460577) (lf 3424585)) (node (lf 15100813457) (lf 1794255) (lf 7449976939) (lf 3424633)) (node (lf 97318390292621) (lf 103367511405016791359471638) (lf 132506789224625) (lf 123155503644696))) (node (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8120606745) (lf 139103053766813) (lf 3211535)) (node (lf 121506572230805) (lf 12752224432) (lf 130307766132901) (lf 3473749)) (node (lf 99517145063587) (lf 13758931085) (lf 132507057873125) (lf 3408255)) (node (lf 16040468655) (lf 53332287348761) (lf 8121147479) (lf 138548935098396)))) (node (node (node (node (lf 4630683653) (lf 100067101294636) (lf 4630683653) (lf 4630683653)) (lf 132503030833321) (lf 123709622509721) (lf 8523833435)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 33538661785629) (lf 69825364451415) (lf 3522857)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 57731273269289) (lf 3514795)) (node (lf 127005875314855) (lf 62128917192721) (lf 69826572574767) (lf 1695879))) (node (node (node (lf 900812294115631238) (lf 123157382692916) (lf 900812294115631238) (lf 900812294115631238)) (lf 11363464594523139899412) (lf 9150593986187843240088) (lf 2089087)) (node (node (lf 2214797321) (lf 15302656096) (lf 2214797321) (lf 2214797321)) (lf 16980091053) (lf 12986944728738600517712) (lf 3211583)) (node (lf 10625473221738958618640) (lf 114912455614601) (lf 132506789388457) (lf 3441009)) (node (lf 1044931881915941000) (lf 102157552558725185994768402) (lf 13577312605488510992464) (lf 85772107743256))) (node (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 12752183462) (lf 53332555767885) (lf 3195139)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 12819292319) (lf 1013431976714698912) (lf 3195211)) (node (lf 11476967587) (lf 5436448837) (lf 1941739) (lf 3539321)) (node (lf 6936768500368374268044) (lf 122060287959238) (lf 1085498367919390896) (lf 136349643374616))) (node (node (node (lf 46731190509587) (lf 13893173320) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550665770) (lf 123709890863261) (lf 3326223)) (node (lf 121506572181645) (lf 12617908384) (lf 61029942616135) (lf 3424599)) (node (lf 99517413531813) (lf 663631) (lf 139104396091621) (lf 3539327)) (node (lf 12819226791) (lf 53332287332425) (lf 8523800631) (lf 100066832859176)))) (node (node (node (node (lf 1122439) (lf 15302230060) (lf 1122439) (lf 1122439)) (lf 16174686377) (lf 123709622493385) (lf 2072701)) (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 12685107381) (lf 105785658223678075989245982) (lf 3522861)) (node (lf 12819095707) (lf 1035941177416278150) (lf 66527500509225) (lf 3424615)) (node (lf 8486322024707295297670) (lf 132506252353737) (lf 140203907735787) (lf 14362402902))) (node (node (node (lf 42334217805837) (lf 136351522422836) (lf 42334217805837) (lf 42334217805837)) (lf 12148048020) (lf 6376104027) (lf 14093884496544902529086)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 1564735) (lf 12986944727638820388896) (lf 3178821)) (node (lf 15100813471) (lf 8560262138234951729288) (lf 136905372803273) (lf 3539313)) (node (lf 10994736874783114616866) (lf 12544182333624451366932) (lf 13577312605488242360368) (lf 100065759117336))) (node (node (node (lf 10805715085) (lf 139650191573046) (lf 10805715085) (lf 10805715085)) (lf 3691421737) (lf 53332555702301) (lf 3293443)) (node (lf 119859250970779) (lf 140200551866551) (lf 1925349) (lf 3440973)) (node (lf 1400995) (lf 5167947789) (lf 1941613) (lf 3391869)) (node (lf 4228259887) (lf 122060220711062) (lf 974931) (lf 94568469331996))) (node (node (node (lf 46732801155093) (lf 15302459464) (lf 46732801155093) (lf 46732801155093)) (lf 104466222637226) (lf 9298167940976811344076) (lf 3326231)) (node (lf 8117414157133615939732) (lf 1613893) (lf 108203214782563847118569510) (lf 3359067)) (node (lf 1026915284316102818) (lf 1712335) (lf 139104127590605) (lf 11274616839)) (node (lf 62125695688749) (lf 48933972287513) (lf 2039929) (lf 11274936360)))) (node (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 119311307448473) (lf 14020088513050138345532)) (node (node (lf 819742003801809030) (lf 138552693194836) (lf 819742003801809030) (lf 819742003801809030)) (lf 103916399665325) (lf 140202833862871) (lf 3424565)) (node (lf 14966841503) (lf 57729259987013) (lf 136905372803303) (lf 3457387)) (node (lf 3288670245) (lf 8265082710607389065360) (lf 140203773485231) (lf 1867911))) (node (node (node (lf 1187975) (lf 12214362166) (lf 1187975) (lf 1187975)) (lf 4228309043) (lf 14832853147) (lf 140203773386943)) (node (node (lf 972861642219094152) (lf 16913301628) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216672815) (lf 123710025179297) (lf 3293511)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 9150666052579048063176) (lf 3506547)) (node (lf 1417261) (lf 118761551593620) (lf 132507192107185) (lf 10201194520))) (node (node (node (lf 11879587985) (lf 126456320278586) (lf 11879587985) (lf 11879587985)) (lf 8120623145) (lf 123709890978005) (lf 3449251)) (node (lf 51131384569877) (lf 12819341489) (lf 1925283) (lf 3195219)) (node (lf 29140078370853) (lf 14027432133) (lf 68727060930637) (lf 3506557)) (node (lf 7449600047) (lf 66526426882133) (lf 679987) (lf 109961632350236))) (node (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (lf 104466155389082) (lf 9298154428528259072156) (lf 3244315)) (node (lf 4228128799) (lf 117111747322053) (lf 131407143297191) (lf 3293535)) (node (lf 56628540153895) (lf 1712209) (lf 8855504637150434525356) (lf 12080021511)) (node (lf 62125695639569) (lf 66526963769369) (lf 16712007896) (lf 123156577386536))))) (node (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 132503030849705) (lf 119311441764505) (lf 8389615707)) (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 33539064438813) (lf 69825498701911) (lf 3277089)) (node (lf 6375596055) (lf 125358554316997) (lf 62129454243881) (lf 3440993)) (node (lf 127004935774371) (lf 62128917192777) (lf 62129856929895) (lf 12483354682))) (node (node (node (lf 110512261177481) (lf 13893009460) (lf 110512261177481) (lf 110512261177481)) (lf 1482805) (lf 136903761928345) (lf 16980345020)) (node (node (lf 2214797335) (lf 136353804124246) (lf 2214797335) (lf 2214797335)) (lf 12685058205) (lf 9371954918371161129118) (lf 3309881)) (node (lf 53328528777241) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3342703)) (node (lf 1044931881915957412) (lf 5704933395) (lf 62129856946281) (lf 16644104312))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 93696104730988573316399126) (lf 53332555816989) (lf 140203706269886)) (node (node (lf 32437539397651) (lf 139653412798566) (lf 32437539397651) (lf 32437539397651)) (lf 12819325087) (lf 1013431976714764496) (lf 3457353)) (node (lf 8264866511433774596240) (lf 1925327) (lf 7449960491) (lf 3449251)) (node (lf 130303739125925) (lf 103367511432038939215052822) (lf 1085498367919587536) (lf 15302066200))) (node (node (node (lf 1220629) (lf 1867843) (lf 1220629) (lf 1220629)) (lf 8120508441) (lf 123709890928845) (lf 3244303)) (node (lf 121508719730843) (lf 12752224416) (lf 130307497435301) (lf 3490133)) (node (lf 125905424130211) (lf 15906611405) (lf 139104396091627) (lf 3441023)) (node (lf 11745452199) (lf 66526426882121) (lf 8121147447) (lf 139648446742556)))) (node (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (lf 11879686289) (lf 136903762043081) (lf 8523833403)) (node (node (lf 47832447049751) (lf 16107823216) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 69825364418591) (lf 3195179)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3539297)) (node (lf 127005875298467) (lf 101553310987325458780586000) (lf 69826438324327) (lf 14227767303))) (node (node (node (lf 24740957921293) (lf 15302295604) (lf 24740957921293) (lf 24740957921293)) (lf 103366241058964) (lf 9150562459341049888920) (lf 69827243663423)) (node (node (lf 84628054144109948558278664) (lf 126458870415456) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16980091037) (lf 106389051217826615441096736) (lf 3277119)) (node (lf 10805829789) (lf 128106595131529) (lf 136904835899593) (lf 3457393)) (node (lf 32438747504683) (lf 1744981) (lf 13577312605488510992432) (lf 92369177608216))) (node (node (node (lf 3288604689) (lf 131953610063926) (lf 3288604689) (lf 3288604689)) (lf 12752183446) (lf 68725987057749) (lf 3227907)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 17114325175) (lf 1013431976446263456) (lf 3244363)) (node (lf 1351843) (lf 6241787981) (lf 15906726059) (lf 3187075)) (node (lf 8707709976289488486564) (lf 999917878962077846) (lf 1085498367650955440) (lf 138548666662936))) (node (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3522835)) (node (lf 121508719730837) (lf 565315) (lf 13208400242012188368966) (lf 3473751)) (node (lf 125905692598437) (lf 647239) (lf 132507057823949) (lf 10200743943)) (node (lf 16040452263) (lf 66526963769429) (lf 7986798679) (lf 102265856147496)))) (node (node (node (node (lf 1237127) (lf 131952938975276) (lf 1237127) (lf 1237127)) (lf 132503030800529) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 118208171548823) (lf 15302557780) (lf 118208171548823) (lf 118208171548823)) (lf 12685107373) (lf 123710025195735) (lf 3178801)) (node (lf 14966579355) (lf 1035945575865442438) (lf 132506789404901) (lf 3457383)) (node (lf 1384489) (lf 123709085524113) (lf 140203907735783) (lf 15033171975))) (node (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 103366241058964) (lf 6376087579) (lf 14093884496544902398014)) (node (node (lf 119307817394325) (lf 15436906598) (lf 119307817394325) (lf 119307817394325)) (lf 69823216705591) (lf 123710025212121) (lf 3195205)) (node (lf 10805813401) (lf 8560262142083443769480) (lf 136905372803241) (lf 3359091)) (node (lf 102816082665643) (lf 12544200349672429617172) (lf 13577312604388730732592) (lf 102264782405656))) (node (node (node (lf 11879456909) (lf 116560715481146) (lf 11879456909) (lf 11879456909)) (lf 3691421721) (lf 68725987057693) (lf 3326211)) (node (lf 1286173) (lf 140200551833775) (lf 1876131) (lf 3490125)) (node (lf 1351717) (lf 7315628109) (lf 68727060930667) (lf 3416479)) (node (lf 7449485359) (lf 1777753) (lf 974899) (lf 98966515908636))) (node (node (node (lf 46731190509573) (lf 126457259802696) (lf 46731190509573) (lf 46731190509573)) (lf 104466222637210) (lf 8265136760400524181660) (lf 3490073)) (node (lf 8117414157133615939724) (lf 46734412161093) (lf 15638257831) (lf 3211615)) (node (lf 1368103) (lf 1695943) (lf 139104127590573) (lf 11275395112)) (node (lf 62125695688745) (lf 66526426865689) (lf 1693419988264484952) (lf 13892911144)))) (node (node (node (node (lf 40134926016521) (lf 102266661453876) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 136903762026649) (lf 14020088513050138345532)) (node (node (lf 963857191877664902) (lf 123159664394326) (lf 963857191877664902) (lf 963857191877664902)) (lf 103916399665309) (lf 123710025162911) (lf 3473717)) (node (lf 8191210140627843104918) (lf 40136939708425) (lf 132506789404873) (lf 3211631)) (node (lf 89464347790445215167578120) (lf 8855378520966094717072) (lf 8855513644349823500462) (lf 15436144742))) (node (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (lf 3691405335) (lf 122060556427418) (lf 17114710238)) (node (node (lf 972865490711134344) (lf 17047519358) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216672799) (lf 123709890961617) (lf 3342663)) (node (lf 10805780625) (lf 1695949) (lf 8855486620552901755048) (lf 3252619)) (node (lf 26941055131685) (lf 1761367) (lf 132507192074449) (lf 13892780056))) (node (node (node (lf 7674638256168252833928) (lf 131953878499386) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8120623129) (lf 139103322218715) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 12819341473) (lf 128658297356450) (lf 3375445)) (node (lf 29139809902597) (lf 14832771277) (lf 68727060930605) (lf 3539325)) (node (lf 11879702699) (lf 48934106603545) (lf 1666398940255895602) (lf 116558702215196))) (node (node (node (lf 117110136316053) (lf 139651399532616) (lf 117110136316053) (lf 117110136316053)) (lf 1548349) (lf 9298167940976408625308) (lf 3490077)) (node (lf 6375612447) (lf 125907840344261) (lf 1071984270166769830) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 53331750395977) (lf 9298240007368015970476) (lf 12080701492)) (node (lf 11215841098488869093392) (lf 66526426767385) (lf 16712007896) (lf 15302197288))))) (node (node (node (node (node (lf 1327238) (lf 139649252048936) (lf 1327238) (lf 1327238)) (lf 16174686383) (lf 123709622509769) (lf 8389615675)) (node (node (lf 47830433718291) (lf 1867855) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860077) (lf 53332690001951) (lf 3309863)) (node (lf 6375858207) (lf 1630279) (lf 66527500755017) (lf 3473761)) (node (lf 100617059377319) (lf 53331750363153) (lf 69826572574827) (lf 13422362631))) (node (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 3557187605) (lf 9150593986187843240136) (lf 139104060407996)) (node (node (lf 1677910025) (lf 138552827412566) (lf 1677910025) (lf 1677910025)) (lf 16980091061) (lf 9371950412022486253726) (lf 3359035)) (node (lf 53328528777233) (lf 99135754527527676485861384) (lf 136905372803301) (lf 3375473)) (node (lf 1044928033423917192) (lf 6107619411) (lf 62129856913489) (lf 16912539772))) (node (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (lf 105015642742935) (lf 68725718605909) (lf 140203706269886)) (node (node (lf 50031738724379) (lf 136355548954736) (lf 50031738724379) (lf 50031738724379)) (lf 17114325179) (lf 8302034753247350751392) (lf 3490121)) (node (lf 2617548835) (lf 1925339) (lf 13355992209000642732074) (lf 3473785)) (node (lf 130304812884133) (lf 122610110881943) (lf 1085498367919587504) (lf 126454038577176))) (node (node (node (lf 15944596496403) (lf 16643981379) (lf 15944596496403) (lf 15944596496403)) (lf 1405189058061565976) (lf 139103322218709) (lf 3260687)) (node (lf 121508719763613) (lf 104466222547104) (lf 1062977070777794724) (lf 3359063)) (node (lf 99517413499043) (lf 14832738445) (lf 139104127639781) (lf 3473791)) (node (lf 12819226795) (lf 48934106505241) (lf 8523800679) (lf 94569274638376)))) (node (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 16174686381) (lf 119311441666201) (lf 8255266875)) (node (node (lf 84023517438318590189256710) (lf 16644694136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570810909) (lf 105784551419033653416149022) (lf 3440941)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 66528037642281) (lf 3359079)) (node (lf 127005875364007) (lf 101553901283135817486237712) (lf 69826438291503) (lf 14228185172))) (node (node (node (lf 42334217707533) (lf 126455917625396) (lf 42334217707533) (lf 42334217707533)) (lf 12617949348) (lf 9150593986187708924056) (lf 69826438225983)) (node (node (lf 88520954929289) (lf 131956428636256) (lf 88520954929289) (lf 88520954929289)) (lf 139100905971869) (lf 12986944728738600517664) (lf 3350935)) (node (lf 10805829785) (lf 8560262142083443769540) (lf 136904835899561) (lf 3482023)) (node (lf 32438613270563) (lf 12544200349672429731908) (lf 111225344864161882050265136) (lf 94568200896536))) (node (node (node (lf 5436088337) (lf 136351656640566) (lf 5436088337) (lf 5436088337)) (lf 12282282134) (lf 53332555767837) (lf 3252619)) (node (node (lf 102265185861787) (lf 139654620758136) (lf 102265185861787) (lf 102265185861787)) (lf 17114325167) (lf 1013430876934635680) (lf 3260747)) (node (lf 11476983971) (lf 7315529805) (lf 16040943787) (lf 3219847)) (node (lf 1433647) (lf 122060287959190) (lf 1085497268139327664) (lf 139648178307096))) (node (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 94905178115550791936065562) (lf 139103053717661) (lf 3227927)) (node (lf 121508719730829) (lf 581699) (lf 13208400242012188368934) (lf 3490135)) (node (lf 125906229469349) (lf 778319) (lf 132507057823917) (lf 10201653272)) (node (lf 16040583343) (lf 53332287332377) (lf 7986798647) (lf 11274838056)))) (node (node (node (node (lf 1368199) (lf 138550008840236) (lf 1368199) (lf 1368199)) (lf 16174686353) (lf 123709622493337) (lf 1711436586065690684)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (lf 12685107357) (lf 140202833862875) (lf 3309873)) (node (lf 12819095703) (lf 1646665) (lf 136904835916005) (lf 3506535)) (node (lf 2751782949) (lf 132505178546321) (lf 132507192058031) (lf 15033491552))) (node (node (node (lf 112161730035853) (lf 139650057355316) (lf 112161730035853) (lf 112161730035853)) (lf 103366241058964) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (node (lf 720660063086346376) (lf 16107995248) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216705583) (lf 123710025212113) (lf 3211591)) (node (lf 123705863938201) (lf 745549) (lf 132506789159081) (lf 3391859)) (node (lf 102815948431523) (lf 120960776315076) (lf 132507192107241) (lf 10201096216))) (node (node (node (lf 10805715081) (lf 117660227125306) (lf 10805715081) (lf 10805715081)) (lf 8120623157) (lf 51132995575837) (lf 3350935)) (node (lf 33537319477269) (lf 140200551833759) (lf 1925351) (lf 3178833)) (node (lf 29139809902627) (lf 7315496973) (lf 62129722712109) (lf 3441021)) (node (lf 7449468971) (lf 53332287348821) (lf 1007699) (lf 100066027552796))) (node (node (node (lf 46732801187861) (lf 131954818023496) (lf 46732801187861) (lf 46732801187861)) (lf 855787295844155546) (lf 9298167940976811344028) (lf 3522841)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 131407277777063) (lf 3244383)) (node (lf 56627600613411) (lf 1827023) (lf 139104127393965) (lf 11543085063)) (node (lf 62125695672361) (lf 66526963769417) (lf 2040040) (lf 116559507521576)))) (node (node (node (node (lf 40134926082057) (lf 12080144436) (lf 40134926082057) (lf 40134926082057)) (lf 3959873587) (lf 136904298930377) (lf 1711436585126035516)) (node (node (lf 963870386419851398) (lf 15302574166) (lf 963870386419851398) (lf 963870386419851398)) (lf 139100906021045) (lf 140202833862815) (lf 3506485)) (node (lf 1318945) (lf 57729796874311) (lf 132506789404841) (lf 3244399)) (node (lf 97318121824393) (lf 8855446076609906966672) (lf 9372026984762365821102) (lf 16107044871))) (node (node (node (lf 1433745) (lf 12214460470) (lf 1433745) (lf 1433745)) (lf 4228309015) (lf 1810525) (lf 17114710206)) (node (node (lf 972865490711117960) (lf 131956831289446) (lf 972865490711117960) (lf 972865490711117960)) (lf 11732412989545260630046) (lf 123709890961569) (lf 3375433)) (node (lf 123705863905425) (lf 1794253) (lf 9150634525732254580904) (lf 3375481)) (node (lf 90673421238059478307651620) (lf 103367511432038939215151174) (lf 132507192074417) (lf 116558433779736))) (node (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 3557105689) (lf 123709890977949) (lf 3547567)) (node (lf 85837127663780156267462668) (lf 12685025441) (lf 15906709733) (lf 3391829)) (node (lf 29140078338053) (lf 14832738501) (lf 62129722466349) (lf 3359103)) (node (lf 11879702695) (lf 53332287348809) (lf 8523817079) (lf 15302098972))) (node (node (node (lf 117110136348821) (lf 14228774996) (lf 117110136348821) (lf 117110136348821)) (lf 33539064504365) (lf 1826911) (lf 3522845)) (node (lf 4228112411) (lf 125908377215173) (lf 1908841) (lf 3342687)) (node (lf 88859811084653856798556166) (lf 62127843418185) (lf 9298226494919463764140) (lf 12214255623)) (node (lf 11216124826914795094032) (lf 123709622509781) (lf 16712007896) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x544a74a7789fe21343f5855d0a32187c42587530bc219622bec3650afa0d1c239447d859a184c23b813508fa29dc04b88a109a2227a53bc9a304a202dc00b818b0042222c024447d859a04d4049825108fa02dc0cf80e505c122161c285b4908f098c3e1884704c21fea1cdc0490b32171c2e5852906ba0e6a423c8850f2e29d4423447d823a02e405b84a1004e109a23bc47d067e11da53ac2cd141e29ce125818714e30124537c093049929b626888aa94d7025c534c18b049d27be4f7861894cf0854532c0250351298e10e8283045529861d38481077d297e300863494bb178c2fa46eb813e02f235ac02703511a0e31c84ab095e03e41c2838b05f204ac35a874f0d05196e32d86ea94b715c4310498b93161d4a52cc20905c502ce02b80b30051295e29a85fa94ab181c529c4550c311b46368833a94a30a6c11a440188020ee2527c38706492676127824d03d62672526c187049527ae50489eb0c31292e141895e949314ac45e4a47854a08b2504c44d0761281e1888a07141129162eb83b0948711fc1e94a418c3a28fe4f583b0947b10242fc4a3b8c2e28e649f85b484e3032c1384a37841a08040244a27824a12ca33bc3f9144d19d64cf86748cbf197c33b4a358cc600e2519c07d046128c615982e8945f01fc1184a2d884a17e2515c18b049528a604289da944f0e142594a25812e0f42511c4110bf1288621185f8943f17844624a1d812e0932057c0af0345286e29b85ce8d9f060c1254651867619443674a198132012410a891f0349285e28883850649285604b824e94271d843734a11858209d2068c43b01a1283e09e821105d12836149822e821f043c505c05b00910c0618083b68b8b164c2b285c49413135c1a44a07892a0f2a502c0930091280e3ef877111ed081610280489403136400349ff804e26d24fec0070426009c4e849fb842e081c02449f9859e18fa4fbc571069127d618883ca8d93016c0f180488c931924364833a93e71624242863693e3180430b49ef8e8a1d5a31cc3a1078118de31c85d10c6d27b6306826a8bb317542ec863493d71d5c4f4c7450dc1264e1048992893b127402449e78b1216aa4f2c0810461278e29c85f693c31b2c19d467d8aa6188232ec65d0cf9277e27f85f49377095c422499382c2068a339c9930a6226ea32bc6730676195c36849a5858626924eec4850c69079e084827504f204340f349db85660932237c46f13b30ab431249d7926e1d424eac2cf05a201224e9c135017927460d481490355273e22684b2939b0b0412641b7836e0732490c9210455079e0f380489397095c3f549c9855618924e3c7fd138b13443ff49c386be0c124e0c501130b26143e2420b82d6082c0d549bf86c20d7c31049bd8ad618824ddc33d06e60dd418283308cb319643a085f492bf181c30c435b92be10941ad49b9887218824dbc2cd049926d60d4894f035526ce0408232936306040d149af8282108c05e49ad859a18fa4d5c183000d211e12b88469353095c42449a782d625ba4d2c2c50091268e0c389989343001c0c18248933f1c2c3ad499d821a01224cdc183049d26661648248932f020c05b49958406061c0d4499386e60dd419a467f8cbe19fa348c72f0d2126461018048931f058c117498d854e08ba4c5c6590e0612ca4c4c42512d50d6e19a833306b60c1232dc65b0e0925fe2ba897e92cb10944b249878a02261626887c693070c4419a498189a220ba4bfc2ab0c4525f614784590c391a6e3a786788d1f1a3c34d497b8f42001a4bcc7a5000d1a3e3a2868e9283250436f49778efa001a4bac20902d6068a4b9c7fd0eea23da4b8c779000d25be151822e8bff10942ff496d883225ae29c85fe90ff1e3c43f80488f0b1e14003496982de08ba4b3c07d046f05bc11b49658a5a17fa4b1c42112c3050405e495f80fa106c05d495d884a103c452495b8a6205bc0d34959842617324abc631126e1c02271c4e3045d25561af830292a7100c2fc4951829a08ba4a7c149000d253601c833b0cc61d3c365494b8ad6188a4a4c5270bed251e28b85f68e131c2c3844945895e250e3a989418eaa1c0a49fc9010e5124f62d68631127724dc39347138e8a1c4a49cc07d054e08c249bc7610ebd24d638987450ec924ce3a2874292631c3c277492f89de23ec39f409b8222026a496c46f0c5124ae3b289298e8a1baa493c4d110e52496235845f06910fa61f4886e9247197c350492192061a7a48fc165000d247622c861892370b3447449198e6a177248bc213025e0ba248ac17509dd1af635e89138072195c335491188aa12ba487c0210f7124360a78192921704cc0a1804891d30b441098049004223a2484c2cd0c81241e1d085dc920b104443749038cba1b92480c7550ea523fe20e85f891fb0a9c31248fb8ec21c3a351c7610d4523e6439878911ef135400348f58a6a17da325c09710dd00c607080dd0062031406180030072192c3a7866291e717dc29388728c9f000c326c64f0c9923c612b883c91df1d5436f46cd80060cec326873d0d9923b6153862291d70d1c23d48e9835206ac0a4819291cf196c34d48e58c0e185a471c399042a173232ac0030cae1952470c7530eaa1d0246fc5990c7d237628f818b0351236e4258501109923664568501115d235e17f83b691ab22d4469c501116d) (ReplayFast.packedGroup 6 0x201a19bc28d0aba187c3a987550e820cda1a9c28d0aba187c3a987550e82178c1ed83378bea14344934229887e0a342ae861f0eae1d14370875d0d621a4c3a987550e821c0c3a887610ebe1b9c0738263075a184c19b84770cd619cc2f183a107b609842fa83b1075e095c27f8079045229b42d38853100e1f3c01383528b4f180424286310b4e12aa1a9c2ed01aa062c0d481f103820d4c34184850f2b134445e4673887e098c07383370c260eb423b866b0ce60fb43e1889d0dfe098429287fa8ce710fc13180e7066e184c1d684770cd60a342ae861f0ea61d543a082610ce61e543fc88070dfe177c4ef4795887e098c30983ad066e039c23b866b0ce6009c29286ff11021e4c4dd818b132a06a40d38211129e012408b824e8dff103c188885708e61b6621c83ca8ce713443e2466b862e0a342ae861f0ea61d543a087290ea21d843af866b0d5a1b641f685f50ce614043e346d98aba1e5444188b3115a041e30081068ce704d433946ad8bbe287a339c28d0aba187c3a987550e8209842fa82570a02236c45087ff012e103c01380bc8cd70a342ae861f0eae1d1437087530eaa1d043a887610dce178c1d083db04c217d41d888d90a0201943e388c50ffe04d42428027016e02141e0433781ce098c3398336871b1084475433789520c5c21f828d0aba187c3a987550e521d443b0875f0f9e1db43dd860104c21eb435687c1020e247c3e341078bbe162428086310c6616ac2d6810700a207cc01c866b0d5e1bfc36c848f066e0e3248fc4070f7a1494475c311140e215e1af835d065d1ab6146855d0c3e1d4c3aa87410bbe0f6c4e085f48ce710fc146855d0c3e1d5c3a286e10ea61d543a083ad0282108433986ad0bc60e841ed82610bea0ec42808065017e009c4e346ad887e0a342ae861f0282108441f875d0d621a8411282610ff2009c05f8083004e10840a080bf00ca03b4071800704ae21140c18a1110ae298c0aa81a70a62227a339c3ad084219cc41f86ac8ce709843fa80270ce520fe00a801312c51ab621f828d0aba187c3a987550e521d443b0875f01ce08944758257004e258c04b8141084202fc2ae861310a61dfc41f86010bbe247c3188633020e1ab42d685b109fe236c1bd89828d5b0acc0dd81f103f207cc170803901da199c158872104d21ab415f491f8b12212c2928311140e0d7c19948eb8842050442388d5812e02f4011824d068b0b2c164804881cf0d14073884784ae09843f546eb87b6227a321c15b0ff9146628c85130a0e1ffa28cc7f10a1221d2073c0e70a320eb411282cd02820b9417486410c7e12dc25a81e311d6016405f80ed010514661a284bd84c611ae13087ac868b039c131834508d61dbc3de82cd0c8212e424f82e908fb08444c8446b82820b3450782e90406190425b84b511d50b5e16a82d700910e7604b80bc868b0d14073826308d6146425b84bd098206ec3098225073a235423e803d00421baa23ec373108d0e7625e84c1073a08440108a0f05d602fc16380ed05610e761ae84c106e611f41ce8203004e258c00a8095009111ae131851901ce06ec0a086430422080c47584b5123e11ac423491f84ae1e02475c4cd06ee127c02488d5802a004c05e46438c2608940a082e905d60b1c15880ef11d211f4235c25710810d1607382630376184c112821311aa14640a082e905d60b1c158846b01de23a423e8379068a172c321857e91d3008402e48d58426184c11283730732130425b847d0ede211e4ea864088fb0ba417582c7059e0b44158804901da211a1cdc34111d5039e131847d0736039a2bec2d714dd0e6e30983ad04c211dc1cd857d0c861fd43ba88d505d227ec12b8a6f0fd5235616689ca8c87084c17580ed0c86211e00a8013016d190e109852b0c860ba416682cf09a223a2321c37906e617322bec7ad04260ba4166851984ae1eca1cdc477027204b409a87ad0ede1ef4109804907360b3c2cc856d08e610e432140e788fa098430983ad08ee098c28c87ad0426095c3d982cd05d2039c171451984c21ff43cd888914ea26a223ec613075a06ec2be843f108e0fb41308263051a11f43e487ad0aba187c3a987570eaa1d143a086e10f8a235427f85190bea17843e348d58ede0fb432383af05e6247c27346478ba6261c2fa447d8c260eb40dd857d087e211c1f6826108ee0a3409a847d02aa235453b82cd14fa139c179835f08e60d1c1a184390c8e2a042ae861f0eae1d14370822907692a0640084d10b3a078c0f681a494fb0a3427f8a7b1496187c2ae880110ba0a5c12581a105c129de46a83ed04c20a3453e825714ed29f646a815509ce0bcc1f6828d04ae08a442683b50aba267e372899f0c3d23560aa83ed04c20a342e887fd0c3e29ec46a89a894f71d5c3a286e10ea61d543a085f50452174c1d848d5916e13fc46a850d031621cc01381a688fb10fc42383ed04c20a341d68a7b13520b342e8861f0ea61d543a0847d09fe235453e850d0ffa1e6c44488730316009c12889950352024c53fc211009129f651588008bab0e841e145d18aba22da23ec9a9087e0a3413085f314ba17d42ea85d10bc218643ae86b10d4208ac032847d0ff929ee21f828d108e0fb412b8a7b109a157430f87530eaa1d0426888db109617842fa4a7b859a13541268a79802a001a4a7c24d0496)) (q (ReplayFast.packedGroup 6 0xd4114864b0c02177c30c87510ea61d5c13087610eaa1d143e887f10dce1d7c3a086e100ee0fc452f83b10bea11fc1d0831b0ff2102c1e7464b84c2201a235c0150026265a114c2c106320b3430983ad06a60cf41cd8477087e089401080350f0e089c3a987550e821eec2ef82290bea0f541f883db0c9602f2114c46b0a1a08a237fc3f10dfd1eee3ae86b10d42232c43087e510fa087403b83f10a1a29ec115478780420b24166839911ba0bac47485a10392172a387ca3f0c3111ce3b0870f09d9039e04184730552039c104820d0e4204ec1724735802a005c12447218e420d1413087f48e4309843ba40e78552039a339c027017d1276470861488e7020c1d6861308e612741048201041a098c13087750f5a01241a28a6e893b0aa41d6861304c61274339876e893b098413182a90c260eb423980830e420b841a98139025a12743d647218c260eb41548473068a04e4175435d86ba0d942e546e584c61f3a340c5e10a0217d21c6c56f09cd020e071808307190c6614782830fb10bce25c864081071474041843f075a184c1a98257107a0fc43728839043a0a0c525875d0eae1ac43a286a10dc21a043eb807704560ed40aa8a7b05e613fc286831910911a0615486808dff14342fa46e58c260eb41a982950d03211c32cc20905d51236246848b12990c66273856f10990b662558319077d058601c812b0cc21d34340408381c61b94041851c81d700fc01e82d881070e3430983ad08420d4c1128847107e009c05f8083004e082415480eb05c2001c0b081eb1325169e2c484ee844f10fc525822710c20a3c1a1c6010c310cf619e834308f5017632c885a806b10841a983950046017401a85a68dcb147407186e50719199e39086668dcb1b9410488468dcb184c1d684770552184c1d6867386a60baa32cc4d110b105860b089d11326072c292890c88e70cf41a184728a53178c2f288448a3b095c13187b28a331d8439a8906871b095c4054227924a1f62083c761126103be06a847a81cf04ec17540e384c6039c083828d087e038c11386010bbe18643a987550e8203bc1c685f504c2146426887fc88570e841d8431b810a025c3fc83a107860c6c1d7438d87e209843f840ef851a06ec1d68613044a084c1c683f107da21ac3dc878910e20d4c17582e901de23c21c6c213087e180430c87530eaa1d042ef85f504ae0e3443587b90f1220f4215846b8f1213fc4da438d887e180430c85df0ea61d543a085f509fe095c283838d10921344425438d930a084c2358013004214740c5838d06f20dd427e451d8042004c445838c88d723744e8832b8f3a001a113c0e3051a1f3c43e825710a6098440383f10c260eb41a9843f04260cac23588dd118a141c2fa87430e821d143aa87570dbe186452585d710c20ec41608077044e0b82235c7a9112210ae010838d868a29ca19bc6590ea50cae2f186ad14d622a2077c21302820b0416482cb05620124077839911d1089e14b87e481c7184c1d6832b044e038a195c5df0bc61ab444887cf115214741c686fe844f0a3421f87430e8a1d5c30c86010f521f3c45e852904c227f440340e3851a06ec07187cf044e11ac1c9843f0c0218643a887610ebe1ef43b78613044a14dc10985cd066e160c22f843b0c660acc17482e312160ac40f4827a844f10fc14680e30f9e180430c87530eaa1c0c3a887610ebe1b9c3de876f0be60eb430984770f860fb412b82610bea1ecc3d684ff0426089c37287c7065610ac3dd86730f0d1eee096809905960b84072811c8f0f01244d58a668dcb084c46e818b0cd700941a2824a865713fc3e183ed0f7a1dbc3e783ad0f8a0cac3e083a1090a18c427583be865711dc195866b027204b40248673859217244ca432b872e0f3c1e5809906562654024466b842611dc1e780990cd60b241238a188cd70b8407785c9132a017402445c9804a12765268048844f10fc23f84390c6212ac239858306f60d942e440e3851a184c1d6835304c2038c33585f507da19cc113853709391a0e16082b08ce71e5c3fd853713f919ae309835309fe127401382130352005c4ff449d84c21dd43fa87f9108e103c46a422788420e4c26683770872089c19bc5cd0b9e0d942a48348844f0ddc1098207042e1dd424e87f881c7098421f83a107b617d40718027044e201a071c3db0742095c30983ad06a610fc19b8963016e11dc03280ed01c60ec4372870b0eb61864525860110c228444294353826a050423b4337810a0f6c130843f066e0d4a2d3c083017d0d4e1d088070c0218643a887570ec21d1437386e10c720ec424280650ff6108405f433789fe084c4e88a78844f180430c87510eae1d843a287350dc2089a083c0e704c60a3421f83ad0c26041c3e488cb0c02177c30c87510ea61d5c3b087550e8a1cd43a086e1045221dc1a9833711460e84113c3b1044e177219bc2611002009c12b884d081e0cdc04b89d308ed0d4e1f683db115e228c19bc25704c221344008097004e258a114c5df07e217d428388bf09a222da083c0e704c60a3421f855d0c3e1d443a987610eaa1d7c394874104520cdc35683530bea0f6c08343538a02143443a41078aba0fc41f6887d0f0e21a40838874866f0d4c19b83f10f7221bc13087f114d623c219bc353066e177c2f287cf1152214c04b826114d2) (ReplayFast.packedGroup 6 0x18c2405c3a308820ec23e1c2a70f8608ba3f2c5050b1224f23e1c14d12f11ef626c897889c713544bc405f80be1efc47e825f104d017e01884e304be017a3ddc175010a093a3b0c2eb05ca1d561658a368e7b1d841e8405f80be23f4418867d929220b232bc38f0c921b5a02fc03109c61eec47e881d139220242fc85f703ee0f5427f862504fa0ab43ea805f1052195c20f8821003e19f44178517105919f61d080dd0e7a19f42d6473d8b0616244d688368caf10a41abc52d1059017e03883d51046207c1de8409081a20ac02f882081c303743aa85b281bb0c242f687270e56284c33d83bf0e7a0c9202fc125089e007c1c284b30e1a1c1c33f865f0cd2037407080ad0b6a16cc02f80c3018e0d5c04885430cad1eee47e881a8f2f15cc2b3878a8f1f19f42da478b904a0d223c3c5490b391de6125824f022e02723b8c84106911d8604c84a507951cee39d85b28ebf1c24398474f87de01c422783b08e9b183439b47458c1a1cba271c7b50f66138c3a787c50e8a26f43e447458f82168c4e487af0bf217dc4a3827f02b607dc1ea84ff0a5a1f1c3dc842906121d342f683a10c1a16243a2875586f6132c23f87538c6224ac1df474f8bf2102420687c30f721f142fb84ff13921ebc0ad827f0a4e251c3e487c703ee0e143a2874d8f9e078e16686210c7e0ba42b381e30b391d1610e860d0b1216cc3938733126e248c397822b056601dc17282ad0f551d0e220844b0da11cf623f837b0995138e3d885f70f8a0a9c27186268e771cc438484b28e73161c34647378bd22772397c5e70b1218ca018c03104b21f32396c2d90d260c32390c2a504611c6e2418489129900c612c80308e330e941d8465d93b21f52018c8fd04a61ec2016c69f0cba1a6418d80dd01c2030c063802d0066244c01886d1035e183c135471582ce08ba385c38112991bf606980f48df7146c2fb46f3803e0fe450b46ef88fe12ba373c1f70b690c3e1b686bd061d1b9601e82188dc30b0414a82e114de28da1f4c6e107d21ee2370c3e507fa1f02138c295040208344d2827100911b7e21d82788db70b3c48d40478082011a36ac797000d1b4e3d380068d971dbc00346c98f02001a363c78f000d1b163c980068d871dc400346bb8f36001a35cc7a9000d1ac63ba80068d5f1e2400345a18032001a1bac0170b410c561ba831486270dd418946a98f16001a187c36d061d0c361b6830c86170db4185430f85de0c3a186c2ef06190c2e177830a8d131abc34440398dfa00e2001c6fd00051a9e37e86fa8d431bf435d466f8e7a19ba349c73d0d710eae3a783aa8d1b1d3c4f0464b8e9a192a031c6b100c51a2e358868a8d071ac4349467b8e8a1b0a330c7550cc11936385864c8cf31c2c377466d8e161b1a329c72f0ca519a6397872c8ccf1cbc38a46658e5e1b1221bc761086d177639c85dc8cc71cec2ee46618e6e17722a3c7190a8d194e38d8546886f1bcc21b43ab8db60eaa1acc6d306b1193636a835880c719b403140398cd200e2325c66100710b6633280388007194c0014031850a00c20f3c3df05b1020e1b88082808f011c0f3464787c229722e4c53714cd1646013895a82fb003c0be417f801e05fa1d5c2f107550e3e1b5838e85f30bb417c449386e21642248c36f0925123e1b7848e873f0dbc248430f80220c3a186c01106190c2e008830a81230034048408f801a023a1bcc3790d91043e1bb810e8057004c0154029802600a21b9c373073d027600a809c813f005404f45a183ca24320c8c017032116761bc859c8327005c0c944a586ee12922cfc3790b3d129e1bb84a689470ddc251447786f21682059c0130165026e00a809a88d71d0c3a087450eaa1d5c36f8435948a18621e7c2cd05d10d4e3338038867b143c45b433b8d621aa218dc7610d4d039e3b0891881c70324001864d0cf5020e19d85910d961d3c38e4035926e1cfa000c0e3006a098c3d780e3010600d400080e7063506ce3a1860113dd039e4088779068a08440d9400180020eb4309822501ce0d4c174868305d50c6e408877903660844101804901262682114c47f0795000600080e784c61eba000c43f01aa00041d6861306a60ba417280ed0ef2204430983ad06a6039c0d9c2610fcd039e10882030092024c05b819f049100064088779101e1ddc15982cd05820d1440c880d009618042ef821d0506292c3a887610d4e1d7c4f6826d0c66297c2a281d7020210d401c86630e9e19e434680c9000206ca01ac08301ce00d4104822909790c661ed83f50f810bce04c824c845308941d68613006a08241008353041a1c8419e846b14e1089e21c8640806b00d41148613075a0cf41cd8477087e0bcc315831b0632089c13182610eba1eac3b787b50f5a1ac403b821d0d4208ac0aa82e90266242c0c381a3034a13fc53d83f10b921ee218dc03504520a5417142f3806a08a430983ad08ee1b9417982e8845312f416082cd0566184c1d6833d073611dc21f82270ea21d4c3ab87610eaa1d143af87410dc21b9430085df0c66297c2c1847f063608a41e783d507e20f6c1fa87b90f821f242c489f50f8d0f3e13187ab0f9201dc1d886470f8908a60a1822886370d14131876e84530e6447184cd09fe0f542fa40358c260eb41a982e9044a0eb4309835308d60cf423b843f05660b341608319068a))) (q (q (ReplayFast.packedGroup 6 0x111424184aa83ab07540e884ee94db04e45364a7184260692536c12d0091264e16682e505c628e41bc42278872089c4c9863c9317262c30f45fb880617ea087c21104062754172810f0c811bd62aa871a873f1bd41cf47118cc21c4252eca5d0dd929ae26884d5032529a647783ae94cf180430a893f13cd24d62c4893494bb199c278465b8cb612aa240c4870902253248dc47f1235294616689ad09ee092a50fc1f7143d28fe2df89ac947b02741264a398216093251ac52f0bed287e51c861e943314b42fb4a17878e09322c5c58b0b0e25324f5c3a1089a27aa4a2c9450c31281e1c2850313cd2816517885492230494488490d870a113430086150eae1d643ad89e90cd21c242d588d50966162c2c380a9024624324b5c40d12d524d6397893509e527fe2818309064927f638481e7075d250e30a89430955196e32d83be93ef0cfc21c893093eb12742fa49ef8b1224724f0c3850961277e2bb862893bb16242764941928212ba4e5c6091395274e1d083be9397182c4a649c98c1618c240cc8fb10311c2e1c5870a9033206427749c78a6617fa4e0c5230bed26fe1c285110b6526ee2308624936b0d9431249a1883217e24cbc63d0c7e0b442514993859e16724c8c4ed0e2e1c4c33c8765077e261e2eb8918930710fc31248af930222bc1a2812d13220b8a4c0c13904220baa4b1c44f12b70e841d883bf12af23bc374495582d208ba4a7c6790e2d24f60b187848ccb1994383493b92aa0ee2181c9bf0605246e48d863c91a323ec278461b88360eea2d8c61b127e16c2461c8390c0e2142458c40307951ade0f581ed0c7d0c2e35b830a840b0854102408b91a2065445883ad01aa028445d85170a5a230c43d83f3127619e412f8835147a229c2f683090baa021404588510102255a49dc8b1147a1c5c45d852d10f6145c46188a7061217b449e88c909fe096442884f109da05d42c4893b04951af627784ed02f21af418548b19162214412c88d1929e2012458c8b1129e23444024957846609341278149059206424a7c52f1175234649e844f024a01c4468887b0a5a22ea468c8c907de007c1c284b30e021c3449b865f015a021445d824d0a2e0acc16682c1118623443a2885e927b149c45d493b859a2342498c303076d24ae1a2824b049a063c502492780fa2942053c601089a0e14053848511c5249615287d8923f09341e386408b37166c31f491d93e224fc2d6491b8b0613b248cc5e9090a18c2486c3eb076a202c17a894c920f083c15182ea91e315740fb8a3a91d707d4018893b0b65238e4ab84aa91bb1f54154880891b722044a188b291b30f7421548d587de0e2c09489ce91670fcc1c28125139d029e1c285110c2a1d5c3ac875b0cf619a43848a170b6a16ac25581f503f6162405348af868a0b9244ec8210a4220ba448c16712f522361f78a088677031c19d488b8eae27a41d7488589a2220e26a832a81f303e408284ae9103181c144891c90fb164c31e487190b213543c2417182e225ba434c869115521be26a86b890d713544bd486989aa1b523e9c2e105e628da219c2a505461f4a06ec88710ca1e644a6402d805a10cc3d6880504c60372430c58509d9205e175881705c9216e16682e4886700b421982650f99215e166824a90a711fc31a4433805a10cc3128261054e1ec241fc98110591d4e3a9878f8ad615cc3b5c88d06911d4e45b888913ed1ce6418856b1059112e2f186388883049c25941e38b6a078c1c58a34886f0524125443384ca00b21d9c381089612aa1a8c3b106a20eca06cc0d907610dee1bd848e85db0bc417683b286f70e8c21983b086770e8c2208483086d0c3e156862881f703ec07e863483e70bc407341e38b6a16b41c087388063183415b858b0c6500b60188805005a200a0dec7f5069100b601687eb0f5a23f412a87e881c3039c36e402d8fda00b406ec8fd0fd1029e244830e805b1fdc3d6802d1002017e4a487fc805b1dd43fa87550fce03842fc83d50bee13fc10e80730b46017c3f8802d0ff610243fc83a10ffa251c3ff85ed0612078c306858901ba11fc265837b014e07c417482b30c661dac19d892313da06f411540a787421ff44a387ff014e1e3a06ec5ed0c1a16243a940a7861217b439380dd1426029c1e1402d843a17dc2fc80e10eea1fd43aa87e700be1fc41ea80730fde1dcc3f98385107e07c40f982eb05d20ab415982cd0fa2201c2278125096600b4380822b063606f44f6483f843a17dc2fc80e10eea1fd43aa87e700be1fc41c285a307aa13fc039878f0e4e1ccc49b89230456190c4a387ff107e078e0f18806907f18342c4872f0e760acc3e882ad05c9017e039852d081a107c32187f90ff608ac1d0805e8eab0aac3b040e18fea1dd413e827f05ca0bac3aa87e680bf1a7c481874f0c4a0ab43e840318062017c46680e1119220ae4a488ba902f0b2c4fd40e190a2217c415889b0f9a205c07088d1059a0ba412582e503be0a9445d8947032205a44d9481783e207dc40b82ea81c318342fc83d50bee13fc45d8947107e14b446187e310f616242f3801f0e7622c420488a707420c24070473b824a113c1c2873a90831c04257483f854a08bc0b486d2902f0a8c40b482b8f9a097c41a481982ea092a3e1c5111109017e02f87cb0f86204612f8832901f11fc406c5890bce) (ReplayFast.packedGroup 6 0x19a452585b303aa0afa056c2b3023e1f4a016c775070a0fe418b80a10bee145c3ff831311b61fe44a987f700e606f4016811f0c4a0ab43e8844f015a12ca016c613005a0b0414c82e4837b236c3fc838507f210fc05684b3024a1f442388463055a06f40a3c5670c4502b62c485e7070a0fe4380870d0e061c1c47d89370cbe23bc33483b5076216cc2eb81f10e5e238c27682b308fe0c741748a9b07a5003e19586f5014e286418b8a7f095218ac1288a351582003c20189f7002a00641e8400f912a07440398503158216242f384e9070a0fe418b82390f362224443874f0626175c1d2800f117622bc3ef8125089e12cc1da88e30e021c3423f88fb0cbe0f4c2768085063a02b2007c3f900e60bb4405800f0a0616242f38385089a2af448685550ab60ed447181d90d1a1b4417b84890d56195415f81471205074600785030b120e141fc86e313d219a438289e70b6607443cd8889110e13bc09181250252192c3ef8695115e07f42ae88ba89df22243cd89cf096622ec2278ac684a328644d586f514fe2b1451a879b11b6140c1c283f9062e227c44484ef0422080c1a2804901320942277c4a90c56227c4fb88890b12179c44a80730e9e175c27787170e261c243b2863305660ba408f89cf15862b223a7c889111a1d3c564c8bb158f22bc3ef4ac59432140c2c485e7020e1b72561c44f0966041c38049ab935629fa195c9c114320c5c53f88b50a5e0caa560c8db113d1cee160873a951f062c3bc4995814e286428189950ffa270445a49959432140c05389c514320c5c53f84ff0a060caa475c03f00522652195c9ab0655198e1a282f300910cae05084d10cc6059419548d58582092a37ac82d014e16ae51a87e8814f17dc12f882d0b56097c50c801f07f2145c41786f503f607d4300877b103e208c1c285e70b12236c4148953104e113405388e30aaa156c38d46f58b56097c50c851114fe1bd443882c1049605d446a8517105e179c2c489bf020e1c9a46ac25f10591bd640c877b103e208c288801f070a0fe42f3858911b626fc47588290e4e1cac3988953126e19ec3848827044e0c9c17a88d50dea029a2d5c25f14fe286441a85ab103320bc4a3882c8e770a6454745ab8a22065418b85a309d2179c2c488db0a7a20a44a988270e7618342d588710e4e0b0440c473b8b1214441fc85ab0e4e24dc39782b315821cec3ea82ad0c4a188c2318796958307c40fb8ac105c516ae28883850b5626fc2a981f70c462b06155880894332b045618a1906af0d5c2fb4a1984be28643fe4ac38fe2097c4104ac193c617dc2978872915f0ab44574a59855629624fbc5fb080614bc2918313116227dc39e4a7f94fe2afe55f825504c6213a55fc83304ba206a53fca7f0bed2af62268601070a0fe42f385890a061cbc53388e30ed21d9c2aa855b0e12199c33488d50b66075438d4a7f934e14bc53f8ab984aa212253fc9a70a5e20b250bc2e305ca080c53649a79316206c12c87e89317095412f87ea92171ff441682531091236e28185891321198e543866291570e1c25846638052069a127c24f022e092a113c6010c61043e0878145946a23d445b410f844e17e42d18ab913c6051408745858cf2198a2a3c5850362151a16ac2eb05c60b3c536410f87aa28d4439879b1112212412a882d134e204c2ae82d5021e0bac17182cf058e242c536887111561f7c143898a85ab0f5413e82a505261f7c438860705aa227c4c588ab082a22541bbc3a108b201c452042d58812100c45588db1129089e2d18ab9146a1e6c44488bb028a089c42482a7034309544164145859a1cd416682d50c820ddc2fb8a17028a29b40d082e8942f17e416a82cd0c820ddc25d849f14fe0f3a0a2c2cd028a19041bb8a16828b00fc02282030289285e16685f70c82285c0d0c2110342012408c8248942f0b341748a390c8227042fc89ad0b3a0d1c50b84a295770fe44c5c3851315089e4e085f911ea043c311862505d60b8c1b284bf021a27544c08abb044e0d2255dc365068e152423a863d12a6128a55cca350f8924ee49d83ba956f005400b824e9317049422a898a85ab061c16a824a956b1b3c4bb40a387c6028a531ca630e1d2ace1418287101126ae00b89aa951f09345478a109553042c04e4aa784220d12335caa70cd504461608297049a092c0c38aa9042201240888a10814717a424280a295630ad43a64aaf82c625c2556c29d0461267e0388459133e0ec2555c07108b21c3a4abc29f04e9028e1d080a3015202944ab8a0881470f8c22684af0e021c0c50988ef0c72028c46c4aa9852e29b41704a638bb62aa2481ca630506240a335c66b03512aa6481822a92af255c31c4aa78026005c0d44aa585820b8a551c1630da5237e16788de954317a42428a13126e18e411f8736953f060c3624a9d9202220254dc085023e02b233ac67501592a66426825510612a5e2a48476828b05141744a95843e0ad41224a93804e06aa548c02503552a3e088809c951b025c4db4a8b805602f252fc9d714bd240e34f88e712061d5c21a4a8988b22362543c1a500b2069a542c07700de1efa541c4551289294e3008a5293230c242f483df090a2642505c10914152a06142826c948b291430a4a7d870a12aa53dc09304a129e604b840507a129de1668a2a94eb154c21f8626888b)) (q (ReplayFast.packedGroup 6 0x1284024466b8abe00cc0e04111815604443e5866b115a23042f385ef119e2a3442747bd8b0607c42d8466b82221ef200dc01b00ca02da291c13d025e0122088c523144217e44598523082202ac088866b0bee0b3455b824d135a092c3208097012607b42518049068e04f42ce8a3f05d1148e05588b31116228408888230bf104462918110916722d451188b309a217dc5288810916b134405587c4916702ac4a388b30bf210443e248b3928e22f42f4889e8adb15b42b1822891431ecc2f787c685af2adc16b878e91171f042f687c68a47288c291482591160d0a291c8250bce17a445041118f9e179c3e340ab8a46098c1128abf005a02ac08888ce9163159c31048af8d5a233a088c2cd022122b645685e10bc62282456c8a50bda2302441c8831169223e45b850d10e50bee17d8348911b061c024480b8a2621ca403c18d0ef1148e0508807021e201c29185f904be262c4058823859a247a403c823032a02ac4038a351179148e2fb85230156097c4c58a51100d22264d68ab71325209641288c4905f05d41598248904b17b445448238156097c403481788c60d223fdc5ef109119ae33587fa902321242f8889e86071184181480b8ffe17b43fc466b8bde19aa3fdc84b0be22282335c5ed10891966335865888fb19ac23e42d58cd60b52271c66b09c51fd63358a0a8fe719ac45746638cd6198a3f7c66b14d91d8633587608fd719ac49542058cd608123f3c66b102d1d5633587548fcb19ac51b42718cd609c21a4c66b06911b8633586e0868b19ac1a242d78cd60b5a3e9c66b13a91e3e3358a72863b19ac18e474f8cd627ea36dc66b134903de33586da809319ac02440d381e203dc21d80d281571d3c055430386060eda3a7c74f0bd6179c425825f13821faa3a7c5e70f1e17e42f488a1081222b412f87ff0bbe08942fb800f0e9d1e3e2fc825f0bd202843c78409151e1fe23c7c9c104be1fec3c78225001d1b2626c86c88f1f1bec40040ab8bce177c055434d895e0d34258474f918214d445f473d87e217d2390c50306120c9a329c5870ca511061c584408137026c1e9471b870a140c2268a668e3300a40d1461786120efa1e6c4110799036e2ae861681af036c06b84ae8e2704d417040d981ae03620fac55b03e91c362eb880c8e17162428281f70aba247210cc21905d51c1e03d8a468deb02141e2466b8cd62222371c29f04611b060b5822c8d570a6431146a980fe1c82349c2a713c919b616082e48cd71354354465f8a5605bc5384659852e26044d28a168c73225403987c48c231d8c31945fb8bd220a22c5c6010e6d16062d187fd058722dc288887283f726d4311401d803a293a034c0690e3107d60fd81f5065509de16182768af311341f689f48a9b152c3b844ef926617d20edc63503b618c2271c2eb05ca085c4ea44e191de2404522448d92a21b22240c4630c4902461a98671012111ce22c83a107b21c3a0aec07b1559055e0ae81570c9d09ee2a6827a889711843104433889a180430c8751126e24641eb8a13074217a424283bf0eae27a41d7875b0e12079c39b81db0c72040c1b8800d095e12ac02782d90d260c341a5864b0dae16241c7442f8af20d042c043d187ae2a821e4c3710b150dae1b5870a86df0dbc24043558bce1f9219dc36f09190cae1b7871a864f17b4239432187ae27aa18ecab713390c561448a548627184419d42f78bd62a52053c3db0895011e01e8046805b029c01642ed8866237215fc07b0d9509462b3878e8453223c1a441fd80320c520fcc0190625053e0a7819083b30a9c4a541d58872129a0e8ca690d8106f62b4862282cb0e1428183208253208446d882882470f241e3833082231b3c4bc40a584222a42007c00f014a098c056c4e3117102ae3de88c0814b003c053802d14fe029441080ab1066177c1fd882d09a220bc28086810e7e23ec48a8531104a1df44bb86cf02ca2a1c1a240ab904a1df42c4882f031614941258aa70cd502a64808614814b003c412877d014e00b453f80a5104e02ac08f81250faa20fc088881d0152154c05688350aba202446e8658815b0ab449640a9906614341c289e70e4e24dc05440ab90660fec41f88330a1a0e1434085891066177c39f87490e8e24dc3848669096612c44f385b306aa120c2448553015602b441a855d08aa2372056c77b103e208c14c82ab103a202401881f90aae2532055c43f01561f5422a8629106902ae412877d02222074054c74505662ad2052c00f106614341c283170bbe0fec3be84a901420eb421785f50e921c240528829107e13a418980a9045212c2054c385001e20cc1fd850d0bbe17d43a3866914fe029c016874111de1d24336883f0b1216cc0f889e70e7e24dc412877d0ef6207c411811f0246049405580a902521f54193880b02220bd440e80310e8a2534159855711ba0b82052c3fb0a1a177c2fa87490e121cfc50984850c7202944f040a784ca2042016c80304c61fa2007ca7f1432029c37a800f0ffa26544e287fd0eea0c5c254862b09d2236c18987f9005a1fdc20188b1015a10e439e40ad8bf6100c27083b6805b236c3fc85890bce1ff401688050c021fd43f787730eea1fcc1c283f90472113455e890d11c615542ae855b090612243f3868d0d5606f425988b3015a0aa43e841bd8e021c0c38388fb1202) (q (ReplayFast.packedGroup 6 0x1e4a17ec01901761e943c08013002a0bf412982590efa0d6c3b742fd8f02006405d87a50026001417e8333084a111a268c50b09a121861848a5d06d91e9e05d87a512921e6a3c2c4470f011b0e12c8780888f096436542a18aca188205dc781017621820d3c447132502ee3c08005002629b401d8043008202ec43f8a730282279a05dc78114da02ec3c9800514e6004c00a840b12c102ee00281a701760a4c15382a50e821e143d38a9d0d85069e1128781000a02ec3a088ef05421b0c4da8a72817702ec3c085e5034e17d2150ca690ede29b40a08013002a02dc03283a101760ec415089830f4d29b605d87810bca095c12d81a70efa1dd42fa87411202001436a8a6d12d21e6a0d3c78104b61dd412b877d002e004c27f8a77034d26d609a8013000a00544da80b694ef24543cd4a7384ba1b2a536c00505260a9c15287850f4e0c543614a6984ba1e02430c2570ef902ee1ea87810026001400a825704ba1df43b780bd0176050436383ed0da913463ce84d10f3502ee03e80ba8f032adc3c0433b90c20cea533c1191515295614c8a1b05ca084436d45198a321d4206dc60701b529460f7847691c7009c04b839d1346148a288c4ff0bfe14420dec2ab0379053e46a82c1052a053a396c44d12bd074e1c28445123e121422984b10e5a04841e481d30b65176620d88e2881f113c2ec439d881e0e72364c2eb05ca083436d46058c0a1b22527c28d143f157450f4a4b85321892523c2c104e528de14b875302721fbc36d8a368ea70b9417582170db50e5e1cb803f0a6e173454b8752880b10141dc4a45843a09ba521c60508861852373c55d0dcd036e14380da86e318bc2c384af0962110c1b84a3d881a17e251bc20705c5176609084ae85730bac17282cb08f90a8622c898084ef0ae42ec40f5854209dc07a46538c1a06c4329436386c60c12445c0ab11151a3e0ad81f704561a3c0e04a2188aa153a50dc2eb05c604f436d4a0b9416286647f8a1792922252505c8ff112d1c362f48a13126e1c32478c38511e1153e2ae82910c3d10d64778901086907a613981e90c7d040615c826d020218d213bc2a10fde06d413b42b78a9e1de20ebc2b704d6075c31949fd867e0d1c2bd49fb867e0d1c2bf49f787820efc046801083a718c431b81d3139527ae22a88c08177005405d46198c32181c42c49e780fa105c05f49e589a620b21c6c53702da0bfc1c649dd80e22a223a9c3971435094612887530aca22da4eac54b0691274e4c786ba90eb14cc2fb454f90ea0642069c05501a507a62a781e90b39264e1d183b085f3043c3f4400980120be2110c221035e27b2105c537041518460b186ba836f263c36181b700f61842105c0270415253e0a48778926b260c257414f829e09ca43ac779008a07ac51e45d98c1a030c24485d915011ffe2c487208ab315842ac86d08d93111c1d1870e8a2315443ff851110e9154628185050fe10c96258866506490a7614e8a2e89bb141c43941538aa2054c26e4611927a08b22fdc6090c2113be1f284ee8a8f02ac364442b8aae151a1c1c3d708550db61eb836c86e30dc41c143df87be17ea2e9c5e712690bc62e982f08c23179c30848b58bda253a083c5e7020d13be2f684ee8d930f5c45a402b822e00aa2a3c60f0a8d0db62f486c8853717b44c9401180220db2028c29b00a12716152848c936b01ec4bb478f854e263a360c2a30d81160618b8580855f0abc37140df88ae00cc06f47358e6a1e3a4d5c2591035224612c8848902b224440a49a58b9a173c2b28476933b14dc102899d030e06924cec537040a2a44024499b830606924ccc72f006a1a024cac915053d05a60b4897a93270e841ec8616931706340f2494f87b20c242ea894f09e524560b7891493030e841ed83b0812305ac557400d801a0242409c81309aa25c215fc4d311710abe157898f057d03261d183a50191258e30584830c692546426884511b620f2496c98f0d8524ae4c786c6923f12141ef8a7c87070dac24980830e4a0e0c48941078b12041a48ec5210bfd06de03d86e280a3059c0db404d809a014248ac1690d611c3638683c09143025c4cd88a08deb141c18486f4921b22b42fa48e3804e0bfc29883328177004c05d46f58bea1bd439f482f80fa24ea37aca130dea20ba081c10307810a7e14f822e91bb025c05d80b900ae0c72028c05109612316269834891830cdc30c48bf8a06277245ac07712c522ce0948830905f24dc41748ad8e121d22455c4850d8920be50988fb077e175c31a882f09e113be28384ee911b1cd4446824885e3175c17840d981b212ba277c4ef0ec906ce0d985f48c23163433086109127229420e889283cb09cc125814f83ca053a178ca430c690bbe17782f110c612141df488b8c1a087407340f1801a00441e240d381a6044c078484b8fda0c543e8442b889e01dc21547c78e7e17d23cac60701cd1cb609388aa8d9312144e9436d86da1cb2356c00d002217543c8402b807a043401580b68bf70e843b1876911de19e44fe4111815617ec41b40ab822217cc36488ad0bc2179442580ab0f8e025c4db86ac85af283c16b46c982221794364879514ee22cc445879501562a343d648b391161e5408885e314ee1fe2250ca0f09421902450c5a114f1222e1308110831f148c0c789988f2b04442ef87948943) (ReplayFast.packedGroup 6 0x8d6153823490fb126c43e487f88ca116c3b8479b892e0d221ecc3a107b20ec20e9c79b03a5195e3cd86568ab31e6c2ac46cd8f361b32006c79b001921ae3cd89ca82c31e6c0b047438f361d0a35ec79b0d79078e3cd81e290d31e6c4a646498f361922328c79b0ca11a363cd868c8da31e6c36848158f36244a1a9c79b06a500e63cd80388c971e6c32542d98f360b6237ec03d02721bf20a4c1490321201e0a181708dcb0114372476b8ed60d123ffc94b10011b3e10880a5121e06aa235c21305c5111e1f6844d08d617d2188c8ad095d093e2238171149900960b181830d9e093c0b8847d004a068a17dc31109ae1b6417d47f5873203ea3f9c4150bf11fbe23487d28fd710242fc47e7884617e23f2c3930b9d1f4e22e83488a7b00ec05d853d0b991f1e2108141099d1bd62f386f48f5317c44fb41d78c1a075a080c60d0201185e2f686168f4f179c45f47958a6e1e523d2c10d147105a609e81688b3b00fc29144a98bce1672213c4a9084d11e6254847888eb12a423a4429895210a2251c4a9094513362668868898f131c43444cb899621a2264c4c910d113162628868899f133c434413f827e21a20a1c14310d104c60988868826704cc4344495892a21a222fc45f10d1117622e886888b7116c43444bf897e21a20a0c14110d112ee25d886887ff0ffc434440b881621a2203c40710d1108621088688983130443444c3898621a21ccc39910d10e561ca886887270e4c43444b9897221a225bc4b710d1127e24f8868893312644344497892e21a224dc49b10d10e461c8886888cb1194434446988d221a209bc13710d112d625a8868882f105c434446788ce21a2211c42310d110262048868882b1054434413b827621a2209c41310d11e8614c82130bfd1e7614c8628883f107c434479b8092221a3cac2130d691e4e1be845109651b6e14a86da83d30a540f4478987ce27fa3c3c3a1111502be2918187015e268a169c20905460b8a0f4c2d303d11de60f681928b9314dc549418582c6061428f8a7089c7087c3ca427189c60b8c09e80fa8387062c2e481710b3d03d613883050386032c07a469381262a2a0b9c2a7045e05cc349814912a61de23b5c76b0f0304bc05d476f8a2a18f20a9c15304e514b63ff87c683bb0a6416082731422001455281dd0a591dae1a282e30592148a3b0c17105d10b5e16682d68eab05ec442475385c209d4065847c8e9f0a0411546658cee1994379440580fa1012085c28f14a5016e1608aa505ca077c085805b00751b6e36185ff025e0c120b4c21111d1005e42e874f002e0b0446a897b0d9e262a00bc01702d20eb454c86da82d308bc0b48815085f06ec217474f90ba152c15c8a4a802f25ec0a68151045e235400b88308dc321ac45b46db918e282c3e442b988da11843b54005800a0ae236ac00514a91b2600288e28d8700143644663800a28da32cc0050ea503d600280f48bff001450d453f800a2672299c0050edd148e0028522831f00140c744a1800a1282297c0050cb111f6002847c85ab001416a44e3800a138a296c0050fe9134600287f2888f00143314379800a1fba1b9c0050ec10d6e002853e840b00141024345800a1f9a199c0050ea90c1600287e484e300141384219800a1b820b8c005068903ee00287d281ef00141bc40bb800a1d3a05ac0050db5012600288f68087001407b403b800a012200cc25b1001005e12b884c802b122407d84ae800f001400340138b320b3c3224005800a004c05d835b0a5e1aea009c00500261ac405d878111fe111a009c00500321b2c00986af0d621e0400a86bb002e094c4bb401781760d6c2fc80bb0a4e010c01d823102e202d410c40138176005c21285ff002614b41824015800a1ac43c0825312ee005400286d509a209f414982a7054621c436989710c0e1e9c478897a85fb0ab43694019800a1b0a009c0150176005c01d8019002617f4198853306e5005605d8781000a005421186cb06660964358401585fa0052361c6c30d6100563c080050d6202ec00a8013135e111a05dc0bb0f4913a62748a508a2313a4288414f89d2053a1cbc4e9072d054e27481528f0b247444142b789d20ada0f4c4e903d11df627487868eeb13a44d241e589d207923b7ca0111051bee40388828b3f28ac441459d89d222ba0c7c18f1105165e37d88828b2b2704441453f8fd6220a0c4c189110513ee27d8882830b0614441418d831a220a188c311110514f62cb888289ef13dc44144d989b2220a0c5c18b110514ee274853c81ef13a407b451f8a3e220a292c52511051486274853e8a371484441437589d20dd20c8c4e90321145e274859c832713a40c945158b2a220a27cc4f9110513d627a888289af135c44141fd89d207f223bc4e908ed13f6274853a83f313a40fc44a58a2a220a1e6c51b11050ede4a3888286c30d841b283b686b702ec2fb87a4802f005c3ba833381761e9451a879a85fb02ec3d285fd0a5e1e6a00bc7a7002e1b0c3b7879b01761e9400a8013135e0d0419f8043128e17e42ce8411132d01061638640802f1e9c3d0833f01761e9400b80410f3a145c3cd404181761e94361876f00821e24296879a802f1e9c3d080430682167c19f8019002e001427e888305fa1e243c280418f5202ec3d280410032004c0028015135e1b5425288db079a))))) (q (q (q (ReplayFast.packedGroup 6 0x47c02782b305c9013600b804f05760af415a82b307c20ef42f2881f0ef620d440e86010146208406888b31062143448685f5087e115422184510e7e1d243a387d5126e1c24334829712320dc41e4811f009a0b9c0f180f50aba2022068c0a31042005c41a8601009e0ad440e82b3090a0f842f2825b047e09743f487b1042620b406882e1023e04d429187d508aa251414888090ade05b40da81cc81a3180424283e104fa0a5c3ea845514a627ac3a8875b14261c241e2831f0955028e00b88350ef6028c41380d11059037610185228147180402782bb057a12141f085e50742028c21980d71426076407340d7889a1b743808a09048212bc06b816081a30c5c1d68885077a07f412d825d01b9005e02782b5056612141f085e504ba096c0a585f50e921c240db81d3002e1fb440080d104ae1fa2068c29911fa255c0ae80d10212196200bc3e1090a013c15982b502a6097412d85e5029617d43a487090e7e284c0db81d30e8223bc49b82bb057a005c12182a704ae207200bc48501e20ef417782990f4208d4255824100721c8c0f38897002e18a415c8541092624642eb886b06fa1ea20f3c24107420ebc0f387a8846b1e8414c843f055e1f842278897002e18a20e9c7b50f5a1f2414c821305ce047c49a41b787c217940a585f50e8e19a43a4870904ba054c02782bb057a0ad424281d3009a09041c5843f096216d409385530f3a154c18787d88297096c12e804f056a179412b823f036e1b7411a814b0986162a0a5c2a707c20e840a542438fda11ac42e414b8296113c1d880650dc621c211ac15304ae20fa0dbc48507c2284c05383c5046a0c1c12182730a1a03720a5c1b702961fb2121c29f1272162a120c6c3095d074e242873f142603c41de82ef0e921c2449b81d300221ea45308987047b161c1e4836b069a12ac229816083a7121439f8a1301e20ef417787470cd21d24384893703a605844f0415384ba096c0a941d98bb609041e04153809e0ad4159824304ae054c40e885d03b221620a9c273054e08f44b48152855f04d43a94243809e12141f086810a021cfc3868243020d09ce3d886b10fd1054e1538152846b20743f688550f6a21641538966829726543fe404f809e0ef429981fd04ba096c12b83e10bca052c300860d055e17d439f8937046a09cc41a42af8a0e140406e82af047a2012157c2af11a622ec3e287a110b10abe0b78a0d10e1052e02783bd0a6607f412e825b04ae0f842f2873713321d8c3b284ef120224cc2fa80dd0296130c11ec80103b21ff20a5c1fd109613fc0a587bf0f9a1f143dc87c902de0bfc1c68a0d09ce1ebc3da855311c9052e0a5886d00fa24f20a5c4ff004e052c4698213046f274435d414b804e05bc2ec81ab0426225a06ec8270f621fa441085d91059013e12b804f029620d430080dc8297013c12d82af01bb0e8424285e512c1023612e825b0f5a20144a6860107a21d4448a8706809f14cc12e825b07c209cc153804f029626643ff87fc809f09cc2f283e104ba0a9c1d08533090a0ef404686dd0e021cfc2fa86810a0e03743b187690cf20bbc053823d0bf61984306860b036e113c1d784ab095e013c32b40dd854e0e842428ab10e6e18dc0db860b0c12163c275844f081e256c32d83af095e0194027834b046e0372046c2730bca0f8412e82a7074214cc24283bd142624dc1e882ef01e2029c1b68ab10c6e02340db858f09d6113c2fa87410e9223bc38483af095612bc027834b10d509ce299825d04b6095c1f087b10fd209cc39f8937156227cc40e86b18f4220c2139c5e5047217d434084ff0a0e20c439c882104261e542e3802713a21de20a5c7ad0c1a0abc3f682a702ba0a7c358814b04e623f2157c6010c1a23da0dbc1b70f560abc3da49618e6e1d8c3b48679014e08f4330494d84b61ff248fc027083602fa486c3e10a1a243448f493d846624e60b1800690971eb440287070f1f24543fe4707941a1c1c425458b8f5a24e43fb44c38f1e001a11acab10b1623dc11a893d09861fda49ec07d0d961e3c3d642358dc61fb449e823491ef20145518a0d10bd1f5e0d881ad10d11b0e02784aa8b3b0504174404d890a013227ac00511ee04cc23e82e286eb084c47b82e2858b194437c4279903627143eb420d87ee17d20e5c27d05d60b9407d82c7041a2acc43840578a4602fa029c2950d8608240ee8a59016a014c02b81cb034606ac1ba84f484e709cc13c82c501a10ee6254850713d50e761ff83b8863b0e7404b859d063921be43788bc80370c243a88757142619ec4f485d513fe0f64042801a88cf119c310494b88120f2a4a3c589064d214e30085f5118227ac39f843f073224dc42984ca8f4b0a4c1a28aa50f4a02ea363c6c711291dbe24b876e8caf0d2c32b4215842a0e5a2cdc1e10b35239614388e4925711a4310491d87ca121437a49138a72107c2fe404785c60b94023847c921f11f417448f782e2050c00246cd818a031c36640d3826a01ec16a82e501a603ea478c5990075131620384c491c704cc0a1803a8987226c153892a866b0e4c19a43798732130c3b04081859208c41bc80808fcb14dc3f2405b80b62732363c4d50d8d1a4e01e8692917f025c0a080bd115f008c0b88a1c915b01f405c4887854a04ec1a2453d828604cc29e488388b6235a350c6a10e45) (ReplayFast.packedGroup 6 0x222443740898612185c1e283a7011221a211dc7bf07fe1f0211ac4831391089e142860d1502088436642158d0214ca07fc0ff157e1ec20f9c46f0d8d079e112802d097a1f2a07fc225157e14743e540e3843a0ce40d8860f148a09ac07f80e28313062435a41d988aa289a02bc07d0046015a0e9c413110505b603e891e826f009c0b6404d826e01320e6c0430426283c48b88f10b8d06de17282e3026602ea07ac18b0a4a03d2009c01311c6132a0dac46d0c4102061178345010210da0cfc3cf147e17da069c2a501a505b629881aa82d7238c174415d842a05c20a9c6670f4d052e25f82e88263092455482e88227049433a8a528213062c292859f01eb0b2c0b8847d14c903ce1c180771241037629b80dc81d3102c46e40e18d1a0e7a06ec02708420cd206cc0c7018621a2023c007029a011a06bc60114c502f60a08417017d02be10e874e814b22f446d88b6814710cc45d40478146060c02386c501e602bc06b80bd014a028c0c1841112f102de4ae890510f1029606c80f3015e035c05e83d5014605d429985e101ba029405b86c910ee140407040b7808e2a7c05140a5808e028c0c186c50a66141c06e85e101b202bc07980d7016e019405e83d50146060c0ba800504fa22842058a1d056603a422382fd014903a62f080e1112d029618b81f90a0e178439e80e10e7e1d0405287e081bb028c0c182d70d71036606b82d7042606ac29588bd0a660b5c05780050146060c07980d7017a02dc10985c905d206ac27f852b0a6a25e425481f9056601941ea827d01d2036406e842710da111c2fa82fd0e7e1d0405287da81d302bc051818301e6035c05e804708161b1206ec4a903f201941ea827d01b2109c44a84470e7a0bf439f87410fbe029649b88ef089e0bc41d84047815e03cc06b80bd000a0b5c0528423049a0b6c0d580dd01d2011c463852b117103a652488ca808f0374051818312f6035c057800501e6093416d81ab0a5603a402387de81d303740578005014603cc06b80b7017a029412682db02e2060c074816906f225ea023c0d7015e001429982d701e602f41ea80a5049a0b6c0d584ff02e20acc2f683bd04fa0de4295885311d222ec199803706ce011a06ec0d7015e028c07980bd014a108c0c18979015e03cc06b80050a660b5c05180bd07aa093416d81ab09fe17b40c1817501b903c618485ed11a103862c4892f0be9035e05180af0042067c3b040cb804e108405e40a58a6617b407980a3030602bc002827d05ae03c40658027131202f41ea841b014a0ba410988cb112e0e8421988c905fa263436a87e11062217406b8382814b17b4159817105820b6c1cb80a51196231c42e84ff006b17d401a874c819703c41de80f3015e001406580e101ea05c416d8021017a06ac2138535116d03d6079824c81c303cc0578a35084e0382065c0cb014503ce051818701e5028e0578005014611f416d8a7a819723fc0c180ca81e7024c1238a0f0075032e4bc83bd05ae032c29940d981b225e2078c2d70a6603c451a8989117a236c43940f1815e0b5c29980f501460ba40ba818302e203c41f080f281eb02bc002821105b61cd2079c5010bda03762fa873f020e1ae2057c0dd015d03c629982d7119e236c43c80a10d9e14c445c40e1817a00840b8873481b307e453c80ca81af183410e80e081971b14357891d0d71029e22c84348147068c05780210ec1023609f81310075017609f83950999013e26584c9072610b2026c07b05ca0bac07981130175011e19f83910996046c2534019884219ca00bc24102c212ba008c257009a005c02782b5090a17940088019074208ec11f808d014e1ba402386010cc1011e42f852f0fc50066008804d009e0ad4023825d0031011e068804714661f72023c15d140900663df87b5053a1eaa008c04d002e013c15a82b307c2004404680d910be0a4c023401184ba013c11f823b04b6006400b82bb057a0ad42f2801110be201444d82930145004624283e10c02115400887010e061c145098937120224cc1e282270c2a17d42a185a509d60c34350849280231154300848507c20904255805d142624dc0f980f107820f14113864b074e004436b823d09d60e3c2fa834f09390176300873f0ea217d41a186150b520a441a7838f0dae192c3bb87730f1a1db43c1816b124d00661f0801901ae036402e80ca81b311543008485074210cc1e886dd0e02036206bc019002e013c15a82b3090a0f842f2885f0526032c227890d119208fc04680a701ea284c08f884080bb006400b804f056a0f8431585f304fa0a4c42f860107720172065c6c70146013c15a825b0fda1e3c50640a3931e08c403e8a728033013c15a80d1003224b40844019809e0ad40688a2f009e006406580a30c5a0ad406882b3029603d409a8017009e0aec15e848507c209743b687bf0f9a0e8406b414b802e096c04687f68213096c3e840d788660f4406b40cb8032013c15a80d1056612141f085e50ed21d9433c8709126617d412d823f014e0f1418f84b1023e032c07ac21305c1032e3f687d1053a1fda051c04f056a034400b82b3090a1794113885f0fc609d406580bb0e2609743e64019809e0ad4051885d0146013c15a80d10566011c00c40a3809e0ad406883e10bca14342fa87490e12028a068c2931249028e1f0848513c2)) (q (ReplayFast.packedGroup 6 0x5ce0dd817285a70b4c409430f8e2a204a0dec1bd1025053e0a78812861b06ec4fd420b8416204a185c6c110250c161b9881285ff0c1440942198432204a17ec975102508061008812806f06ec01b41c98392204a17cc56910250bc60dd857e838b071440942b1837615ea104c20910250aa62bb8812854706ec15841c7838e204a0b3c16710250766154881282270a8c409400d803e0764089838700190bb61d083090e2213c2173c96f1025014602888128313148c16f8188858b02cc4d8422383de145a07ac0f5111d019e2e889f080c7088c06280670752018c37883c2803b0b9c42688b7118e0b144b283b7146a288c2fb86dd10ee200445184ff02f60c2400e42e785ce231c45b82c512ca1b7443b8a13076e288c451829b08fe121448488ca85cf1f9c46342c5918e0b143e48a2311460e0c3f342d7883e17e2162c8c704be28d44004273889e121413941a38346069401384fc8573237c25042b786a61bdc120c49104810aae0a0823b920e204a097c5530aea08ec2d640f7854e0b941718523025e03dc4fc426f8a460ba211dc1f7102507962c283be825708bc4a782b6820f0b040f240e1870a0d4c19588690d0a2784222812a81bf05c417140c18182041c47e40c18f6203843e582b90f92041c28e84bd05ae13440ee827d05561eac40986210f8a15cc2b3834905ce0bc43e780c100ca2a140e9839d05d903063da860d05ce10c410e87ab01561edc17c83bd092a0af421e823b080e03043dc850d0bea1cfc3a58741063624dc33f88ef04de2214080880d01be0dec0d882c485f31f0417681090d020be40e987be85f31e1c39f42ed8f821ee4176888485e3125c48442ed8a1a02ac29642e787aa0af418c83e911ae1efa15ec495087a132409980ce81c31f1407082bd0c4103863e282e705321ed415387b1043a17e420a87bf01560ab43d58a850556204c13e84090f82107c3dc83d505721f242a985730ace0d242188a350f5a056c347822b00661a644738a1307421edc1db850306120a6c21583c3020a251c07042e78c4a051c3f7415d82ba03d215cc107057104c60c3813085af147427a84bc85ab25243e24107820e1fba15ec45d08d2231215cc9bd0f890ad61a4846914b505e62f08984820f136c36541038ade204a046c3930119039e2828589070a0e2c1c08a1311f624dc11a80c9020e18dc31881790bae182443584ed0d1a040c18540c98a0a16241c2838b090a122435e404d887e11643ef82a50099020e205882e80c300441fb82b5043e0a1c2ef8607068623043a8875b0a0e143418d89370e1209ac136810112c618cc0eb81b10106124c3c9871d0e4a1a6c40a80e7024e032403083aa855f0a7421c84cc81a30344118429f942e225a14ec3930f8d0a563008125090a0f8c541427392820e0a106c27d055a0aac14c87db102621c410e815b0be6097c3dc80b711fe03cc43641e993a2064a0e5c2a30e2a001a0bbc50f0a9e24fc2ae85ac82cb14341064103890e040a046c08d0999054e10f82b513d904a60bb85a6821f043c41640a9889a02a2087c10f129220c2087c83f105a04a408787f3104d043e2d5801b106e07a41398829021e05943d88153106a0c243008503103e1dec12c81cb10361eec51485d284e707a423f810f062e07e4094894a83d3054c41a801b106e18040878129101a1da433c829b0fd620a20a9c1650f62043c1f9801b106e04a42fc840910520c241d081e90c2e054c37641e9821e05943d881290bf210244148a350fd2096440d801b106e1cec40e83090a0616242f3881f0ef6072c3dd84f30cce28a43b3874483a30ccc40941cb803e0c241f985030b12179c19385d5116a1afc37681790f120c8c333834b07120cea0b2c7e70253006c41b81650f62043c18b8a23025220620b2c01b04e5043e1ab8820803b17bc468401b821e1ec441683b7144620a42f6896510420c2447f8827074219f441885f908460e141ea801d106a113432d847f0c8203ec163813d103a072c00d872c803b043c3d8882d076e288c4148965104217e421183d50cfa20c451a85110fd223fc413897f03d2204c0b282f5052a20c40fb85ed0612207c3bd81d10d7e1c9c00e829d135a18f440d847f02f6297414d429d8bda0c241c285830a2e16bc27681cf0aae1c5c1b7867905350a561a08347028e22c4156847483a317b41848a1311f6246c14d416586120e840e8816483d310fc227865c821f17e433e883103d2105420f8409104e2084414810f103620b41db890908fe12ec25a849f092e0a6c1e7885b0dd20c14477890110260a5441a87970c410a564ee87d5052e036c40e410f814208e408789a683d307a414a889d0bed0a560f48821081a278c33e8295134e0b34484829d09460d1c28b86b704950a7608c89b6852b0a7c3f441e98cfa20c414a81f1105a28d43f481f703d21f5417682d483d319f4418882d052a28d43f481f7102625fc41a838507aa04940ec84550e0619944808885061220a42018827110221c40f489a6852b028417c882d110a19f414e88310e5619ec37983091052096414a429f832a26b44d3429d8cfa20c44df8583135a26aa14ac8231035083e107881284eb0a544094273801e20da121c03d025e299a101c2430a460b3c10182e28493206c153848c848f0aac409424385ca0bac168847c847b) (q (ReplayFast.packedGroup 6 0xf8401a405f8a2a075202dc76f10dd00c6457831c803b016c46a401783ea00342f9886f0bf20f5421284110846005c0e586e1003a00bc4428589043208040de89190aba02a43b1402f90e6227c45d8385090a1804226855d128500762fc842310de00340fa80170dc2072c208842507aa0a9c00e8873113e0e141d080a5090a16543fe858103ee00c4438802f0e021c9c53e8a750b6900be24285e9044a284c49b83c115621d3404289db049100762fc8017054e108c437800d03ea1b84208842507aa221451a89550c4a179c2c485510c4609bc21f812f0e4e1cc4509870905de1ab407388ab0955005e2fc8423082210941ea81f510de17cc00680a1021e0444017879f10ee22dc451801d110a0c242428a0306da284c49487010eca05cc4648601089a076c00a8016805f09cc0ca81f5021e17e42088111084610941ea800d10de017c0178873113e0b0c1c28485006221c402a806d8102242a02ac21d0c1a1214321827f01e6280c09a82ad09020bac17283190566078431a803b07be015421f86fc80631aac52583170aa610fc0fb85b50ebe12aa017c42310de06540fa8411084a00342f988850646162428281f702b6028c08380b710c61e444df87270e661cc418d88fb126e248c094823504a6254401781d110e100be1c2821d020200c4115807900ee01b432a864f01c61d0c36882d905ea157c017864c820f0c8c0fb819511b61214129883d041a041c31188710aa618341aa40a3864609f4145862503f6051c034c8171405017e13981f5021e17e42088423084a17cc437805f110a0804034828d014501a6226858907aa0d0c21987590eb602dc43187910cd21c2450389bf00d229f2051c423084a1044100800d04860a3c4388a03026a028a10cc86f0c020ccc46d887a81470864129895080bf17e4211886f04e606540fa810f082210941ea83ad10e6227c45d805f070a028c1388871051a086448542738bf210442118425001a0124439889f0ffa02942ca41bd816e229c2ae871a81a3091c0de80d10fa61892093c48507ae16241c18273024e1b744f48121126e1c1448c89f307660aec4354271823e04d44e78a030e062404085426f8fe2236c3fc420190f6236c45341f590de17cc00685f9084a1074208842310da225c44988db0a65075626781d5099907660ec8a0283d313042e641d18532041a0cfc1f70aba1f0a09dc1f702b619aa075c13b14050346234831e81170a244af4057850606da01fc03f00ad022630185550af1020612381d10a460b2410082e280e3019406840698aaa07d202fc8bb113e225445e82430865007e26784cb092a10b200dc2130a5623ac0b5400d801a03ac16a400d8b2e09c4045801b00be168c07585e7033e08e44a481e9003e227c4a9829f04be043c3d2808910e21224121800d0fbe0a9404086ba801b11341fc872d0eae27a4034875b0e121d4449b831b0c0201c4555800d0bb6075a044c08b00be168c0cf8949003e227c4a9829f089a006c13883f90c021e944388243128a047c0928345054a1f7a00fc27103d2142c00f85a3129221943cc801b0bce017c04584851322163c2c680890fbe198c438826f04861aa4219829e81130c241fc812512220224192419f833e07a60f485f6833f03ac4a4819e81130df41c380890e01022e04585f704e20fcc02f82950036180407585270a6a1ff412f810f0fd6067c44f888707422aac3ef429580be09f412181b710e20a0e05a81430cb1006e00d8949117909c643a88f284a30a4414a408b8fe6285a02fc94905da017c41589490b4605cc3ef80eb0f8a0a7c0ca825f021e022c4484173855a1204128862280bf20ac47a805f01d605cc310856b0f8a23f4137417391ea017c2d180eb08c209444a487c50c460a9c137408b81aa072c07585f702e6022a137c25f021d03ae02480ea82f70a4c0bd40eb91ea271c075424385060a1c0e5810e82f709c42ff8217016903ae47f826f0b2e17bc51180eb0036168c14f88bd10e61ff444f850b02f62182075c42304de08e400d81410bfa0f34121859d05d623fc19f839901d613342678663053210e41cd847b09d20d7219fc4230bfa090c2ce8141067209bc11c8a8b1446027a137c26f0846271c52b85fd0486167419f826f0846271c0a08a570bfa090c2ce833900360e6426684cf0872288c253433f82e2212219cc03d022e2a2a121c1410176170c12184cc84df09bc2cb427185ca1e042ff426f84de043c50c827106720cee511889e8673006c45e83391092028c13e876a86730c2424285470fbe2124156876a84e3271c439426f8bf223fc20886c7113e006c424876b04fa0a9c051c0a311790226509808883d3149c29a87fc833f22443e2401b9292006c10b80fb0c7e16fc2fb414983d206a200dc26f0f8a09c447a87fd0672006c44882e3054a067c42b859712a626b42cc814913650ce613788f50ffa0cd612f87c484e309c4176c8f50ff909c613787c5059a2242137c9c711fe165c4398a1704e209bc1638871066a0b343fe884902f6142c129821f0ff6006c15388bb1446181c176889e866b165c29a804284df237c137419f936e2aa40cf4333914e1804454400380061a92187c30f0d750cae44887fc864725fc40941cb8396204a0ddc1bb13f90c7e4ef881280a7014c409431983761b9218bc6db1025) (ReplayFast.packedGroup 6 0x1ec015413b801a168c466887105122334452813b0c0206fa094c12911990906438827f021d016642380590fd1026611280990c4d086e112821b0c4d08fe1b0893081f307ec07c862284470814111820281ab035423a423781aa0a8a01bc0d5006d08d622f8a02825b04b450140ed81da280a09cc139140504d609a8a02844f0a5c5014225855a280a03dc07b1405086e2388a0281cb039450142198c5611da106c62b094d081631e886e8407190443742018c7e21ba0fac64510dd07ce24f886e83c70b4443741e1859e21ba0edc2c710dd0756166886e83a7166443741cd8a2a21ba0e1c63b10dd033614280cc81b30a1406c41c18bbe214a064c5e70191053e1f286f480bf16f402f404d889a013200dc047003500d62f18034810f011c0a74063810e018a0dfc3dd06ed04360868338811b1084046415d859a05720dec6010c6506e62ab8652826f05bc09b41af884222fa02ec42100b90586006856c8183202c060415b87fa23e209dc7cb001a1f22070c44f07d6097c03b828b03ee056c055821d015e1a6434f869d063624dc18987090d2219a413b81d703c6110409d855701c103f6210839302820aba00fc1d30826134c00f834881f7126c437401781f6156c2aa882d00ee115400b862b10ca034c13a898910b221cc303831507d60e14239875b0c0a1c2432889cf09561be407e849081f720b422a861f0eae27a41c1833a808322dc0698613008e2124416821b01421e642e881b91172005c47f8989112a21cc22683eb070a187c3a8875b06361c244e784ab01fa11fc02088590546181c06a81af056603ec135804b035a05820dcc0471351034e0238849105a034c06240f7842604ba069c62b002e02a2062c20310dd02a612b88b8811f009c1098537046d010e437889f0c2609a40698a0301ee212402183d507da0fdc44a887300fa100430d835f05f611e412d830d0db21ff419481cc808721bc44f828504d2115430c875b0e121d5c499875106361a8c30381730f32096c2fa87fd09fe0ae4142821f10de02841598043150202a4062808e835f12ac259847f023e19143de82e882ef21bc13480d31406115430380f71092087c45c800d11fe288c45b854f112a227c408851881ef011c16688570afa1ff407b88bb0c0e0a1c44482a5140611544d6858303da148c17481f1017622dc2e881770b6222e41c28195945a21ca0b9c5df0bc61794437889f151a2122039c06f00e607cc50140e3916e17941ea80e310e6097421087c4827f22541fa86010bbe168c3cc886504fa0a9408982931406216422c8881155623043a8875d0bb60e8c1d0826509fe0c6c49b86830202075c44f87fd049e012c01e864b102a1a542ac81ff019a055429f8a8709ba062a06ec0131176180444a85df04c220b40bd82ab009a216414388c0817f212444a83a107b60acc109813f0f8a02fc4398795004e14dc06e81eb029104fe12e8848817f084c44a85df025e01d412b882c80eb09f400988bb0c021e64432829305560a94026885914061864412870f043e01d43a882f5063624dc13582270a8a18ca011c421004604fc05f416782e20b6c1cc85ce82630d1440381b682530a1c43840cd838206fc01987d681830b0c00688b881371bec35d409988c6280a02bc29300ad013e0b382e6803f11941804013802604a422e804f0c49004e0ca81c3001a06f400f842d002600f41cc814303a9013e00f804f037a0304094845d11fa003404c8171157d013e0de81950252117400680bb05be12640274099803e06f4060812908ba23f400682e911c60264098802c813306f4060812908ba23f40068abe803f06f4060812908ba23f40068abf0252117400f8399092a10f404c8299019a291c01d81b9000d026600f81730b8204a422e81db06f20af200fc01f001a070c094845d037a125421e81db018223f4016851f03f22afc0d78098803f00340e1812908ba06540de801f11c6125421e80c111fa14f40fc802d11d6026a0e1c12908ba0e4c0e184950989070e0de80c10252117447e800d005a2afc1c981bd0026084c29b81c302ba04c43ba41db825211744ec41bd8252117400689bd117204a422e89bd037a074612b82610ffa011c42441bd8252117447e89bd105906be14c80568353222c34c4195825211744de8195053a105c18141958252117400689bd11720304094845d137a23f40bfc263105905ce09480cf88ba188204cc3d30132033a06ec51f0726037401385cd09f606a20a3c5090ff904a615a85650252051c06084d304c623b44164147856a04a40a3804702e61594476826113c905ce26987fc828f051c2698848828f1594476825713c904be0a082ea82530ad400682be81b309ac54081ad01b1016612d881a8027016409485710f3604bc00987f50c8104be094857100b21f4a094c0590fde188202cc5930c7a1594233859310fa003424f81290b8a172c2cd82050076016415084b509ae07f4269852113860cc2094c565096e1882087c10f1065044605585eb103501fe03f8a02820f047c33b40f98a960ac2073c25d0f59038e06d850d066d02de1528a028153087c135826d048a06bc0d680c7018605fc34386a7048200e2047c21f047e03e4047826b04da19c433781ad018e0ada052c71f0e46193c35380751302123a051c0bb0b3901e6226861e806b)))) (q (q (ReplayFast.packedGroup 6 0x116430e875713d2025c04a87c5145a21cc1f58a23005e05da04bc07f11761fac3f3889f13ba1f1204ac00d116e0fbc55d899f10e60e844b5889e8127053435d407f854e003407c81ca80d31844116405d8c4618940fd82f900d100ee0f98202804f102c0a085f3004e032c26c809500ba11f40d1818100760e540b4803706c60d9c09184c680030004217405f83aa080202ec047026e16440ef8a6a80b70ffc11f4059803e001a01ec07f046100a620b893a803f058c4cd401382820004023876b012e28543498a8b002628740f580bb0732007c0ea81670b960d0410c84a48037000426685cb087208340e140138282000400686930176028c00f816706ba148427b8a1500bd000e12d8848800300042db85bb0006004c1b285490052024c0d281ed003600f404f81cc807b15242db85bb0026024c0d281ed043213e2014c0010b7216ec2a485b70b06006c0018365087e004c00680ff01ee167413e82b30052073402c8235007a016c0b480370391016e0068013016a08dc08188b8807b044401e81bd13ae0d0a02cc059045100a60f7821902920084042400180060174006801b005203fc001801306ca152c07b827d04261674299843f016600f402d8059046a02b41a188e10001016602c8770800300042f088210d8e141c39e40b38a6607e4006801b005203fc001801306ca152c109859d0aa610fc466822910f2043c22d8235113201dc056860112fa1d5c4f483d9114a102c36c40ad81ee004c0ed8085046e0e640e481688053004c1b2854b00520aac02482f0813f05440c9409382de0bc404840298a96000c1b28013042600a447184c10b9a14ac05982f103d60b4a014c05d0426004c11d82f10a5605bc014408d81d602dc175408583c6078401d405d8a6e0e4c4ac405b88b621fc02cc2570f1500f642882571069000612b8001108500a62e681ab073200a2016c60113e9006e00d802d000600340568365087e004c109837504fa00f402c82b305ba0574042805d08fe016c2ef815b0f9a297c1a140858a3e062c0d2405d80060dd4016801b00b20b740b88399099a0f54009815d042600f413e8365087e016e00680ad00b6060c35786d30a0e01aa02dc213001a02b40d284ff0a5601ac3e686d304c620d411d84db05e1016610982e902d6050c09981870a7e1c6200dc0030426006c01ec1d505d205ac25c81d303e9006e0018375038e0d94009854b05e21394442852b06ea084c137814b05d2006c0a184c1065e093c0fe402d808e000a005c5490409000e4b9802d0282000c21f801304c2096c005805910a209e4155829100ba00f402d83d5010a13341cc8393107a2a2c1f8809f0d8e020c2b1887e810b0d9421c854c80b710fc016800304b6098400582790026214402c82ab0522017401e80bb02820d9402d8085099a10e43b880ef0ac6152403e85cd017a0eec196882e810b004c4288399072600ec41e808503c1016e21f802d0006096c130800b04f2004c428805905560a4402e803d0aa605ec461861d0eba1a0c3a888fb142620e441d877f06ca105c210840b108603bc41e8529108a10c428983a100d6016c0f0829b061200ec27883c30096065c0cc8105019900f600988510282011401e81e30236045c046883d1516144c1ea806a80bb004c42882ab05220d9421f859d014616ec2e0805d07aa12d421081f5107a0216289806a80bb05042668439023222b4077400b82820d94009876b00160f5400f859d0146083c2e08093099a02e421c811501da03bc03e878b04f608da00fc76b0282004c0ea817105960e642668439041a2374076805d01dd002e0a0800b08b6105c02e80a301261a4c456801f1059017620b814103aa05c41658399099a08340d78a25142a07e40c685a080171dac0a083650026002c21c84b501de03b405c8119012e028c10681d480171dac13e814106ca10fc009800b106a01742ce80a30b82024c072405d83aa05c4035805d0a262082005c36500260aac015800b01dd01ae2ef81b28017004c024830c80070034401802d0006094c087802b01ce002a015c141016e06dc1758207005602ea005c14106ca004c005816101de105c03e84cd072624ea005c013001a23340bd88710c0e072c09481411006154c21f845b01fa0c3444c861d0ea21a8c00584cd0b820e641748a8b021a021401d81e10eaa0bda005c013001a233420588a50be20e842714003828200343d18867002623340508553087e213c3b5827d023a0acc0ea8171058218041cc8871026213341ea84170816226445283a10c3a29043a88757063627a41d788b90016040c0b08221046a01dc035800304cd04c600680e6823b1dac0a08013001a0d942ce80a30b82024c07280e78872058445c40e5899a047420b80e5087603ba016c5530026003412283470872116c11a80e7005a06fc401889904b2213c02b81310492044c09d830d09aa221426f826f04960bcc0c880bb03da07a417440e7848a10e41a3800d03ce154c21f80130f9a1f2c3d887ad01ce1ecc02b813102f21ed413e81130c0e0c3430e875111f60924134888509be09be0b882c905b60e6410c85cc84d31354125824d110a05d40c8850909e20114103809d060e052c1e5424983aa080a122c36513a906fe1328972816714dc32f82f1061602cc17e40e784b6039a015c11b011a) (ReplayFast.packedGroup 6 0x4c3a089010002044c51080b680030c3c01788b9000600043e289d30ffa0cf400c80130e8e19a43a0890111de1d2c3458011116e05cc43285d1033e07dc37380db1442290c1c0885900f600f444a844d011215e401686490bae076c35983af0012001a00cc0130e822404008802f117200043e283ed07c2225444f807d080a10fc118827d05261862009c011000622dc00087c5005e22e40b9816510e6004c44a807d00320f8444f80311092096c49e87fc8033004c44a802f117200043e281730022000c45b816510e617d434084ff067a1ff44e9818902d9004e01788b90022000c45b83ed0429004601788b9000622dc00087c502e6004403e889500321d0437f801310e6212400f81af0dd617d200cc03900021f14008807d112a116435d8003116e24042a7804e802700043e2801100fa225400188b7005e22e40b986ff10e6096c3fe89d3022600e400087c5002201f444a845900ca00bc45c8003116e153c3ab89e91302227c35d8611004d004600087c5028200bc45c8003116e05cc11881130526216406d875712660044424825b01c61ff400c88730dfe20bc44a40118462044c00188b7005e22e4149885901b61d5c49980010f8a05cc00f80e90bea227c1f2887300461aec0b884370465001e1168155005e22e40ce825b02ea092c424400380021f140018007011a084c015400780021f1400181410022008401788b9000e1ff40238013113e02fc03e816d0051004e00087c50006015c42c80070ffa011c424821f042604bc155828700220acc01788b9004218042d1817310ca1e6404788730106225402683f1110201d446087510eae0e8c1d284dd063624dc4f481530442075c31a81bd020206c40528492800f00043e2800302820044010802f1172001c424876b02e20b2c16d8399004a006c2678031002500961ea84170842030406e401b8036133a001c011005e22e401287fd006a21641608002806b00e401287fd00220acc01788b90042180400087c505120c5401b8034807302dc00080430f8900de3a889370e6e227c0188002806b00943fe8011056600bc45c80210c0200043e2817310e603041fb80351182227c21f804d080a2252012c0010f8a009405b807b00d1009610980210c0200bc45c80010f8a05cc22a802504161aec439818507ee13744f5802d0512154c0288858804b008401788b900021f1430081730522023c43983f7009627aa008c02100021f1401788b910ca1e6401b859d002209f40898293016e216422a8025008e2124030808f10e5009601788b914a61d5c49980010f8a1ff401c802500021f1401788b90866191c44a880b083600fa008c0010f8a00dc2ce802f11720084170811f026a04f422a8a33112a0fb402c8849008e287444f84850622004202cc0010f8a00dc2ce802f11720b8409a8a33112a0fb402c894d0a460c2c048820b058a1aea02cc021005e22e422a860100021f140b9829104b623043fe808f009713740c286ba806f00bc45c8001006e1f12021c07b046100e63fe802f117200043e28a530eae24cc0088025913e2874001401180021f1401788b90022191c424814706b5008600087c5005e22e40108025006f084c01b80ba804b008401788b900021f14012817b10b2016418a875b0e12115417482e3023e148c08981d3008607d41f086ee804300bc45c80010f8a00940bd885900b20c543ab89330eba1a0c3a8831b0512181c2d188650f320acc0ea80851092012c09e821704b6087c11d87fd04d609b40218021036206b406380c30c8e036401c84ff0ac21a5c0d581ff02aa033202cc0b7026a0b9417581e30175009602c8085004a085c0464059805e22e42ce80a3042600de3fe825b14de2122012c141055600bc45c81d5010a212410b839904b61ff4474803706d20d9c2e581c30995007e01788b911a60cf444781090ff9001e017825b11710006000802f04ba22e2000c02f11722124000815b003e1ff40128006803f00bc13288b8800300bc45c82651092024c00f8071005e22e43fe806b09fe00042cf88d304260162000c4ff005e22e400088d301e90006165817105ba044c309802f117204fc0ae81670732000418684cb00b60832035c7fd005e22e42ef88490526216405b811304fa219403585f508921d0448080db13e222dc2a9855904261f943448873012a0acc16e81c102e102563fe8213005e22e42ef85f50e7e0c6c424859f05d205ac0a181cf049e227c0788309029e05f4193862f0441024e0ea824d003e028412480fb03e6027200fc0710526216430380b704fa00bc45c83fb08aa04944a2847f04ba2124124802f117202dc12e884904fa0fec22a811304a201ac44f826509fe1ff41278211003e1aea03fc305025a04e417f80de80e3024c117402f801a00bc03887eb0fce17e42fb841f0a76026c03887e70f8a00bc1954071812a02dc01e8095016e01fc45d800d116e072c01787fd0ba222542fc85f707aa13fc0388873145a146c51e87c502562242038c44d0396067c1c28729143e13841218070812b01fc45d800d116e072c01787fd14421d5c3ac89e90cd2067c4398a2d0f8a268444a89dd147a227a017c1cb00fe22ec4e9827d016e00bc47f87c50fe600342e888b7157625b4439402f80fe22ec14988590c0e02dc13e800d0396174445b85f3112a)) (q (ReplayFast.packedGroup 6 0x2aec33b81d50ba21c0c104890105c6022c0084015800e002445c8145001a002c00188bb000220b4002828f002723fc02080171129001e000882d0ffa001c002800311760004416800b0026042c3ac86690eba248c3a8893711f618043fe828f0f32003445b801510e6242c12f87c511fe1e1444a870b0a0a1624406808700ee032442c85b3033602ba00ac00d116e001400188bb000220b4005801302161d6c38487590cd21d5c4f48751126e18043fe8455051e02ac432879904be1f1447f889500ee0fac0d383b501ae005422082f503360f244df40138ffa000441680070ffa00044168013145a0cd2009c7fd000220b419a800b001a22dc3fe80c1000622ec0028455000220b44398385149e0a3c432879911fe0c5c44a885900ee0fac30380a70c0a1c3c48183210e060e940ab84b309561bdc090849080170024009800b122622e2008c27510b1002e00c8005000220b40058013008e1f140378873000622ec0088601051e05143f98595112a07e423983f3113e029c20483cb0ec6203a008c0110033002445c40118016004c0028001105a000c45d80ab0fe6244c44a88730b2a116403b80470fd61f1444f83f30612256c23f824880172124000882d003202a2003c26111710016000800b003e00440028009008e22e43e2800f02890016008801f0016001c00188bb000220b4004804703aa22e43e289e3001a051400e88730ba2165444a863907f20e14281844d09c2001438181068023007c000882d000622ec003828d0036180400480eb1172278c006814510e616542e880110a061d444f7893703e228c4397401b803e006c005401f800220b400188bb000e0a343fe826104be22e43e2800d11fe22dc2e88895002601e43ac8669033e0652009c7fd000220b413088b904be004a00ec00b008e07540038003117600340a2896d12a617442fb887309fe0e140028139025a027444640058016000441680031176001c146800505d2089c0f888590c0e28ea00dc0eb03aa0ba401d847c80230004416800311760a34033400b9092000441680031176001c146890b04ae095445c87c5001a010400c400783b20004416807f1092242c12a80d30f89000e00387c5000600040bf40078022000e00e8003117200340a28595003606ec0118007112a254c44f8025109217e420c887311b6092402f84a3008a1df2003c0230016007445c8595001a000c1d68027044a0a6442c80211092001c2fc85f70492017c29c801f0ef9009e011800b0f8a007445c814500020094424800f0479009600580208047008c00d800b0f8a007445c8595028a000c2a98001105a02ac432879912261fac439889f00e60c241f387f3112a09541d0884903ba17e427a8859044a087403180250c1a009c115815f02b21954014848b00561b440dc85dc8057115c01982f506a20dfc4f4835880530e840f24027874206a2012c24903aa12ec0f9890e8047006c00587c5003a0004416824103ba2ae200dc00b003a22e4001824705f20aa41a489bb01a201743128895003621640108849000e08f2010c7c50002068200dc24700a6071436f400b803a22e42ca81450006000441688ff0fce011c5118989112a212444f887311b60c2406282250a8e006c23f800a803b000441687fd066a000441687fd04c2000441680210c86007445c800d144623fc3f3889f112a008c42485f90bee109429d8027004a089414c80f3043a2162013c0b1031d009645c8023109217e4212887311fe2254511889f0fce00340108001105a02ac33682e510b201540ea40238ffa0004129882c80431ff4000882d066a0004036401d8ffa0004416826104fa1ff4000882d04be242c3e28081003a0902001c00300130004010882c8007000c1a383411172188c3108225001223fc06a87e68013000441688b90006188421f8623044a003445b8347068202ac3e2806f0012225406a82d710e6097c1f987fd0b2a1fac281889f04aa2364184895b10921b7423f8947049100263e288b90c4210fc311822508ce00244d0887280130494000882d001a22dc12f838507f21ff42ca8953113e236c12a884900be09242c1847f0e421c04256400380120d2400181b51129008613187c5002300040e8882c800700241a480111092008401180031171008e3558859043624ac003c8490bee13fc00688b70bf2000400787c5000e0202010c0111092000441680090692086c35588590502087402f824903f618841238469000622e41d68001105a00843fe864304be03cc19d87c4804317e40068595008e278c28b801f88520f1c4d14011800220b400483490436004431084690152006e0068239000220b412a890b0f8a16544c48a23044621cc44f847f0612151a008c001105a02a410d801100330004416825500271f9c3e24011801a22dc11c8001105a21943cc80128013000441688650f320264067800910920044225889504ae22e400688b70027095448587c50b2a288c093889e802300040048011117200343108439044616544854011800220b44d48009801226e412440098c46033c04c8001048e0a6442c862108c2225400188b9001a17e42fb88b709fe001c00787c4800f003445b8001105a21943cc8047084a1ff4070887280070004416826104c61ff402387c48003000445d82a700e1000600188b70022) (q (ReplayFast.packedGroup 1 0xa3c00580070022002445c800d028a003c00987c48023001c00188bb000a002c22a8001105a0a3c00488b9001a051400a87c513c6049412a88731092) (ReplayFast.packedGroup 0 0x49000220b400188bb000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h50 h58 h64 h66 h73 h96 h113 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3995,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1210 96),Z2251,(R u57 Z3106 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4117,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1506,Z2383,Z3469⟩,⟨(R u7 Z720 7),Z1755,Z2652,Z3758⟩,⟨Z944,Z2025,Z2805,Z3906⟩⟩,⟨⟨⟨Z184,Z4022,Z184,Z184⟩,(R u57 Z1253 57),Z2267,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,Z1534,Z2427,Z3570⟩,⟨Z762,Z1839,Z2681,Z3823⟩,⟨Z1003,(R u57 Z2067 57),Z2858,Z3932⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4040,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1353,Z2330,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,(R u96 Z1580 96),Z2476,Z3653⟩,⟨(R u96 Z803 96),(R u101 Z1892 101),Z2700,Z3859⟩,⟨Z1102,Z2193,Z2901,Z3952⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4064,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u28 Z1409 28),Z2361,Z3382⟩,⟨Z678,(R u96 (R Z1653 u92 92) 96),(R u113 Z2570 113),Z3710⟩,⟨Z891,(R u101 Z1937 101),Z2773,Z3881⟩,⟨(R u71 Z1163 71),Z2229,(R u57 Z3001 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1219 96),Z2255,(R u57 Z3116 57)⟩,⟨⟨Z500,(R Z4121 u50 50),Z500,Z500⟩,Z1510,Z2392,Z3506⟩,⟨(R u71 Z733 71),Z1773,Z2656,Z3762⟩,⟨Z950,Z2030,Z2811,Z3916⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4026,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u28 Z1302 28),Z2271,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u28 Z558 28),Z4146,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u96 Z1540 96),Z2435,Z3596⟩,⟨Z776,Z1847,Z2685,Z3827⟩,⟨(R Z1021 u92 92),(R u57 Z2080 57),Z2871,Z3938⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4044 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1388 u89 89) u92 92),Z2339,Z3318⟩,⟨⟨(R Z621 u5 5),Z4163,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 Z1584 96),(R Z2484 u128 128),Z3661⟩,⟨(R u65 Z840 65),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2729 101),Z3863⟩,⟨Z1122,Z2214,Z2908,Z3956⟩⟩,⟨⟨⟨Z444,Z4103,Z444,Z444⟩,Z1447,Z2369,Z3388⟩,⟨Z695,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2594,Z3718⟩,⟨Z899,(R u101 Z1941 101),Z2788,Z3885⟩,⟨(R u71 Z1171 71),Z2233,(R u57 Z3011 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 Z1225 96),Z2259,(R u57 Z3124 57)⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,Z1520,Z2406,Z3531⟩,⟨(R u71 Z742 71),Z1799,Z2666,Z3786⟩,⟨Z966,Z2051,Z2829,Z3923⟩⟩,⟨⟨⟨Z264,Z4030,Z264,Z264⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2276,(R Z3232 u64 64)⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,Z1551,(R Z2460 u64 64),Z3620⟩,⟨Z791,Z1866,Z2689,Z3831⟩,⟨Z1032,(R Z2140 u58 58),(R Z2883 u64 64),Z3942⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4048,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1392 u92 92) u123 123),Z2343,Z3324⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4167,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u96 Z1589 96),(R u121 (R u113 Z2516 113) 121),Z3670⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1910 37),(R u113 (R u101 Z2745 101) 113),Z3873⟩,⟨(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),(R u57 Z2919 57),Z3960⟩⟩,⟨⟨⟨Z453,Z4107,Z453,Z453⟩,(R Z1494 u89 89),Z2375,Z3427⟩,⟨Z699,(R u37 (R u1 Z1677 1) 37),(R Z2618 u49 49),Z3724⟩,⟨Z908,(R u37 (R u7 Z1974 7) 37),Z2793,Z3898⟩,⟨Z1182,Z2237,(R u57 Z3015 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1231,Z2263,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z538,Z4137,Z538,Z538⟩,(R u96 Z1530 96),Z2412,Z3563⟩,⟨(R u71 Z749 71),Z1819,Z2677,Z3805⟩,⟨(R u28 Z975 28),Z2057,Z2841,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4034,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1341,(R u101 Z2304 101),(R Z3236 u64 64)⟩,⟨⟨(R Z595 u92 92),(R Z4155 u50 50),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1569,Z2465,Z3645⟩,⟨(R u96 Z798 96),(R u37 Z1885 37),Z2693,Z3839⟩,⟨Z1060,(R (R Z2166 u105 105) u122 122),Z2888,Z3948⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4059 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1402 28),Z2348,Z3331⟩,⟨Z668,Z1605,(R u121 (R u113 Z2529 113) 121),Z3696⟩,⟨Z869,Z1931,Z2762,Z3877⟩,⟨(R u7 Z1146 7),Z2225,(R u57 Z2925 57),Z3964⟩⟩,⟨⟨⟨Z460,Z4111,Z460,Z460⟩,(R (R Z1498 u89 89) u125 125),Z2379,Z3443⟩,⟨(R u7 Z710 7),(R Z1735 u50 50),(R u113 Z2633 113),Z3754⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z2801,Z3902⟩,⟨Z1198,Z2241,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3996,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1213 96),Z2252,(R u57 Z3110 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4118,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1507,Z2385,Z3470⟩,⟨(R u7 Z722 7),(R (R Z1761 u66 66) u97 97),Z2653,Z3759⟩,⟨Z945,Z2026,Z2806,Z3907⟩⟩,⟨⟨⟨Z185,Z4023,Z185,Z185⟩,(R u57 Z1254 57),Z2268,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u28 Z549 28),Z4143,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u96 Z1537 96),Z2430,Z3572⟩,⟨Z765,Z1842,Z2682,Z3824⟩,⟨(R Z1017 u92 92),(R u57 Z2070 57),Z2859,Z3933⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4041,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1358,Z2332,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z602,Z4160,Z602,Z602⟩,(R u96 Z1581 96),Z2479,Z3654⟩,⟨(R u96 Z804 96),(R u101 Z1895 101),(R u37 Z2703 37),Z3860⟩,⟨Z1105,Z2194,Z2904,Z3953⟩⟩,⟨⟨⟨Z410,Z4087,Z410,Z410⟩,(R u28 Z1410 28),Z2365,Z3384⟩,⟨Z685,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2580,Z3712⟩,⟨Z892,(R u101 Z1938 101),Z2780,Z3882⟩,⟨(R u71 Z1165 71),Z2230,(R u57 Z3002 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1221,Z2256,(R u57 Z3117 57)⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,Z1517,Z2394,Z3515⟩,⟨(R u71 Z736 71),Z1787,Z2657,Z3763⟩,⟨Z952,Z2031,Z2815,Z3920⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4027,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1313 u58 58),Z2272,Z3211⟩,⟨⟨(R u28 Z563 28),(R Z4147 u50 50),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u96 Z1541 96),(R Z2456 u64 64),Z3608⟩,⟨(R Z779 u32 32),Z1851,Z2686,Z3828⟩,⟨(R Z1022 u92 92),Z2086,(R Z2880 u64 64),Z3939⟩⟩,⟨⟨⟨Z334,Z4045,Z334,Z334⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2340,Z3319⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u96 Z1585 96),(R Z2485 u128 128),Z3663⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R u113 (R u101 Z2732 101) 113),Z3864⟩,⟨Z1123,(R (R Z2217 u105 105) u123 123),(R Z2909 u128 128),Z3957⟩⟩,⟨⟨⟨Z447,Z4104,Z447,Z447⟩,Z1469,Z2370,Z3390⟩,⟨Z696,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2600,Z3719⟩,⟨Z901,(R u37 (R u7 Z1962 7) 37),Z2790,Z3886⟩,⟨(R u71 Z1172 71),Z2234,(R u57 Z3012 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4011 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 Z1226 96),Z2260,Z3158⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,(R u96 Z1527 96),Z2408,Z3534⟩,⟨(R u71 Z745 71),(R Z1814 u97 97),Z2667,Z3787⟩,⟨Z969,Z2054,Z2834,Z3924⟩⟩,⟨⟨⟨Z267,Z4031,Z267,Z267⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u37 Z2278 37),(R Z3233 u64 64)⟩,⟨⟨Z583,Z4152,Z583,Z583⟩,Z1553,(R Z2461 u64 64),Z3632⟩,⟨(R u96 Z794 96),Z1868,Z2690,Z3832⟩,⟨(R Z1046 u5 5),(R Z2141 u58 58),(R Z2884 u64 64),Z3943⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4049,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1396 28),Z2344,Z3325⟩,⟨(R (R Z651 u69 69) u73 73),Z1592,(R u121 (R u113 Z2519 113) 121),Z3674⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1912 37),Z2753,Z3874⟩,⟨(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),(R u57 Z2921 57),Z3961⟩⟩,⟨⟨⟨Z456,(R Z4108 u50 50),Z456,Z456⟩,(R (R Z1495 u89 89) u125 125),Z2376,Z3430⟩,⟨Z701,Z1712,Z2619,Z3733⟩,⟨(R Z913 u66 66),(R u101 (R u71 Z1988 71) 101),Z2796,Z3899⟩,⟨Z1186,Z2238,Z3052,Z3988⟩⟩⟩,⟨⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R u57 Z1239 57),Z2264,(R Z3182 u64 64)⟩,⟨⟨(R Z540 u73 73),Z4138,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1531,Z2414,Z3566⟩,⟨(R u71 Z751 71),Z1821,Z2678,Z3806⟩,⟨(R u28 Z981 28),Z2059,Z2847,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4036,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 Z1342 28),(R u101 Z2311 101),Z3257⟩,⟨⟨(R Z596 u92 92),(R Z4156 u50 50),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1571,Z2468,Z3649⟩,⟨(R u96 Z800 96),(R u37 (R Z1888 u5 5) 37),Z2694,Z3840⟩,⟨Z1076,(R (R Z2167 u105 105) u122 122),Z2889,Z3949⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4060,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1403 28),Z2356,Z3333⟩,⟨Z671,(R u96 Z1634 96),(R u121 (R u113 Z2532 113) 121),Z3699⟩,⟨Z875,(R u101 Z1932 101),Z2767,Z3878⟩,⟨(R u7 Z1149 7),Z2226,(R u57 Z2928 57),Z3968⟩⟩,⟨⟨⟨Z478,Z4112,Z478,Z478⟩,(R (R Z1499 u89 89) u125 125),Z2380,Z3445⟩,⟨(R u7 Z713 7),Z1749,Z2639,Z3755⟩,⟨Z926,Z2011,Z2802,Z3903⟩,⟨Z1201,Z2242,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,Z2253,(R u57 Z3111 57)⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,Z1508,Z2388,Z3472⟩,⟨(R u7 Z723 7),(R (R Z1763 u66 66) u97 97),Z2654,Z3760⟩,⟨Z947,Z2028,Z2807,Z3908⟩⟩,⟨⟨⟨Z186,Z4024,Z186,Z186⟩,Z1288,Z2269,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u28 Z552 28),Z4144,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u96 Z1538 96),Z2432,Z3586⟩,⟨Z771,Z1843,Z2683,Z3825⟩,⟨(R Z1018 u92 92),(R u57 Z2074 57),Z2860,Z3934⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4042,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1367,Z2333,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z605,Z4161,Z605,Z605⟩,(R u96 Z1582 96),(R Z2482 u128 128),Z3656⟩,⟨Z806,(R u101 Z1896 101),(R u37 Z2716 37),Z3861⟩,⟨Z1109,Z2195,(R Z2906 u128 128),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z440,(R Z4091 u50 50),Z440,Z440⟩,(R u28 Z1414 28),Z2366,Z3385⟩,⟨Z688,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2586,Z3713⟩,⟨Z894,(R u101 Z1939 101),Z2781,Z3883⟩,⟨(R u71 Z1167 71),Z2231,(R u57 Z3003 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4001,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u96 Z1222 96),Z2257,(R u57 Z3118 57)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,Z1518,Z2401,Z3519⟩,⟨(R u71 Z739 71),Z1788,Z2664,Z3764⟩,⟨Z958,Z2033,Z2817,Z3921⟩⟩,⟨⟨⟨Z261,(R Z4028 u50 50),Z261,Z261⟩,(R (R Z1335 u89 89) u92 92),Z2273,Z3226⟩,⟨⟨Z568,Z4148,Z568,Z568⟩,(R u96 Z1542 96),Z2457,Z3610⟩,⟨(R u96 Z787 96),Z1860,Z2687,Z3829⟩,⟨Z1025,Z2117,(R Z2881 u64 64),Z3940⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4046,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2341,Z3321⟩,⟨⟨Z641,Z4165,Z641,Z641⟩,(R u96 Z1586 96),(R Z2486 u128 128),Z3665⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1907 37),(R u101 Z2736 101),Z3866⟩,⟨Z1124,(R Z2218 u105 105),(R Z2910 u128 128),Z3958⟩⟩,⟨⟨⟨Z450,Z4105,Z450,Z450⟩,Z1470,Z2372,Z3410⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),(R Z2615 u49 49),Z3721⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),Z2791,Z3895⟩,⟨(R u71 Z1174 71),Z2235,(R u57 Z3013 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4013,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1227,Z2261,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z526,(R Z4134 u50 50),Z526,Z526⟩,(R u96 Z1528 96),Z2409,Z3545⟩,⟨(R u71 Z746 71),(R Z1817 u97 97),Z2674,Z3789⟩,⟨Z970,Z2055,Z2837,Z3925⟩⟩,⟨⟨⟨Z287,Z4032,Z287,Z287⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2291 37),(R Z3234 u64 64)⟩,⟨⟨Z585,(R Z4153 u50 50),Z585,Z585⟩,Z1566,Z2462,Z3633⟩,⟨(R u96 Z796 96),Z1869,Z2691,Z3833⟩,⟨Z1051,(R Z2143 u58 58),(R Z2885 u64 64),Z3944⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4056,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1397 28),Z2345,Z3327⟩,⟨Z652,Z1597,(R u121 (R u113 Z2523 113) 121),Z3677⟩,⟨Z864,(R u37 Z1913 37),Z2755,Z3875⟩,⟨(R u7 Z1139 7),Z2223,(R u57 Z2922 57),Z3962⟩⟩,⟨⟨⟨Z458,Z4109,Z458,Z458⟩,(R (R Z1496 u89 89) u125 125),Z2377,Z3437⟩,⟨Z702,Z1723,(R u113 Z2624 113),Z3752⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2797,Z3900⟩,⟨Z1189,Z2239,(R (R Z3073 u58 58) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨Z160,Z4018,Z160,Z160⟩,(R u57 Z1242 57),Z2265,(R Z3183 u58 58)⟩,⟨⟨(R Z541 u73 73),Z4140,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1532,Z2415,Z3568⟩,⟨Z754,Z1822,Z2679,Z3820⟩,⟨Z993,Z2060,Z2855,Z3930⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4038,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1344 28),(R (R Z2325 u105 105) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z597 u92 92),(R Z4157 u50 50),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1572,Z2472,Z3651⟩,⟨(R u96 Z801 96),(R u101 Z1889 101),Z2696,Z3854⟩,⟨Z1077,Z2170,Z2891,Z3950⟩⟩,⟨⟨⟨Z386,Z4061,Z386,Z386⟩,(R u28 Z1404 28),Z2358,Z3337⟩,⟨Z675,(R u96 Z1635 96),(R u113 (R Z2537 u97 97) 113),Z3707⟩,⟨Z878,(R u101 Z1933 101),Z2768,Z3879⟩,⟨(R u71 Z1158 71),Z2227,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3971⟩⟩,⟨⟨⟨Z482,Z4113,Z482,Z482⟩,Z1500,Z2381,Z3456⟩,⟨(R u7 Z714 7),Z1750,(R Z2645 u123 123),Z3756⟩,⟨Z938,Z2022,Z2803,Z3904⟩,⟨(R Z1203 u32 32),Z2243,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z3993 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3998,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u96 Z1217 96),Z2254,(R u57 Z3112 57)⟩,⟨⟨Z497,(R Z4120 u50 50),Z497,Z497⟩,Z1509,Z2389,Z3505⟩,⟨(R u7 Z725 7),Z1765,Z2655,Z3761⟩,⟨Z948,Z2029,Z2808,Z3915⟩⟩,⟨⟨⟨Z187,Z4025,Z187,Z187⟩,(R u28 Z1291 28),Z2270,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u28 Z554 28),Z4145,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u96 Z1539 96),Z2434,Z3589⟩,⟨Z773,Z1844,Z2684,Z3826⟩,⟨(R Z1020 u92 92),(R u57 Z2076 57),Z2865,Z3936⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4043,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1384,Z2335,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z609,Z4162,Z609,Z609⟩,(R u96 Z1583 96),Z2483,Z3658⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R Z2722 u49 49),Z3862⟩,⟨Z1120,Z2203,(R Z2907 u128 128),Z3955⟩⟩,⟨⟨⟨Z441,Z4097,Z441,Z441⟩,(R (R u28 Z1417 28) u32 32),Z2367,Z3386⟩,⟨Z694,(R (R u96 Z1656 96) u128 128),(R Z2593 u122 122),Z3716⟩,⟨Z895,(R u101 Z1940 101),Z2784,Z3884⟩,⟨(R u71 Z1169 71),Z2232,(R u57 Z3010 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1223 96),Z2258,(R u57 Z3123 57)⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,Z1519,Z2404,Z3530⟩,⟨(R u71 Z740 71),Z1791,Z2665,Z3784⟩,⟨Z961,Z2034,Z2824,Z3922⟩⟩,⟨⟨⟨Z263,Z4029,Z263,Z263⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2275,Z3231⟩,⟨⟨Z577,Z4149,Z577,Z577⟩,Z1545,(R Z2458 u64 64),Z3613⟩,⟨(R u96 Z790 96),Z1865,Z2688,Z3830⟩,⟨Z1028,(R Z2138 u58 58),Z2882,Z3941⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4047,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2342,Z3322⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4166,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u96 Z1588 96),(R Z2487 u128 128),Z3666⟩,⟨(R u65 Z849 65),(R u37 Z1908 37),(R u101 Z2742 101),Z3868⟩,⟨Z1129,(R (R Z2219 u105 105) u123 123),(R Z2911 u128 128),Z3959⟩⟩,⟨⟨⟨Z452,Z4106,Z452,Z452⟩,Z1472,Z2374,Z3425⟩,⟨Z698,(R u37 (R u1 Z1672 1) 37),(R Z2616 u49 49),Z3722⟩,⟨Z905,(R u37 (R u7 Z1973 7) 37),Z2792,Z3896⟩,⟨(R u71 Z1175 71),Z2236,(R u57 Z3014 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4015,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 Z1228 96),Z2262,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,(R u96 Z1529 96),Z2411,Z3550⟩,⟨(R u71 Z748 71),Z1818,Z2675,Z3791⟩,⟨(R u28 Z972 28),Z2056,Z2839,Z3926⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4033,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2299,(R Z3235 u64 64)⟩,⟨⟨(R Z593 u92 92),(R Z4154 u50 50),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1568,Z2463,Z3644⟩,⟨Z797,(R u37 Z1875 37),Z2692,Z3835⟩,⟨Z1054,(R (R Z2164 u105 105) u122 122),Z2886,Z3946⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4057,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1398 28),Z2347,Z3328⟩,⟨Z664,Z1598,(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨Z866,(R u37 Z1915 37),Z2757,Z3876⟩,⟨(R u7 Z1145 7),Z2224,(R u57 Z2924 57),Z3963⟩⟩,⟨⟨⟨Z459,Z4110,Z459,Z459⟩,(R Z1497 u125 125),Z2378,Z3439⟩,⟨Z704,Z1727,Z2627,Z3753⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),Z2799,Z3901⟩,⟨Z1195,Z2240,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3990⟩⟩⟩,⟨⟨⟨⟨Z161,Z4020,Z161,Z161⟩,(R u57 Z1248 57),Z2266,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z545 u73 73),(R Z4141 u50 50),(R Z545 u73 73),(R Z545 u73 73)⟩,Z1533,Z2418,Z3569⟩,⟨Z758,Z1824,Z2680,Z3821⟩,⟨Z1002,Z2061,Z2856,Z3931⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4039,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1347 28),Z2329,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z598 u92 92),Z4158,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1574 u32 32),Z2474,Z3652⟩,⟨Z802,(R u101 Z1891 101),Z2697,Z3858⟩,⟨Z1098,Z2191,Z2892,Z3951⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4063,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1408 28),Z2359,Z3339⟩,⟨Z677,(R u96 Z1646 96),(R u113 Z2568 113),Z3708⟩,⟨Z881,(R u101 Z1936 101),Z2769,Z3880⟩,⟨(R u71 Z1161 71),Z2228,(R u57 Z3000 57),(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z485,Z4115,Z485,Z485⟩,Z1505,Z2382,Z3458⟩,⟨(R u7 Z719 7),Z1752,Z2647,Z3757⟩,⟨Z940,Z2023,Z2804,Z3905⟩,⟨(R Z1207 u32 32),Z2250,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
