import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100067638165556) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 7315628109) (lf 2040021)) (node (lf 385055) (lf 16040468655) (lf 48934106603545) (lf 3260687)) (node (lf 118209782145171) (lf 12953510057) (lf 1843297) (lf 3506497)) (node (lf 18143888220177) (lf 175926223028256) (lf 7181459499) (lf 3391859))) (node (node (node (lf 2483134469) (lf 16644522042) (lf 2483134469) (lf 2483134469)) (lf 10920688686960707141640) (lf 1827023) (lf 1024123)) (node (lf 14027202705) (lf 62125695672361) (lf 136903762026649) (lf 3277083)) (node (lf 1269787) (lf 11585104751532957909034) (lf 9445746397716005126304) (lf 3342673)) (node (lf 88521223381137) (lf 125907571875973) (lf 132507057823917) (lf 3408255))) (node (node (node (lf 1237127) (lf 1867983) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 132505178546321) (lf 7986733119)) (node (lf 29139004497941) (lf 106114751766673) (lf 68725987057755) (lf 3424553)) (node (lf 10478164982626875818004) (lf 139100905906333) (lf 130857454854342) (lf 3277151)) (node (lf 11476983971) (lf 40136939708425) (lf 1080995317913796814) (lf 2031751))) (node (node (node (lf 92919001325701) (lf 16913301628) (lf 92919001325701) (lf 92919001325701)) (lf 8707655931444491223180) (lf 990910679573102740) (lf 3227907)) (node (lf 30238247673875) (lf 169328347856932) (lf 123709890928797) (lf 3522869)) (node (lf 6375596055) (lf 4228309039) (lf 132506789404841) (lf 3424615)) (node (lf 125905692565637) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 16644276252)))) (node (node (node (node (lf 1335429) (lf 16644472884) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 15906513101) (lf 1876181)) (node (lf 1433759) (lf 12819226791) (lf 53332287332425) (lf 3211543)) (node (lf 10330320810210796666888) (lf 16711606441) (lf 53332555735073) (lf 3211591)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 130857723322538) (lf 3449251))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 62128917192777) (lf 1007723)) (node (lf 3422724115) (lf 62126769446953) (lf 136903761928345) (lf 3490077)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 6913024035) (lf 3490133)) (node (lf 123705863938193) (lf 7822338331541218279556) (lf 130307497500845) (lf 3539327))) (node (node (node (lf 22541129293829) (lf 15302557780) (lf 22541129293829) (lf 22541129293829)) (lf 1053944579064422562) (lf 6107603027) (lf 1720442135784439870)) (node (lf 46732801155093) (lf 132504104607913) (lf 53332555767885) (lf 3195179)) (node (lf 103914654638221) (lf 35738356244511) (lf 1908841) (lf 3440993)) (node (lf 29140078338083) (lf 99135164195684672269221896) (lf 1974385) (lf 98966247473176))) (node (node (lf 110512261177481) (lf 1433647) (lf 103367511432038939215151126) (lf 3293443)) (node (lf 47832447000599) (lf 169328347742228) (lf 1826911) (lf 3473719)) (node (lf 10671579287) (lf 106115691405487) (lf 132506789388489) (lf 3178857)) (node (lf 56627600613411) (lf 12175328519692063703106) (lf 1007735) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 14832738445) (lf 974951)) (node (lf 3288473613) (lf 1450033) (lf 119311441764505) (lf 3375385)) (node (lf 10330573015638421438472) (lf 12953395353) (lf 12986944727638820388896) (lf 3490121)) (node (lf 87046200935750735069642768) (lf 811075) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 11074183301) (lf 1867971) (lf 11074183301) (lf 11074183301)) (lf 32438613270563) (lf 101553901283135817486237712) (lf 2072701)) (node (lf 10403094675) (lf 97318524526761) (lf 6376087579) (lf 3277089)) (node (lf 102814874558611) (lf 103366643761306) (lf 57731273482311) (lf 3473751)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 7584211051) (lf 12214255623))) (node (node (node (lf 22541666230281) (lf 15302574166) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786292772) (lf 51132995624981) (lf 141303956250849)) (node (lf 83418980732527781374738436) (lf 3959857203) (lf 68725987057693) (lf 3457325)) (node (lf 8117414157133615890572) (lf 4362592311) (lf 62129453998121) (lf 3162467)) (node (lf 10773096719422698307588) (lf 128106595147973) (lf 62129856716849) (lf 10201194520))) (node (node (lf 24740152582149) (lf 3154468903) (lf 999917878962077846) (lf 3457285)) (node (lf 84023517438318590189256710) (lf 11437512784544503578662) (lf 6376087639) (lf 3391803)) (node (lf 14966841503) (lf 105015911309487) (lf 136905372803241) (lf 3211631)) (node (lf 30239724199971) (lf 1794243) (lf 1007699) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 15302311990) (lf 1089541) (lf 1089541)) (lf 57727112241189) (lf 778319) (lf 7986798647)) (node (lf 5436088337) (lf 62125695688745) (lf 136903762043081) (lf 3522841)) (node (lf 14563877013) (lf 864791196094234776) (lf 141302345474265) (lf 3260747)) (node (lf 106113677910173) (lf 46734412161093) (lf 132507057873125) (lf 3506557))) (node (node (node (lf 188423) (lf 15302459464) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 123709085556881) (lf 1711436586065690716)) (node (lf 29138736029715) (lf 132504104607919) (lf 14967070875) (lf 3211559)) (node (lf 120409073868947) (lf 103916399599773) (lf 108203214782563847118798886) (lf 3277149)) (node (lf 6644097059) (lf 8486430125394151096454) (lf 7449927727) (lf 14362001415))) (node (node (node (lf 79790579942186610048679940) (lf 16644833376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130303739125901) (lf 12544200349672429731860) (lf 1157563659344281792)) (node (lf 117108525703317) (lf 3691405347) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 6375612447) (lf 34638576148511) (lf 128108608659657) (lf 3309923)) (node (lf 125905692565667) (lf 119310502125705) (lf 13577312605488242360368) (lf 131951596797976))) (node (node (lf 95118293082253) (lf 7449600047) (lf 122060220711062) (lf 3178761)) (node (lf 100615985504407) (lf 12282290327) (lf 123710025195679) (lf 3350935)) (node (lf 35736342749213) (lf 860289795624386718) (lf 7449976939) (lf 3408241)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 679987) (lf 138549740404776))))) (node (node (node (node (node (lf 286725) (lf 105565196386356) (lf 286725) (lf 286725)) (lf 100617059360931) (lf 6241755149) (lf 2039989)) (node (lf 9961593105864873607174) (lf 11745452199) (lf 53332287348809) (lf 3293455)) (node (lf 118209782210711) (lf 12953510041) (lf 53332690051161) (lf 3522881)) (node (lf 35736342732825) (lf 175926222913568) (lf 109412288176133265261609002) (lf 3424627))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929636) (lf 1958095) (lf 8389615723)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 136904298930377) (lf 3293467)) (node (lf 32437673631771) (lf 11585104751532957909018) (lf 9445746397715736690848) (lf 3375445)) (node (lf 106113677893785) (lf 117111747289221) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 1368199) (lf 2031695) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 132506252353681) (lf 7449862207)) (node (lf 46731190542357) (lf 132504104607917) (lf 68725718605909) (lf 3457321)) (node (lf 10478164982626875768844) (lf 9298010295745849426076) (lf 130857454854310) (lf 3318163)) (node (lf 93469629776035) (lf 57729259970569) (lf 1080995317913600174) (lf 85772107743256))) (node (node (node (lf 110511187370117) (lf 16644882534) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488486540) (lf 1761367) (lf 3252619)) (node (lf 47830433718291) (lf 169328347856916) (lf 123709890863261) (lf 3359031)) (node (lf 6375858207) (lf 4228309023) (lf 136904835915977) (lf 3457383)) (node (lf 8412526037914533249156) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 94569274638376)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 14832738501) (lf 1876149)) (node (lf 927837191354318982) (lf 16040452263) (lf 53332287332377) (lf 3227927)) (node (lf 10330573015638421454868) (lf 16711606425) (lf 12986944728738600517712) (lf 3227975)) (node (lf 53328528744465) (lf 565315) (lf 1941613) (lf 3187075))) (node (node (node (lf 13221568645) (lf 16644571200) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 53331750363153) (lf 1007707)) (node (lf 1812127763) (lf 62125695639569) (lf 9150562459341049888920) (lf 3522845)) (node (lf 10404368998033204142098) (lf 104466222637226) (lf 13060772241828601151522) (lf 3539285)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 9298226494919463764140) (lf 10200743943))) (node (node (node (lf 22541666164741) (lf 126458065109076) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 5704933395) (lf 1720442135247568958)) (node (lf 29139004465157) (lf 132504104607889) (lf 68725987057749) (lf 3244331)) (node (lf 6936696433977169445004) (lf 4362592315) (lf 62129454243913) (lf 3490145)) (node (lf 29140078370853) (lf 99135754527523827993837576) (lf 62129856946281) (lf 100065759117336))) (node (node (lf 6198790635083801870468) (lf 3288719403) (lf 103367511405016791359471638) (lf 3326211)) (node (lf 47832446984211) (lf 1499191) (lf 6510338139) (lf 3506487)) (node (lf 12819095707) (lf 106115691405471) (lf 132506789388457) (lf 3211625)) (node (lf 30239724216359) (lf 1679555) (lf 974931) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 8707854109071898083468) (lf 974935)) (node (lf 2214731785) (lf 26941189365801) (lf 123709622509769) (lf 3408153)) (node (lf 10268893333) (lf 16711688361) (lf 141302345490653) (lf 3539273)) (node (lf 87046201075363972919820304) (lf 1614019) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 13221798021) (lf 2031683) (lf 13221798021) (lf 13221798021)) (lf 58827831877675) (lf 101553901350691461298487312) (lf 1711436586065690716)) (node (lf 10403111059) (lf 106114751783085) (lf 104576584825608357357961242) (lf 3326241)) (node (lf 120409073885339) (lf 104466155389082) (lf 61029808365607) (lf 3490135)) (node (lf 2617548835) (lf 98531217821735768159698950) (lf 7584211047) (lf 12214919222))) (node (node (node (lf 40133852274697) (lf 16644751446) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786243596) (lf 51133264076821) (lf 141303956250817)) (node (lf 86321931657363) (lf 3557187619) (lf 68725718556749) (lf 3522861)) (node (lf 2214846491) (lf 4362592303) (lf 1621357445551800392) (lf 3195235)) (node (lf 95119098552483) (lf 110514274869385) (lf 62129722499121) (lf 117657945423896))) (node (node (lf 24740957921293) (lf 7449468971) (lf 122060287959190) (lf 3482023)) (node (lf 84023517546408279781031942) (lf 11437512784544503578646) (lf 6376054815) (lf 3440955)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 132506789159081) (lf 3285391)) (node (lf 56628540137507) (lf 1925315) (lf 1007667) (lf 117659019165736)))) (node (node (node (node (lf 1409359877) (lf 16644489270) (lf 1409359877) (lf 1409359877)) (lf 57727649128487) (lf 909391) (lf 7986667575)) (node (lf 10805715081) (lf 62126769446959) (lf 119311441666201) (lf 3162395)) (node (lf 10805780617) (lf 1116992775226982552) (lf 9445746397716005191888) (lf 3293515)) (node (lf 123705863954589) (lf 46734143692805) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 319495) (lf 16644636744) (lf 319495) (lf 319495)) (lf 10994736881380318601250) (lf 132505178579089) (lf 1711436586065690716)) (node (lf 46730922074131) (lf 106114751766697) (lf 122060556427418) (lf 3309863)) (node (lf 981871590655615122) (lf 139100906021037) (lf 108203214755541699262988326) (lf 3162463)) (node (lf 87650737709102135901454371) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 1867783))) (node (node (node (lf 79791760605864921497911300) (lf 15436906598) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739076749) (lf 12544182333624451366932) (lf 1157563659344150720)) (node (lf 117108525670533) (lf 3691405331) (lf 123709890978005) (lf 3424565)) (node (lf 2080595991) (lf 4228341815) (lf 128108608659625) (lf 3342691)) (node (lf 95119098552453) (lf 128106595147913) (lf 13577312604388730732592) (lf 16644243480))) (node (node (lf 95118293049477) (lf 11879702699) (lf 1777753) (lf 3162383)) (node (lf 118208171548823) (lf 104465886920854) (lf 123710025162911) (lf 3375425)) (node (lf 35736342749209) (lf 1581121) (lf 7315742819) (lf 3457393)) (node (lf 96218610196643) (lf 6241787981) (lf 13651140118577370775602) (lf 100067101294636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 7315496973) (lf 2072805)) (node (lf 1302673) (lf 12819226795) (lf 53332287348761) (lf 3326223)) (node (lf 6715326495144419672198) (lf 16711688375) (lf 53332690051105) (lf 3547567)) (node (lf 35736342732817) (lf 17248559295) (lf 16040960235) (lf 3539315))) (node (node (node (lf 4630814725) (lf 15302393920) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 1712209) (lf 8389615707)) (node (lf 1543675923) (lf 62126769446957) (lf 123709622395033) (lf 3326235)) (node (lf 32437539397651) (lf 11585104749883086422042) (lf 9445746396616225063072) (lf 3391829)) (node (lf 123705863938201) (lf 125907840311429) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 1630343) (lf 2031823) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 8855378520966094717072) (lf 1720442135784570974)) (node (lf 29138736029701) (lf 132503030833297) (lf 51133398294557) (lf 3506473)) (node (lf 88521223397517) (lf 1564735) (lf 127558852591782) (lf 3342687)) (node (lf 1351717) (lf 57730333745161) (lf 1080995317645164718) (lf 92369177608216))) (node (node (node (lf 110512261111941) (lf 16644964464) (lf 110512261111941) (lf 110512261111941)) (lf 8707709974640019669132) (lf 52232641470487) (lf 3260675)) (node (lf 30238650343447) (lf 1387137825643986964) (lf 121510330736797) (lf 3408183)) (node (lf 12819112095) (lf 96111964126363120197550110) (lf 128108608430249) (lf 3506535)) (node (lf 1368103) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 13758931085) (lf 1745077)) (node (lf 1187857) (lf 16040583343) (lf 48933972287513) (lf 3277079)) (node (lf 10330573011789929414664) (lf 16711688373) (lf 12986944728738600517664) (lf 3342663)) (node (lf 53330676293657) (lf 581699) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 10000375941) (lf 14227767363) (lf 10000375941) (lf 10000375941)) (lf 1400875) (lf 62127843385361) (lf 1007675)) (node (lf 5570224147) (lf 62126769446929) (lf 1794139) (lf 3178785)) (node (lf 10404369013426501148690) (lf 104466222637210) (lf 1062977070777794724) (lf 3359063)) (node (lf 123705863905425) (lf 1630279) (lf 1957999) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 16644735060) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416811) (lf 6107619411) (lf 1720439936224313406)) (node (lf 46732801187861) (lf 8855301943827497287824) (lf 53332555767837) (lf 3309867)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 62129454243881) (lf 3514795)) (node (lf 29139809902597) (lf 99135754527527676485877768) (lf 62129856946257) (lf 10201096216))) (node (node (lf 7379382255801213173892) (lf 3288719399) (lf 103367511432038939215052822) (lf 3350935)) (node (lf 47832447049751) (lf 34638307581975) (lf 6510338135) (lf 3522871)) (node (lf 14966579355) (lf 106115691372719) (lf 128108474212521) (lf 3359083)) (node (lf 56628003282983) (lf 1794253) (lf 974899) (lf 109962437656616)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 663631) (lf 974903)) (node (lf 5435957257) (lf 35737416622125) (lf 136904298930391) (lf 3424537)) (node (lf 14563877015) (lf 16711688345) (lf 141302345490641) (lf 3195211)) (node (lf 87046201075363972919787536) (lf 1630403) (lf 68726792233005) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 2031811) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438747488291) (lf 123709085556937) (lf 208915598884972)) (node (lf 84672462880915) (lf 132503030849709) (lf 14967087323) (lf 3359011)) (node (lf 102815008776339) (lf 106115557187757) (lf 56631493189671) (lf 3539287)) (node (lf 2885984291) (lf 127008023060679) (lf 7584210991) (lf 1105987))) (node (node (node (lf 40134926016521) (lf 15302656096) (lf 40134926016521) (lf 40134926016521)) (lf 97318390292645) (lf 51132995510293) (lf 141303956119745)) (node (lf 117108525670547) (lf 3557187603) (lf 68725718556701) (lf 3178801)) (node (lf 2214846487) (lf 4362592287) (lf 1621357445551800360) (lf 3228003)) (node (lf 125905424130211) (lf 128107132035271) (lf 13577312605488510992432) (lf 15302066200))) (node (node (lf 42333143932933) (lf 4228243495) (lf 118761685827734) (lf 3514795)) (node (lf 100615582834835) (lf 11437512780695877238806) (lf 105784551419033653416149022) (lf 3522875)) (node (lf 1318945) (lf 864796144299262110) (lf 9150666052578913616040) (lf 3342703)) (node (lf 56628540203047) (lf 1925339) (lf 811091) (lf 15302197288)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 57727112241161) (lf 1712335) (lf 2040041)) (node (lf 11879456905) (lf 35737416605737) (lf 136903762043033) (lf 3195163)) (node (lf 14563942553) (lf 1116998272785121432) (lf 8302034753247350751392) (lf 3342667)) (node (lf 123705863954585) (lf 11953832472922519257092) (lf 130307900350637) (lf 3359103))) (node (node (node (lf 581639) (lf 14227767375) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 132506252353737) (lf 208915598770268)) (node (lf 29139004465171) (lf 97318390276241) (lf 1810525) (lf 3326247)) (node (lf 1286173) (lf 139100906021021) (lf 108203214782563847118569510) (lf 3211615)) (node (lf 11208532131) (lf 1646665) (lf 132507192090855) (lf 1867911))) (node (node (node (lf 84122371432581) (lf 16107995248) (lf 84122371432581) (lf 84122371432581)) (lf 6936768500368374268044) (lf 12544200348022960848916) (lf 3162371)) (node (lf 7822230218758660702340) (lf 3959840803) (lf 123709890977949) (lf 3473717)) (node (lf 6375596059) (lf 4228341807) (lf 136905372803303) (lf 3359079)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 9445818464107210014928) (lf 100066027552796))) (node (node (lf 112711552966797) (lf 11879702695) (lf 53332287348821) (lf 3211535)) (node (lf 118209782161559) (lf 12282405033) (lf 122610245099679) (lf 3408193)) (node (lf 53328528793625) (lf 35738356162593) (lf 7315742763) (lf 3482023)) (node (lf 127004935774371) (lf 6241755205) (lf 2072825) (lf 15302230060))))) (node (node (node (node (node (lf 1204357) (lf 15302295604) (lf 1204357) (lf 1204357)) (lf 127005875298467) (lf 14832771277) (lf 2072789)) (node (lf 1433745) (lf 16040452267) (lf 48934106505241) (lf 3178773)) (node (lf 1253401) (lf 12282306713) (lf 53332690018337) (lf 3227973)) (node (lf 53330676293661) (lf 12953559201) (lf 16040943787) (lf 3252619))) (node (node (node (lf 78582687194285503361908741) (lf 126456722931776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331929608) (lf 62127843418129) (lf 8389615675)) (node (lf 1812111379) (lf 35737416572945) (lf 136904298930329) (lf 3391773)) (node (lf 50031738724379) (lf 105015911211163) (lf 7181492323) (lf 3424597)) (node (lf 106113677893777) (lf 125908377182341) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 5839167571) (lf 1720442135784570942)) (node (lf 46730922074117) (lf 106114751733905) (lf 68725718605853) (lf 3522857)) (node (lf 103914386186389) (lf 35738356244527) (lf 130857387475110) (lf 3408225)) (node (lf 29139809902627) (lf 99135754527527676485877828) (lf 1076488969238724782) (lf 94568200896536))) (node (node (node (lf 110511187435657) (lf 16913465468) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488437388) (lf 103367511432038939215151174) (lf 3285391)) (node (lf 47830836387863) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3424567)) (node (lf 14966595743) (lf 106115691405495) (lf 136905372803301) (lf 3539303)) (node (lf 30239321546787) (lf 745549) (lf 9445818463007429755056) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 8486322024707362447494) (lf 15906611405) (lf 1135043460841767092)) (node (lf 2214731789) (lf 8781505959783715651750) (lf 53332287234073) (lf 3326231)) (node (lf 10330573015638421454856) (lf 12148088985) (lf 12986944728738332016672) (lf 3375433)) (node (lf 53330676293649) (lf 680003) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 13221601413) (lf 1867843) (lf 13221601413) (lf 13221601413)) (lf 32438747504683) (lf 101553310987325458780586000) (lf 8255266875)) (node (lf 3422773267) (lf 91882494582086001678942224) (lf 6376104027) (lf 3211553)) (node (lf 102815008792731) (lf 855787295844155546) (lf 1892455) (lf 3424599)) (node (lf 123708011454617) (lf 56630687899719) (lf 62129856929895) (lf 11274616839))) (node (node (node (lf 40134925950981) (lf 138552693194836) (lf 40134925950981) (lf 40134925950981)) (lf 11068262641749675245580) (lf 1744981) (lf 14093861976347205419070)) (node (lf 46732801122309) (lf 3691421747) (lf 68725987057741) (lf 3326251)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 57731273269289) (lf 3539297)) (node (lf 29140078338053) (lf 99135754527527676485861384) (lf 62129856946225) (lf 13087473688))) (node (node (lf 1155085) (lf 7449485359) (lf 122060287959238) (lf 3449251)) (node (lf 84022336846697872777953286) (lf 11437260579116744491030) (lf 6510338079) (lf 3359035)) (node (lf 14966579351) (lf 106115691372703) (lf 136905372803273) (lf 3309933)) (node (lf 56628540153895) (lf 1925325) (lf 1007715) (lf 11274936360)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 647239) (lf 7986798679)) (node (lf 3288604689) (lf 35737416622121) (lf 123709622509721) (lf 3490073)) (node (lf 10268876937) (lf 16711491737) (lf 123709890961617) (lf 3244363)) (node (lf 88521357631641) (lf 1613893) (lf 13429734148749316948012) (lf 3473789))) (node (node (node (lf 73735) (lf 116561655005256) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 132506252353741) (lf 208915598884956)) (node (lf 1220629) (lf 106114751783081) (lf 14832853147) (lf 3178789)) (node (lf 120409073901723) (lf 106115557187741) (lf 108203214782563847118798918) (lf 3359067)) (node (lf 6644080675) (lf 7896134315035445444742) (lf 7449960551) (lf 14227767303))) (node (node (node (lf 40134926082057) (lf 131956428636256) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292621) (lf 12544200349672429731908) (lf 141303419248833)) (node (lf 86321931657349) (lf 3959873587) (lf 68725718491165) (lf 3375413)) (node (lf 4228128799) (lf 34638576148527) (lf 132506789404901) (lf 3260771)) (node (lf 99517413499043) (lf 114912455614601) (lf 13577312605488510795824) (lf 126454038577176))) (node (node (lf 95117487743109) (lf 7449468967) (lf 999917878962077846) (lf 3547567)) (node (lf 118207768879251) (lf 11437512784544503480342) (lf 123710025195735) (lf 3244351)) (node (lf 18144022470681) (lf 864796144030826654) (lf 1925227) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 811059) (lf 16644374568)))) (node (node (node (node (lf 1409392645) (lf 15302344762) (lf 1409392645) (lf 1409392645)) (lf 26940786647049) (lf 1695943) (lf 2040025)) (node (lf 11879587985) (lf 26941055115281) (lf 119311307448473) (lf 3244315)) (node (lf 7969714099905612644488) (lf 1531963) (lf 9445746397716005191840) (lf 3178833)) (node (lf 123708011454623) (lf 125907840344261) (lf 132507057823949) (lf 3383707))) (node (node (node (lf 1122439) (lf 1867855) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 123709085524113) (lf 7986864191)) (node (lf 46732801122323) (lf 132503030833321) (lf 53332555817045) (lf 3408169)) (node (lf 10477894764999764770828) (lf 106115557073053) (lf 131407143297191) (lf 3244383)) (node (lf 11476967587) (lf 44535120453701) (lf 132507192058031) (lf 2031623))) (node (node (node (lf 110510650499205) (lf 2031844) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488486564) (lf 12544200349672429617172) (lf 3195139)) (node (lf 1237015) (lf 1482805) (lf 121510733455517) (lf 3506485)) (node (lf 4228112407) (lf 4228341791) (lf 132506789404873) (lf 3408231)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 9445818464107210014896) (lf 15302098972))) (node (node (lf 253969) (lf 12819243183) (lf 48934106603593) (lf 3244303)) (node (lf 118208171532435) (lf 12282405017) (lf 1008928926708908190) (lf 3440961)) (node (lf 53330676293663) (lf 175926223028272) (lf 7449960491) (lf 3359091)) (node (lf 127005338443943) (lf 7315497029) (lf 2040037) (lf 16644407340))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12044ca488d8ab625b22ddc2d711cd07e601d81f881df00e407741f7807607da295c3910a5510c620a8430873b0e2c1ce44f5883616ea222c41909e9016601b8058876700f41d943b1807a0ec2217c415085d10ce20a843281e700e407940f1807203c21d4c56112950e4e1c983a880d700fc035406d807e01b220ec41d0889041602081048b8f0a0c446420f8086083a106c0430419082e021820a8423010c10845c1884617022e1c4230b85171621185c487770e541dd43b7872a0eda25cc4230b8d0ee61ca83b88843108425c40b3808202ca4cbc3b50a81265622380e908d1264e34686818d02020a47bc00511ee1a22478c4d511e1232e16a82d3039a198a32fc65f00091bd63ca86348ddf1c1437a46b786461b5c32ec79f0ddd027e04f88ca83a300140e8865d0f161ada3bfc79f0efd0ad616282b501151d6e002852b0cd61be43ad4991817e21d24c7c23f0655223e033888e8cc304ac00286610d3d1c561f485bb0e2a1e343b8498d894a10f428e498b924a0b8a208c40f0822098a4c4c63711120ba2474c8e90c6d261e07e8470930b0ce44c1c241065526062d0852c92ff13cc27888ae92f725ec04143bf8a160efc233497d8b5a151a4bdc67b0f161ab24bcc5a112d923c606688f092ef07bc2d9853c92eb188431b4477876a11da4b9c047023d1a063b9868092d30b3c484488f8882223a4adc95b12d10eae1c983aa92e31b0c111496f81ee11ca4b6c1dd0a5925ae22384588db7188436d49698bca179c207858507ed259e1a285ad0c8d259625a846e92c7102c20383dc914716b4451496186de0db4045495f83961fd24aec2cf1121256e1c9839507b90ade16382b692b3108c20e85e492af111c23549558b2621724a9c5ed0bd6250a478c2e30db71b6c478863692a3037c4a7c4e908e525360e9823f04b907f60e981fd047e070a4a5c1ff0b7e150a4a4c6210c91251603c8944928f238c475894583420542383c7870e0d1cbe41285ff105519be337872e92870b8c4a0c89708b11c7638e83e8927f21ec1c0493d844224ee0f282fa9273180c18c4937822224d636c82e2926710ac1e643d988e60f6423c4931868a0bea497c5270a5221ba496c4cb08b124ae2f88458925303940708874924f0b3c17249258bf21162464c9030d87232436149238c7623a647484588bb718d445585da924303a430d82f2865304bc19446d585820acc04546998daa020a34ac7890d2919de33b86988cfb19f4041491f8db2044248ec6ff0dce2422339c6730d85246e07b80b490ef21dc11446c18f121b0243bc8770d811c5e38b83e8923303f423a49178a0a042a48ac48d00ae0442489c0c908b51ce616485e68e331ce4333c3e90cce1c62488c07d04cd243e0f5835705e11a5e3a68696921b21dc34a4893833a224a485c3b50ab21512484c61903de0bc246cc8d90c69241e43f837e916717cc2f688b2920b07bc2a7822492070324174472d8f3e1cb2343c3670659034600280d10cba1e2c34340fb81f611ca480c175070123fe1a8837e8f3b1e743cf86d691fb0b2c15c808a91f703f446848f985a20b8247bc78d0cbd23d6310863491e7222431a48f18f121e5227fc5850b860a34143832a897305b425c84fe878f111c2344095879602541e3464d8192123417185f908b5192e32685e90c9523be316832091db17b42f9864891d701e447148e98f2a1c9e3c4872691cf18541ad82f291cb17cc31b48e38d52022c470c12f06e60cb2354c23d0d51117622484c308b9237e1da847891bb04c405a48db8e2a0fa2354c371065519d633a86a882e704bc0b948d7847e0cc2466c36911990ac6276864882cb0cb4198816511ad093e158808a8477093c129857d0475236632488a70f1d235e142808a8d4f1e4c35348d58706234e45d82e891a30ed423a48cf8c4e18da463c59304a6231c31a43e1802e0e4c1ca83e0919b0dac04548cb84fe059404548c98ce61b72355c6770d55231e3cb86d18efa1b4215bc2b7011519be3378748918b111c22d48c389aa18ea460c3b50a891d1e344869d8f1a1a72392c7470e4922fe18987da917b0c543fb48bb90d21bf2364c78d0d910c3e18b830f101122e625484a510b1127e254849f109922de16485de916b12a424d8852916722a41bf48b186b61922371c6e30f3e1a42457c08307d219f43c687148e971d343a548ad8a1a1e463c887478f261d1a455c87d0ef11dde45387769153191c44dc89b0f391d863c487608ddb19dc37648a78f3e1e72452c55b0a8502ce0b480b30209228e274864491431e8c373c7890dcd227e3d187890e5d22760b584ba91371e7c37d46e18cee1b8244cc10d0db31b643c98692912f1ca436f489589aa18da449c1ad01151dfe3bf85fa80b7020c02d867b0f1619e2386c07904cd1a16386866d810619b4342489183960b82447c079014522360e0821091170b4431d82e3111321b43ca47298cea1ca2443c2d105c522161338263037e0922440c18d1101220e43f838091030e0431b887f8dfa21f63c987908ebb1e7c3ae487b8df621e63cf86e290ef1e2437f4875800a020c32f878d0cf9198e00286618cc61982439c2cf05c51c0e33b870290e31e4c392486f800a0fa433087870e2d21b633786da90d7189c31a48698f261b6236ac67b0f161b520cdc1a90336022a1f9c3f3002d) (ReplayFast.packedGroup 6 0x115a52bc44708cd270e2fa85368ecb03244e144858bce177414084b888d312144fc86fb0e5a229c23485f105611d8629b87650ec21ccc3d184670be228e2371c2f50dc6043252ac0c90ef5294e3bf86d6923b0aa41a8891d11fd25b645089a691570aa44b643f383b207841f9487790ee0e0a31cc6391156175a528c33306560cdc09d487b90f61d521a7c34f149f05fc1c04a4d85ea0bc4332815f0d1a03c23c6c0c511aa0e0c00e878c94930a0c5244a4b82620cb2375c9210dd6171a524c1c1048d291e167835105e5291643488710c99284e0e68a12948710f41f24a4183de242429e86e98ea21ba251fc2d905b6197a51ec8f50bab22ac2ea4a3b9122072c36e8673120928e630984ed0c8926e6309872d114e119c4dc8644946f276c44488ce946b15142a0828b8516082a519c651087a128c2924a31864602ac517c321064615f409586a50e39288632b8a20945b11242618a230c6d1bae39986ea8eef1ddc2ec4a2b82022342462c481118928a6240896a88b702dc22d4a27891624b2440c4cb1101289616b835b121222844d5435986b20d5c3344a238f2a1c9c22b4a21887a124c2924a19941a286250fc4e912911e061a28780869305540b0850c82a70d240a98380943b1094292415382a60c8a50dc1550219243e16b890e93fb0b5c07289fc9433285c457817b06aa0e0250bc29706a60dfa50ac2070a85284e33e81c70cbd2846079810e8edf0d6c32345978b2e0fa43b74a0f8d3a04aa506c2a70e3306241c1417d82fa039408744d98e321362505c15b0645282626985910c650e2e1c7838b08ad27864f0839c93bb26ec4ee88ae940f20fc41787bb115d281602981108f9f0bc43e782f2940706243344a0180f600d24ffc2290366089a0fcc1f9044d104e03e841293fb0d6417949fb89d219224fcc18d070127de1a589f585520dfa4f9c051030204424f8c36306c219f24f7c76d0e2d27b616982d5039a27aa49dc345127527ae33189b493d301444f3c1890221279601c8037021d278e20a84190a1d2786025802504510ff622c83fd08b5277e32f86b893bb0e3c1c5845a868f0a5c1a3837e93b7032444348f7888e112c47b80f293b3055c0ac864893af25ec0c949d5871e0e443bf49cd8c5a13bc4e647a58f4a1d4429b49d3819227024e8c62d0efd273e2d986110c8927361af86489397184c42940858112021416649c98eee17524e3c8bb05c127161a588349387240c36c89149383221c43486fd137f0d2c1c049bd83961ff24ddc039006e04324dcc3ad0b5a15024dbc1cb11a926d61a983550cd126ce316834b056126c606f810c935f1cb434849ad8c5a0ac24d5c62d134d227e067886e8993191444f8466897f12fc264871c93530dfc44d89a69323063c0e381cd13210ac630982b0934f18442d98646934b26744d08866922f03a4223848b0dae1b7c39686970e52171c48b8458934716b42a149a18bfe21824cfc5630a8526762fe8998933705ac0b884ba8fd7002c3f549998c0a217a4cac4eb09de22ba0c5c051031604424b6c0570aa208a20ddc2310a5206ea112c04b0449256e225845892b318540f585b505e2252e4508646921b1bf4434889091cf032417148e38afe236e00286cd04711d1e095874701e120d614e837e90630d6c30a82d70b761f3c178480f872a11d23e7c1eb0f9d202e3a084448fd70054009841e8f9f079c49447b38bfa180c40547ad8736117a3cfc6eb0e6611aa342c10d0d2221e42dd4417882e1a141c64793846223ba3c6c90d02211e2e30a82f08f131fbc3f588748f0f0ce403c825c8f0b0a6c2c688ae8e1b0ce438647838cda1d123c0c2c30cae0e223bec983002502c6058832c8ef70b3c3ab82e30ee721a4372476d85a60b54331474d8e9a0cb23b1c12f06e60cba3acc33505660b04194c8cd0652022a3abc2cf05e51d5616782f08e9b04e41f847438b42166c00a83ba83c7098c12e859b0b42005400581e28df30ce447145c78c36239a00bc7ad002d107e3e0874c87ef1ecc3a143bb8f7a1be21cac0450729010e02185c68773107c1dd43b7883e0eda1d9c41f07710e3620b838c8763105c1d8438d871a0eca1d8c38d0761005600a83f68017002c1fb401380260fda00bc7cf002d1d3641a80168e87203c00b46f99062005a1f8c3f1002d0e561ca801687d70fac00b466b8df219aa367c6f90d9d1af637c86bc8d671be435946a58df21a92347c6f90d1d0fa63a183e881071d0c04140058e860012351c7430d4519fe3b9867e8ccb1dcc33246b58f0e1ad2345c7870d151c2e3c3870a8cf71e3433d473b8f1a236a32fc78d0cbd1a0e3c586828ce31e2c338469b8f161a6a382c78b0e751b1e38286c68da71c1436947378f121cda38dc7930e351bc63c986f08e671d3439947118e9a1c42013c77d004d1d4e3be877a8ea31df43b145838f3e160a259c79f096506ee3cf81ba8bf71e142fd47378f0617ea38dc7810bf5160e3b685828a571d6429546b58eaa14aa341c7510a5519fe3ab852a8cf71d4c29544b38e6e12ca1f4c71b07d106ee35a81ba81071a0c04146718cf6020a334c67f0105009e3388026800b19a400246658cca0012335c66b00090efe24183be928f0ce44a3492f92b2256a494c03912511c5620d871491d70e4449744ff867223aa211c42309fd016e01b805a91cf)) (q (ReplayFast.packedGroup 6 0x1d8c5778ae90022054406e8b0106e2022c2118a150a8e0c2c08b857507aa028a580c11314b12b6611f825b0672235c574885f047e096c19c800f11ae07f43ac825d03ae078c1318ad9084618742a14aff95d2217236cc6d902152bf62b184230a852bee11f825b0672098c0078adb131d2be6207814e95ef0d144c74af590f2229c2858af392a21922578caf10672096c11f88d715d221822e1c2810b852bc619c823f04b6235c5748af087170e2c05f865e95e317f442f42bd81921f6a12dc33904b6263a127c00f129a0af41274aef8672263c12d833911ae08fc5748aed8c02217a4e4c62113920aa44124aeb87ca0f7c2b183b895d30764571826495cf27d437d8ae5914e18844d345ef86fe17bc37e4787847e0ce4195833102d6096c00788d7056a1e1c0f142b18c420ac2571c59d15c50dde167892084b708fc00788d7067201f403c8015119a0cc40b586f906ee0a24146825b0b111e1e11f800f0672074c3c38331051205ac04541e384c616940f14ae38b520052570c807107e20bc40c885b123a209256dc27f15b52b7e3fa885b0a9a217256ec23f0672003c144825d15b71d641bb4ad9837a0704102878706512b5e2f48634926701544994ad586b61e2a472c86910fa23941714ad387060e0417482e1054e26d4568c0cb0ed9235e19c813311ad2b3e1b4832e959b132c51b4acb8bca10242ef4ac98eda29c2541c1cf0ed929fe301880094d3192413c8644948f04cc1964a398d02268e34680f292f70d4440c48f7839a071c331419192f60642285c615148d11a60f289a288af184c234438f857e29fa006c38f11ed001e0068006877f132c31086370f1e229c51c847d0e5a111c30984ed08ce1e5439384570f321d2c1df82b104f20f1c0af841b0072143428580990cd21c2c1d883f90ce21c7c2d9843094830ab4534446989da11a251dc2cf147528fe01b8a3e8e6300ec39849c38c3229024bfc41912fd265620c89948c57185c4e1444d8c56113247bc03911ed1d0e2d2874286530cdc19447898f5e1e2247dc49b11f51c962ad8724945b1694541428b8ab20a2a04dc56f013520a63128a2c83770b740dd4417807a105a411c82910452a1e2af8a868fd721143f543b9808a0ee21d9c04507652b1e2bd875a948712945214ac58382083251fc051009628fa561c23d06551d9e3b386c70445294612083308037006c068493f927e1d52142c1ef050924d602a804f10e91d36444863c850b153c3744169890e24d40854139866605a452840078272004400383f50e9a0a141984ac18a960ebc4e1c72d0eba270c2354abf8c0a219a55dc20115752af630388668acb08042b288c09577156c2a24ab98bfa21821dbc045076d2ade2ff87f4956b17f43fc4ab38bfe20e2288c54b0b66120a215c42b031e1442558c6210c892a6e2f38a9b0bc92abe3018a9e955b164c47a49978c022a9a451c3b5132e228c23747498c220d4c2dc86468b9b11f426584ed0c421e543a487a30c66142c2e68a38955717fc4124aa981922a9e2ff8848954b17fc3ef4aa38bfe2152550c5ff10b520a63288655105126ae1ad89aa850b0a1412348578f2a25d22e9c61513e219f427786488ba3188427685d3147217442e787908ba71e843d3887d0e9618cc2e9850a8b4f169c29648239046194c42b4a9f8bfe201a54ec5ff103121062ff88409537161425c4a998c022a5e3018804952b17fc3ea4a93831e0df419081b504d621d2548c0c5009a0442547c02b07552a3624685f095171354514476189a222b2392c1df03aa0e542a245ef90d221f417085f30c751326392850a89070ebc309848309da1d842f785f509911ade16886270d6e0b82247c057091e0442144c2850512070a0b7c16f05e924ae495863294e7131c5394a89817a0b8a540c1a715012a1e2de8996950b16f42a1482194c22082541c2bf12212a060cc808a8517242c145899694ff16840ee888d04ce00bc304840d072529f615f85de9133188c2c786348f0b132c24585f08dcf120407482cf0192226447344af859e185431080e912421dec37286e7018221f43d188f50c6e252432384af080215e426c4751855a16443c2473183d6079c43a416f842e0432082c16f02091ba630c80e9090e0ebc398846b0bf217d417a86e90a751cc630c87350e621bb43a882f50bee14ea51fca3f0cf9026e2518651087a0f741f1802b00d6026c04e8a330a4629ee25a892e8177043405d80c70cbd29e626188ae94ef28fc17a49c9934e16cc4e44a75842a1e6c31b491d83de0d4430a8621059e1d5448e82150dca1e6c3d488690c6a18dc3238949112210042db84af0b2d085616787030dc21bb410a837e929718542a2854103ca16b44a5875494e7189431b4a718c6e18d420084c10e2d0856178821505c105c60b8847294df0a9c0c783828cdf19bc28549418cfa19a432f876d01720b8a2f8c0c90be21e6c3ca86e10e4e262a2f8c0c911ca18dc47385f1128129b63ca88f4889b113427886130b660ebc2644a6b86a60d544574a678b1a299a534c29b0f0a22bc533c6230c69299617488cb05c522b645686369193079429e48ab919222aa531c74b077e115a3c8c6330f22142a337c66f08cd29862ff881e94bf12f431b4a5d89a225d252dc8f506a2220a52cc20705f51dde1a985b505361ddc32547258e4a) (ReplayFast.packedGroup 6 0x104a359c21f105617ac06485ed11ce1b7c3948a2710b217a447887e1035621b43ca8975098623d4200858b0dba19cc38886970dae229c30a881b0c26214c30888631066210c23d8493122620ec1cb8057122a217c086815501be0be429681c5091e064c35786ad0e761c14533858f0af2111443287ff0c960cfc3c0448f84fa023404b822103ca0bec2a2804512c10be64318833108615242ab886514ce1c7439d86b30e12064c1c680990799087e109810705be0dec18e8601043e2a8c309887f04fa12542ff82f900ae269408385ed107e1eec41781d710920b8c246848f0dbe21b42f8893710ba1a5c37f84bd09a6130c0ba818902f619440868a17140e147c29280df0aee13dc21b80150016004c40742f98c222a8430982f910ff17fc42842f98c2a087c5518a9d05f22aca247c9a50bd217b4473886d0dfe1e544ba8a67141221fa17cc495091e0be4468487f8986286242ac93b13e9209e246883a843f087c2458827108b2134420c60910bd209e10f848b132d0fee3008848843f063408385ed043e1e1c1c186fd10d22104171421f87f6041c10f882710821e1e3c3885e908317fc30081d6904f06342f6893690072afc42f47e58bd222b431b864111051a86350812a87f706341fd850d8bda271c1c1448f8ac62302218c86310a620ec485885e87f710c40c685ed05c21b7c436874b0dfe27e4320850d07f6143a218c2a705520a5c0c686130c2a17b417086df10da1a5c3a586ff13ca278c4fc83550c8226d4338850f0d161c7c218848f00ae02e4508478b8c0e21323c3c6050c12219c3b1c785109918ae2a583af090e03a43154743855a0e0a31ec0e914a9119e1d784668b8b29143d045c18b2218f22a3c59109ae18f2211cad105d1102647b876d017e0b8a1f7c96d12d10f5647b8716854316cc2a682a10b2628f2105c1c104150eae459890d06fd00ae015806a8653232c48142f783960ba2166c1ef03f9076e0ed802d04cd0a3e16b8ad484fb2104422425d814a0bd212dc2a3115d093e16783510f15074e47f887f11e9045e16782e08143180c3f2409f810a003e19c800f047e096c050809f0ec6074c57b8116841f057c08541d7909203243ea41d3856a169413141178672096c11f809f0ec6093c05083ef15e2235c57485c1022e1fd441282f710b9045e1b38116813f02841f78af10672003c46b823f04b62ba404f875904c6097420885a5038a075c2e08117068a23340d38151016e2064403885d10b60b3c1728ae50dad045e11f833904b6003c3ac825d03ae06f4050826308121044577800900220a3c1948a810146054408b80dc813f028419c800f11ae08fc12d8ae9041e09f4166809f0756074c1278265025e2be21d5c33904b6235c11f8ae9041e1fd2177c8bb10e50b364a687f484fb083c19c88d7047e096c574832f025e093c3fa420f84260ce411f825b059a075c12e81c304fa083a166caf10672235c11f825b15d22b82050c339001e235c11f825b002a263c198812f059a098c2c482b504fe1714166823f06720cc409780a115f50b3619c825b047e235c198812f049e2ba43fa825b047e0ce400782cd03ae09743ac823f11ae0ce412d82ef08450b3619c825b047e235c00a8331025e093c2cd82ef059a0ce446b823f04b62ba456f8ad910490b361d582ef0b160ce446b898f068a2bc411f825b15d20f5440182cd1392209a1eac3ab11ae0ce412d823f131e0d145788ae915b20d9c403881910b625a4310896c8757235c00a859b07550bbe46b80150b360bbc1d5c33904b608fc57f42ef91ae0ce412d823f066204bc1278ae90fea2bc446b80150b36162c19c825b047e0cc4097824f131e0d14574808515be0bba17bcae710b50bbe1bd89c910b507f617b85ed05dd021616680a115b207f419c800911ae08fc12d8ae90022201c0eb825d04ca1d0c0428add131d0b360508ad915e20ce446b823f04b62ba41d581c504ca209440c858b059e25ec16643ab87aa0eac050833911ae08fc12d8ae90a8e217440c82cf05c221b437f897b13e917be4368a6c8a8f2b6419c88d7047e096c211cae910490f5616f878687570ce446b823f04b62ba40fe87f4859b09740e1829103ca0dfc37d86fd10f221f456b82f08143151c2118339047e1d8c00783d5056a2bbc00488d704b62ba41038ad903fa2bc4424885f133e158c2f782810b86151442a82cd07de0ed4251809d01420eac57548ab88aa18da2a3c339047e235c12d8ae90a8d108e19c823f040e070c0eb88d704b62ba44038423067208fc3b1800f07aa0ad410381c315de235c12d8ae9038a2b640fe87f510ba21244128839115615d2454c621115227d22f7c7850aeb0c2c3ea4423867208fc10381c315de235c12d8ae903ae2bc4318860e87ab08fc10381c303ae0ce40fe8aef11ae096c574826303c60f540ba8afd0bde15d42118a148bdf0c2c42481fd047e081c0e181c50bde1fd43ea876510712bf619c88d7047e081c0e181d703fa096c0f1826315e218c45778ae915fa183a1eac33911ae08fc12d8ae907aa17be11f8547840e070c0eb880687ab07f419c88d7047e096c574826307aa081c0e181d703c6263c1a284bd0b161fd442e823f040e070c0e2833915b22bc446b825b15d2209415485ee87ab0ce4007800911ae08fc10381c303ae07f412d81e304c6))) (q (q (ReplayFast.packedGroup 6 0x22ec47c47cb888e1e843d388710e66298a3c3c62105620e043d0817510fa297c0a8477791322b223bac1cb053a285c1bf838306aa063c33686690eea1db417086d710da229c3ca8ab111ea22642c984f48ec318843b0405d80ba216432088028d5f072c14e86d70df62244174837f015302a416980cf13d5190642983bf108903d607a88dc810b0a743108637115a1e3c3cd818f114e1c0c37086c712920f1444889b5009e1db202ec47b093a124424d880910b220ac3fb884d1076021408c805c810b02143f08187019a13344e088210682219c19d85e98ffe0e9614e89b68683033431088f10bf223a2042c08510ce0d0419e87ff10420e8e0e585e8810b1efc41988430996188431b879b0f321c0c3a58a1708561b2c0e581cd0ffe196419c882080bb1274404882b0fee216424d883b092221343df8833108611ec32088670996188431b879b0f2a1e6438187270e96285c21586cb038a072c0e687ff0cb22084042805d0fc1021647880cd1249017624e849110be1f0407e808509fe1abc1d181a1029604c4099841f09ce01741d280348d97188426586370f361b843c788a705c20ba405482d3019e197c331867d136a13bc4a446598c42132c31b879b0dc21c0c3c7865d05a20d2c4df88f9110e0dfc0bfc0bf02fd190624e89988bd323e445d89c487470634470808a831b08241b882fa8203282c51840b5831a17a424584cb11021904456405982020e8c05a40178796025402c400b8016005400b450d81ae01741e1c1a1023d0dd62868460843f0f0c10f87db06ea1854325c30310350b2e16585e68817102c27343c386ea087c18a8305078518fe2b08a7c8c27167c2cc87ea8bdb035c50045eb83be075420f459d8b5216743f540178026005a1a6c34d05360dfa068c0a701a1176e0058013002a0eea2eac0d70a2b034c20f450d858a0684447448f840e15120bfc17f1525019e033808a88b7175431a437586ea116c30a881a88b7185454e43c38c2a1f2a1bac21f06ea0c2418387da86eb232c42f88cb0fee1f944cc8867043e1f6c3098853092e03f430888630f8217a42f6848f0aae0f0c0e281cb0ffe1684304891908e6213427d88f1056a1f8422d85bf0a7e022c17d870d06e9116e2ef85150bc10f0e30888630c26214c10f87db01fa125c468883b0aae1fdc3e085e90bda0b8436b86df0dba21b445387290ce61e5447a858b0c122464239884d09d213ec47887e1034a116c2a181e50412022c1e18443052217821e1c2230786088222dc5ad0a7e24c432543c586fe24ec11043c38bd6011c1e283c308b6047a247c8cb10561fdc3f2899910ce087c3ed861310a6125c07e861110c61f043df883305d617a42f688650cb20aa424781cb039a071c3ff860911f611cc426883b09d223c42a887e1034a143417180b7017e047c47b865f008e1b2c35c85db097a25d43cd87030d8e285c0fc45db8bda069428682e3016e0aa42f486af0a4a2084212834b13ee176c3bb86fb0b1a08e432e88ee8a1b0aa436e886d0ea61bfc3ca89f512ea18fc25e8a1d0bb1123e154821f0fb6184c429849701fa184443187c1091e215428684bd0aa205d441d851f0a4a13ec3c34855855217b417086dd10da19cc37f885504451f96465861310a620ac3fb821f0fb61efc419884310b2235c433895308f6124442684cb0fc9254e42f821f0fb6184c42980fd0c22218c3df88331086234441d8609109a132c24487e5891e25d44a987e50f3602fc0bf818f0e0623dc50b8668929b25d44a3c4cb11fb182442648d791962662466c3b31231232e10f88c186162a52449ca2312e9203e05f88f68fc705ec4a044df89be1faa3c3c90b087e0824045478185961104497426989ca09a2237c041008a11d213ec95f137a1f8a082c10508dd027e13e809e801f09f4007408584fa021215bc27d056d1df613e8ae283c709f40f1475984fa2b6a392c27d15dd1c1613e8a80801709f4005401384fa004a37cc27d0ef91b5613e86d48db709f43ac401584fa0052359c27d12c10ad613e82b48d5f09f44a3460f84fa23f227fc27d09fd159613e889282cb09f40b2446184fa1be2210c27d1199022e13e808a833709f40cd43a3884211ca134c0db0746118210fc269043e1fdc30888630c26214c30a881b0aca20ec100883310860b7c2f585ed060220ac35785010d66219c36d844f091a17c4473860f09a6130c36b86df10da156c45387290dfe1e542a1891311ea16b41cb858b0a5a223439287ff0202226417d8667068a1d041c0864b02f6111236dc26910891ace13489988d5f09a43c3885884d3185454e85ff06121fd410fc26910be180410f448f8bda0be636d82e084d3182410fc269043e2aac30a826905f22a7221cc5ff10b90be61828269909a200c42f86b3043e20ac2f580c90bda239c36f8729144e21642f488f10fc206ac436879512ea12f447a858b0c2a206c30988530c22218c134883b086228845158559040e219420f859307421ffc0f0852c84d309f430888630d6617b4473886d0f2a25d426184bd11ea10042c585e911e21f842f580c90dbe1ca451388590dba19cc38886970c2a206c3098853043e20ac3df88331086015c2468915021a244c0aa80df072e0be429681c508ea11cc247804509f613dc4eb819304d21abc045873b0aee163c3f587ff0872) (ReplayFast.packedGroup 6 0x41c09e801b104218b41a582d10f16219c0108853135a1ea437086ef05c2221c19181c7039a0342010c0fd08e613a44a487a110fa25d44a3885e8037036409e844f10c60174083831f01ea181c433802110a613b400d87ff0e4a0ce420f807b00660d14158889b0f0d00ce06c80f50e4a107c134833902ca260c26f89448037188443187bf1066210c4e3835506a6061400c841f00661bec37e86ff114e21a43608645003616b42a48a148067072c14e8961031e19f436480590f3623d444c85930065016600186e10da601641744185839618843ba86fd10d221f43bb82e08043036407a80fd030a1ffc010885f0f3625320dec7f71012003c43187bf1066210c426899910ce0efc265897510a61e6c3ca87990e061b84393874b142e1ee447d883b091210ac365867d0cd2071c0e6876d07160b8a0c2c7c1013e063419c8185083d06860e588d3106905fe1a5817e80431b1c3818020830b01ec286808b025e2642007c00f10b105c60b8817988460b545444171942e05e41c08185070505963e084608227219c033c3bf10a5003e007884480b3007c11d40338f72285c31089750c6a133c2608597115e063c4b0401b853a072c448822905d20b4c16a80370035008614e81cb12c20f140ba8972801f20ac019811305fe017442188330f7e1fdc404800f104218b41a5816502fe214c3d481a0801f0bfc40487c10fee1efc41988430066044c05b852f001e1f840c38020801f1efc4198843016e035c069841f001e1ffc0e582e910da1bfc41a8a17068a09fc0338866806720ac17f852f00ba00cc23e884310661efc3fb87c110a6202407e81bd104205c43f08187019a00862668021074a1ffc02c88670c4225d447288f10f361bf416a86e1142e1ee45698925070500860c3834506e60dc41c0808b0df61bf404688a70d4e21a40a182e305d200842f988ed0eda1d24277866882e300cc02e82ff0fee11f442980fd037a2084404817103d106f6404847d10a61efc41988430c5a0d2c0de41e98fee1efc41988430a5e07a44338621099618dc3c788a70e9209fc3ff800f0672083213fc621099618dc3cd8703039625840c786ca83d30cf44b6417188fa214c07e848910760bfc40487c10f7e20cc421834502e2208431681bd82fe1ea40de417f85a21c0c37086ef02fe0e020dec62d0343253c32441978a0e0e020b8c37306e2022c01f83c2806700cc1df880282cb26cc3d487030dc226fc50b87b911c223e20a4c68903d2197a019c85305fe202407e852f00661fdc3f08187019a133408a89c11316219c41086fd12c20e043ff834500b30cec0e0403380ba016407e852f119a0d04019814900c605940cb87f7083e20841d187ff12320f4c0b8885e832f14bc0b2808901fa0dcc09782fb158a0cca0b8c52d0efa13f41ec416580ba14bc466814900c600cc02c80fd08ea00fc0b28394829300cc02e852f119a016407e811f032e068423a8045011605241f0816584060a2417d414988ea011400c884310661efc3fb814910420e8c32c87ff10be219c1d085a68293217c1d08035029205140b2403380ba14bc466805901fa0714019806304fe24641ca81bd02e20bea13fc06301fa017423a803f07ae0e5410182fb04fe0a341b887f710420e8c42a87ff10ca17842f285a30cb500ce0e2852f119a016407e811f02ea065c0d083d108ea011404587f710420dc417d8203072a00cc3a7870312c211843ff403380660f94212894f0a1d0d0602e852f119a0d041ed89188683017429788cd00b203f408f8175032e068423a804501160d041ca820305f60dc441083d1038a0a221a0c475008a022c0ba834087a31f944df434188ea0f441d6846d006a01ec42f85490ad221941a087f703961ffa236c85f038a15242b48865068316cc3fb8855055220841c183710df60bec3ae88c883c70e041bf8097052a064208ec3bf10cd0176183805d0c06234402ec72f00ba0c2c42c411589aa0d0202ec05d010b2a7c404405d80ba267445a830b093e11ec42188330f7e218c3fb884d10ce20ec24886210a9e214c24184ed075e16dc3b087e1010a20844d987a90f421e9c370887d0e6623e44438a7112a611b2042c0d901ea218c24888530a2221943fb854f090616e42db84ed0f7e20cc421847b023a04540f187ff053a072c4e3808506aa133c26088af031e015443b41e38f82003c19c841f00f6052c0a8812f0266139415a81e304821faa45ac30b08f6210c41987bf10c61fdc4338621077e132c45a897510761e3c3cd87950f32229c38187270e961d243dc842b0d9619f433481c7039a23dc1c5844b1259262e43488711315271e14e837f0df61bf4453886911da22424e2c283158926f62ff882e936f0dfc1c082a70321265e34680ee9323065c0a54347812606420a9c62d05a226fc1a3815303220d2c04b837e92db019c10641c183820832033c33d038100fe01f806683830bec0e0832a841b0bec19582830419258614e838292a7029447b4185854e26d20bcc179030a19a2211c8f7084524ee0e5889111320ba4498c2d305aa227a3dcc355149d00f601c803d12ae1ee2211c42305c124961538a1282ff23e4443837f039a05fa470c991110d017602e88d78c062346305885e91971834426405d860e0c2c02e4761830e1d82447ca690e2a191242ac9f70fcb)) (q (ReplayFast.packedGroup 6 0x5260c1814887a7138c0a840218c4200843cd889487a30aa44d440918122061a1e1c5150fc10e962ff88628747180c42f43958a9e1fda1c5c497130d0dc6223847f08cd0d3e261863684df09bc0c34341831219f200dc879114e006c147402f805e0e4a08ec37b089e047201cc03914710a260638288823b0d0408e8aae869316842f34341823a0a3219ec78308890cee14384b880ab0154114425b84ea14e20cbc89904b504760cb8aa702390c7e0e58596861f21f444c81e285ff188437d86fd114e21f4472864711ea130c26985b70b2d052626a814885631184162870c855f188436b886d114e1bfc3ca86470702285c50688f512ea05ec33e84010af2130c39d428980960442127c44b0efd065e08e8197154507c60e881c7039a07c447a879b0e061b84506894083e303242c8858d03c61bf45068941115e21b4261885683c721a447282e3098627ba0e8c6210192240c46a886d03121e544ba8a0914ce29e20cbc197023a07440078a9483a31e144d041978bfa04720c7c8e71506240a0c3c699055d04764268999001e21643ed878510cd044e16a81f081eb1db4170408180aa1cc2007c00f00ff2a8c42c40358c420b3c478807f0dae1bec3c7811710e600d44ba8023017e130c26981d111d606cc2fd86ed049d01fe167835110f2229c3bf824f0a66191a030c6d70f1e21cc2298974806b0d441c081e302aa2764450850a801f003c3008841001f003c553884c803711a4323400f801e0c5c00d400f806a267400d800f10560c3c083811d00fe018440d407f85be206c1a8807f031e03d419c8080806b006c18b803481eb061c1444035933a006c007882b10360ac440d803500c3219c265835112ea1e3c3cd88a70e06065c4a440358226206c1a8810708c6219c3f084cb05fe0c3c167808112ea0be407a879b038a018406b80350e06240217fc10700fe0c3a158c351030e0a24146c8d1101101fe43383bf00fd02064338621099618dc41080810f1d01fe43384cb00fd03d606980f484d306cc0fb418f84d21f8203fc07f0ffd020631682cf06a221e432e88a70a160c8c4e68649015612c43a3407f8f7e20cc42182cf06a207c403f86fb069e063a03fc2cf03e21efc421835110f2229c285824f01021bf4380898b0e96033c03f408186fe0d3c1518295132603c203fc1e50f7e20cc421834900fe02040f9842b086107c605f82fe810301fc07881f1132501fe33586650cbe1a34078808100fe0d242e98629097d09a60c3828c831f1b5c37d8873022e0dfc06781c905460a5443a401b80362a8c00d885881df21e44538af30ead0176195805d0661006e00d860101dd06161a88af481ef21e445382f312a22522077c84100350286372875701be11ca00dc01b155603ba00dc00f00361fc40778107030a1fe405084cb0c421f9c1a886370f1e1e6c3ca8879114e1c0c37087270a16093c4a4864707021ee408b8277031e141c0d980f68277111c22580f081ef1ebc3f786690d1600cc3c480f1019e25aa019c0bf12b5006e077801b030e00cc1a885fd01ee213c1c086fd10fa297207bc351030e133414481490f6500ce00d803301dd01760b5813a8067003c409880d0f6217f440e803314fd006e02e835101de006c0c28269109e188418f89490562191c54c884709d613a44278621107a20b43db8351123a085442587130f3623d44ba85790a06133c2828a710e760e0449f870b0ee21bec0f5838d01ee13d44ca88370b9624ca18fc3510f52085454b4269830a01740778aaf13420d44134427f8c06201a0bfc351042a1ea44a4401382622944009405d81de003c40a87dd00360174274800f09da205c4b784ef0bfa29fc40e84cb0c42204c40687b10c6e1e6c381817f142e298413f87fb013e0fdc00c8a6f0c42132c31b879b0e06285c370866908121b2a02ec00f063e11f42448817102217f453f881d09961884409880d0f6218dc3c7879b114e05fc5348a6104fe034c3fd809f07ee017440c431f801e0cec2fe831f14fd0cee2fe881d099625243d0887d12e90c7e40e84cb0c420d4c1aa8813101a1ec431b88ad0f2a063c39389b50cfa1b2c0e381cd11ee1db41c582ff8896250a177c1ef051d0a36426880905130334177838081ef229c43c83b508ee037c0fe82f303ca17cc4be864680bb018c02e40d381a603da0b8c0cd10e5052644189748037006c250885900361284415801b0942003c14487f70c1a128440d880902920d44250817110cd0a26303801a8293124425088528037006c5518859003703bc254849d08f6003c00d87e90fce1fc43f987ed06a2052455a401b81de003c00d8aaa830b17f4077401b893a0a242fe860310fe006c0c288048513127440a88170bfa0efc40e40ef8fee20ac00780ef11a20a2207bc0f711b90a26415884d001e202440d899910ce09a631084cb14e90836486883483d3153c41d41bd813206420c2c351109e05c610a87a90561052627684cb0f960ac207ac09f083d00d603d8151029600d425b840a81df0d4440d40d9841216fc4cf40d191d603bc0a4853a80bb0e840f085ec801f0c1c007405991f21b5c436865d0dfe054a007c30b001d006e2ff8861077e2142007c85910560bfc00787f70f7e20cc4218809037a006c3f08abd006729743cd80218e061b840b8401b889e20243df883300ba) (ReplayFast.packedGroup 6 0xfa438b81e30d7a1cf414d89d9006e11144ff81f9088e14ac16785fa82cb002c3fb800b02ca20cc3df884303e10596154835506a60d441a586210016047428088330f7e210c410881b00421f840f18191011e02340b287ff0396231a17fc07d0baa05420f1c2a90c420e0c37e887d14ce25d450481e30986033c05f871711ee0bfa01bc037068d0ca608082f2862f054403d841e85030a0400582978c162022140c85f001717fc005427d86a218844d3879d10e508de32383970b89002e2fe811d00160c5c3ea8603100e03244308621046e20644bd88730c7a1b5c428849501dd08de184800a81b3188444c873b0e2e063c36b886d114e1bfc3a480d9070106a6187839b148906161a8818510e5046e310811b134e1e744ed412982561a6c35640af90e621b437f8795015d046e06486210b66269c3d487a10e0621f4472837f046e0e0206cc17b0681026e16788e680971db44a083f70e85002e2fe800b134101163c7879b0e5a229c38183710e92191c1c085b7031225fa005cab7155e0b7c08e832906f6002c2ff811b020e026c18c883f105e011408e804b076a03643dd8851004212043ef85f10336102a025c5c90095046e08e86210352046c3da87cd02520c2c3c7880d059e27520d4c7d106160d3208dc11d05be1404227837b0aea0c6408d804502521eec4bd802107a904a621e856f0ca223d44ba858b097a179c2ee8a330502159208dc43d094615bc1ee83e302362a3c4b18a3280172abc194800b1566041c1bd83e1137a24e424685f1097a0454064811d0ca209f424a85ff0f761f7c237812903420abc3fe89db14c2118422181a90a4904a63dd8057091a03241a9812906fa17e422581cd038e109c49b427d8bfe12342f884c309a6188408e87bb10a2111c09482af11ce0a6c38b827d11ea15e432388b30f520a5c38183f7070109f63c7879b114e1c0c4a48a0d142e13cc3344129891a04543ef87bb0be212f41a2834b02522984395879b122623d41cb858b06fa09f419c8985148e176c21b841286fb015c24680c912061d9436f86dd10da0df434b86730dfe0f12025c0c910b61eec025400b8bfe002c41c418581de1b5a005c329155e17fc08e800b0aba15d422e8495069a20bc0c2434d88320d320c2c621023a140440c87bb12f605fc0c280210df60f6a22ec5ff0c420edc40c843986a2252a005caaf0bfe0b7c1bd8ae1023a17fc3ea84a7076624641948aaf0616002c3e9442f859e08542fd400b8fa21eac3e680210f8618842e4811d0a021f5c2a783af0faa002c1ea88f512ea134c261842b0b2e16dc29387a50c8d10ae0d0820d113224c2005c5670fae1f443e687ab023a19441a2834b14c210ac3e383390b42260c5238485086e002a215c54f053a072c21587350e5a1b1c02a86ae88570d141d7854f08fe111c1b8846b0c86037c17d81e50ece14f2213c66307ed108e1428818881712f4519440982b206421fbc17b140507e64ff81f886532684194843882531c0c09443e7822e22ec1ed43d58f1e1e6c453870307b62522194cab707c20ca43108aaf01920f9c45489f50b621bf4434887d11ca239c4818a0909860b542ff882f0f760f521f3c5ff105e1eec0f8432986520f862ff883e869b05fc409432986522ada156c6210f1e1e6c45387030c8e25241bf83810b6a0564156819086530ca41a68a9487af04c41f0814c869b0aa4310837f0dfa21a443e8a090c6e299c26185ff0f7620bc38b827f06162064439880f022d0ca61a888c115390bfe434887d05c2299c4f7422780ae089a14dc32911cd08de50484c3053605ec11b40018b6618841a5835306aa000415689b50cda1d140848751046e23d4269878f0be2229c2408445139d08de3a882ad0cfa1b241528a410e761e3c3cd85270b061b8411b82d311cd042606484c305fe2622000c35506a603242d9862100020f9c26985910be2239431c84810f42109c19e89ce80030d541a981d101920d340c483830dfa1bfc43e83d711ca1a5453380010f1a007426186670902268c084434d86aa0d4c0e885b30c4226d4336872105fe29ac2c68a67147a1e5c2a58753085e175a17fc0c9098618dc3cd87950dc21c9c473845d004a1db2144c87308a218da057c62114120d4447f834d070218dc53382ad02f629e2025c04b055e0684473890305a6073417f8381142e28343f1404b8c420474280835306aa0fdc26984c300960a9c1be89b514d619b438385b70a4e1d1420580c90c420ba43b286d70dbe229c34b87290c8a111424088c505120e72025c3f70986134c1aa83530c4202bc2048189136a29ac33685270e8a012c205c1cd038e23dc3b689410896294a025c0c90c42047428082e90dae1b7c36e886d0dc2229c34b86730dfe19142228447090217ec3b6804b078b26c41e2440987ee130c1aa83530192188408e85010706235437d86fd0dfe07340e388a710d21a544a0864511ce27a43b684810e7e1112057c3f709a616dc32180ae87ef0324310863711ca1e6c37e81298dc2283447389ed120502be1aa835306960324010862103c60624535867d0986112434e86370f1e1e6c25986e1025202bc47341e38706235437e81cd03c507c6154835306aa07c21f2c5f50a710f8626e84e300250f6e50b838102b226da1ecc48d0be2134c0648a4507360f5e43e8a6703c5)))) (q (q (q (ReplayFast.packedGroup 6 0x34c0d287c114b2107c286808b09f603e200cc095027621340258865051a218c2ab813f1012087c1bd87db001e20cc42187bf0fee00843f081a50a020164410883b0c42214c1db848f0a8217542d685bf02e604ec426847f088e012c432828d0aae04fc404821f06f61f6c007883310861efc3fb80210fc20694280805910421f0400c4095827e04ec404821f06f61f6c007884d1066210c3df87f700421f840d2850100b2208402a883b0c4214bc1ca891d0766206c04a885301fa0e2c06984e901520f544e386370ffe12f419c82a8815304ec426813f1066210c3df88090fee008410f837b0fb6003c280805910421f840d28621068a0d541a981c105f60ce40f289c50ffe0ccc14e81470446047c35f86c5008e21a443e871110ee0ba431b81bd08aa114c1e74095827e04ec40488431066247410f837b0fb6003c42687bf00421f840d2850100b22084223847f01a220a404a889307aa12f426980a880ab04ec41d8621027e2024146884d0096219410f837b0fb6003c24b83b700aa218c2ab8159060e10e440d415980aa04ec09f8809043e0dec3ed800f092e214c310884d0096210c3df88330fee05642fb82e105f21b5c36e886d0986134c45386730dfe1e5450b88f50af60fa42cb888f0a560a744b0897f0372024c110415982761fdc426813f1012087c1bd87db001e125c42984470c42056440d8351085d056609f813b1012213410f847b022a0dec3ed800f0a02210c3df87f700b220840258865051a015443185570fc20694310848f0a8217542d685bf02b205ce1ea82010c6e1ffc25e833903360a920acc055027e04ec404884d043e11ec08a837b0fb6003c28088430f7e1fdc02c88210096219414688630aae1f840d2849710a6111c3e0883300330d141aa835302b220a444984d300321b5c3c781f112761ffa00cc35306aa0d1409d87db027e2024426821f022a1f842ea804b10ca0a342ab837b001e069422386210a021f0442187bf10661dfc4dc84e901f2022c04689b503221db400c80cf083e066c1934159888e188410f839b055a1dfc4dc876d09d219a4046808b01f303e40b9405582761f6c02a813f1012087c1bd800f0a02210c419884d092e214c22387bf042600d414d40d1875e111c310821f07360ab4396877f12ae056416982d509e619944cb4055827604fc404821f06f61f6c007849710a6188442687bf10661fdc1ca80d10bee149c17082f90dae1b74269872d114e19cc0ac874912fe0a9c02a40d1827e04ec404884d043e11ec08a837b0fb6003c28088430f7e1fdc02c8821106624741ca87e1034a125c429862101a220a404a83d511ea18dc20084bd015310ac3ff8339013e0a942ea819a812b0ebc10f81d30dae1c3c17482e1012a02a2068c3af088e188410f839907360ab4396875d0efe255c0ac82d509e213cc06842ad8dae1e3c45582e883a70ebc396875d02b2190c29b412d859e0d44310821f11ea074c52d878f0f2a025c43c88a70206142c156826d02590a3642f813b8c0204ea040c04f010104ee09d85ff0017087c0058848827704fc09d880485031004517413f85be04ec54c88ca82770a3414086150c061f241858800825b1a04041868d0d7604ec0fb81b90e6d01ce1aa80af0186060c0c7869f136a01cc09f8143098a04b2184c8090016185418488008097012c2fe899900950c9e40485e90fed0c5e25e8a2880971724025821f11ae021217fc191055b05544ec85f305e50aa604f82a58baa0c5a141c38106fe025c20440a18c2a02820cbc295032d05fe30a817e84fb05ac25740ef843e03ba10ac21f0429082e1b08958837b10540de4201853a0eaa0f1c6171581074610f877a83370ce41eb416b8c3618f20b2c21f14a9056630b837080270ce4009411b843e1d5a081c21f0ea902fe141820a815f02fc16a82e280830104081808a8097002c433800180162194140800b10661efc421816b01920004057881a8003002c3df884300020a04419816b0236218c06481e30ffe18840b28201009623d42c5885f111a22941cb85ad0c8e1e8443883d90549012e00587bf108620cc08d86210f1e1e6c45387031292191c1c081590b6a012a0b5c00103c6002c3ff88430f7e20cc140862102ca084c08e85010fb6074440d82cf11e21f8415688f5141225d42c5885f097a130c0ee827d10c605ac410819b0c8e1ea437686ef0651066e2d685cf114a0dfc0f2887a82d706943e08339013e17540cd814d02d60c9c3ac825e84fb002c42187bf10660474280803508a209f20e8c00b0fb60c1c0b2400186aa0d4c1a8834b068a0a0431081650016047428087c110661efc421882110360aa43ed800110c608040e887ff009623d444a858b10be1f8445281dd067226142e184ff04cd012e06488430f7e20cc3cd87950e061b8439388e71206012c012864d054b2314218404b85a6012a0e8c35506a60a9455681d10f36073c0e487030dc21c644a042a980160d4414dc307103507c6310889512ea1f8425e81a50672261452382ff0fd5066e04f87c1148e0cac525823d0482107c0cd87eb00f60f4a0f1c2a5120e2ab20b2c00b10ce0a040058865001605943fb86210016047428089f511520aa41e886fb0dfa1bfc381841b0b6216d4453886910fa1b044a488f5112a25d450485cb098620cc3df871d0e76) (ReplayFast.packedGroup 6 0x167c296405580c2002c022881b0fee23f430a8351000a219c42187bf1066182c40482cf055e239a010c00b008a0184429800510ce210c419881b06a203a422b8021052d0116005886700c220ec42187bf000a028402a8095101201143ff800191fa077410f82130c42012c000856b13020e5c52286fd0f420e041bf864702f6062413740458016018441d886700aa01142318095101223f4002821f10861efc419848d00b217c426184d301a61bf43d0838106fe25240bd8189052a0cf2022c061001620ec050805510a6272c1db8abb10c623f4002848710ce188442187bf1066012c000860b0ad620242f884c309a6011447a80d90ffe165c0ee8579046e260202ac0a100c2002c433883b11fa0d141a5882110861efc41980050096123443280f70fc2182c4048055091a17c426984c30192034c34980ef00a6279a077c35306aa03bc4da40f7822a0bf418440558ffe077419c805481df22bc0c788891131034e06481a881a316542c7871c81730abc0d082e90ffe0714054c5a1056102860058005020e0dec18e80958c160182031c4c3089223a2030c00b10bd016631088810009015651680378672261452387ea806b19c438f8432801717fc005402186a209f200dc02105a2087c31086fb13aa006a010c1830182270200dc2d10696087c31086fb0dfa1974453886910fa0c8c4a4888711ea233c0ae84b101720a0200cc6150035005e2d285e680171804005827e801f087c36b8869114e287c05040058276210409d828d157e04ec426813f1012087c1bd87db001e140442187bf10661884002801700321fdc183881b059e23c4010886910fa21cc05788f50c6e1144067871b006a06dc5634021843e1bf437287a111fe0e04081809704da0bfa00cc017000a04ec09f884d1012087c1bd87db001e140442187bf106602a408b81471035005e002813b0fb60d44068400582761f6c09f8809043e0dec007884d0a02210c3df805510360254002813b027e20243df8843043e0dec3ed800f0a02213402a881b002e188402588650f8220cc010805907aa1f8441086370986134c21580ee800b04ec09f88090f7e210c10f837b0fb6003c280884d00aa206c0258865051a005c0318833068a0d2c41083070fee006401080050bee1f8426184d305c200dc43687ff0f2a03e200cc34b10420d4c1aa8345027604fc40487bf1086087c1bd87db001e140442680551036012c432828d002e018c25287c110661fdc01080050fc212f40d2898d003203f406984fb05f6107c04f8203007e022c08f808d016e06441934019827e04ec404821f06f61f6c007884d0096219400b883310861efc01087e1034a0a340318005097a263427484d309860d2c41083450ad218844298019088e218c07b806111321ffc07cc09f03e103de223878f0f3626e4370845305d1018e2b480630742290a00cc13b109a214c223813f1012087c1bd87db001e20cc42187bf00421f840d2850100b2208402a881b0096219400b843d051a15a425286210f8214bc1dc83e300c6001425e84c309a62634274801900c22264077c3750ffd018647a83530c42012c10f87170e3a29ac2cb86cf054e24ec36b86dd0efe1b44169876d00e208ea00cc21f0f1e1e6c453877f0dc2191416982d505d216dc44f400586a604fc09d8809043e0dec3ed800f109a20cc42187bf00421f840d2850100b220844ba82f90f360b4c16a87030dc21b4c17480b7019e00143b686cd136a0a9c1c1808f04761ffc04f819b083d005e310813f02762024146884d0096219410f837b0fb6003c28088430f7e20cc41d8019038a03dc2fa81b701f20d4408b87f7006a15ac431812d0b1615ec296868312960e5c33c8769075a0edc2aa849701de06143878061019e005a08bc21f0c4217dc478804b03960f5447a8637080215ec261859681a3034440d40f982761f6c07c881a81ef188409f813b1012213410f837b0fb6003c08b881b06a20b3c0a9849701ee1c6c3d089fb014103de1678621043e03dc36b878f0511054e146813b109a012c4328833027e20243df8843043e0dec3ed800f0a02006408b881b028e1fdc2b5862110a60edc22380350872218a0a3c21f0c420b3c4788351009608541ea87a90bf623d431b8647089210042bc831e822f04ec3ed80f98032034604a80a9838a188409f813b10120a34426804b10ca087c1bd87db001e14043e088430f7e20cc01081cb0fc21ffc2d080d107aa23d431b84010986165c2bc86470f521c0c37781530151034609d884d0096219414685a10f820d2c054c2b11041006609d8621027e2024426804b043e0dec3ed800f0a02210c3df883300aa206c00c85f711e20b8417c886d0986134c3ca88f50af6165c01b8095860e1fda01bc5f705c221b43ca88f50af60fa436686ff0dba1b443398059041a285c14e896106aa29ac01b808f044206e411d40558c42087c1a882cf022e23c436b886d10f2229c37f81030c92191c13b82828033006409d829b0fb5006609f813b1012087c426837b0fb6003c28088430f7e20cc3fb80210032206c1a883e702fd006609d809510c6213409f883310861efc40487f70042087c1bd87db001e140402c88210fc2015431087c1003203f4069818d01520d141b983d5011623d431b850d0802130c20f842b013e1ffa054c0fd031a)) (q (ReplayFast.packedGroup 6 0x83438b4349841a19a21a3c20d10610d0610688ea857b0af4426433d855a0bca19dc38705e50b1616283de860f0ac41834329858a06c403f432783a60b741ee432589360ad4045803f058a0f8a18fc2b70bcd059e17d82f302ce06c418ec08b04de070c2f2430f917206bc17940058c32001208dc62d023504ee316813a82b318540ac41698c2a05a2185c56b12f10c2628084e680ff148c03f43078a3a01fa17fc52100fd0bf628f807e85f7146c03f42f38a4a01fa0d6c1ad00fd06c60d8807e833b067403f419f833e01fa178c4f700fd0ba626e807e85cf136c03f41af835e01fa172c49700fd0b76249807e85ab145c03f42d3888601fa162c43f00fd0ade21e807e856b13ec03f42b189f201fa157c51300fd0ab621b807e8553138c03f42a7886a01fa152c4e100fd0a8e32b807e853b146403f429b8caa01fa14cc49500fd06ae0d5807e836f0b241c44105836e1264082427d894601fa106c3e1108500661ad801881eb0a0c13e825e819f299447b80cf01e904160e98011841a0044082413f866a04fa052c2d10c4e087c46780a905f21e3c43c865d114e02920abc2d702ad0a5606684d512850a360f281a0851717240008822848704440868181125107de14785bb03ee03844ef418784da0cb200dc24300350176008823f013e0172096c18702590a260c382b68507061c1f94281830e1b5213fc18707e109f60c386da84f7061c1f54277830e1aca13ac187056909be0c3860e84db061c210408b830e022a082c10508e909ae274864e84d31354066825505ce1b7c43687290f2a24aa12ac5f30bf2248a04ec52f0675016e297809c8033006402d4245914a016a11bc63f00b5089e46f805a8447228c02d4217871e016a10ac28b00b50846543805a841f2a1402d420d946a016a104ca2b00b5081e1d4805a840b223402d42039216016a100c20500b507fe104805a83f707fc02d41f38a7e016a0f8c20700b5074e1da805a838716fc02d41c18b7a016a0dec56100b506e62ad805a836f158c02d41b58ab2016a0d9c55f00b5010e2978042835314bc10841a58a86016a0d0c54500b5066e2a0805a832f14bc1dc41918a5e12e20c7c52f076506362ab805a8313157402d41878f8217fc3de41858b3217720c1c38905760c6a030c4c300c105fe26a898a80470b84316802282f7024c1e640638c4a018a0b9c1c505f105be168832481470d1417940298052028a0b4c62d1161020e07281770215016e1d2885a80b3095413d8246803b03a406482cf043e1c8c39588790e5a1b8433b837705ea255c172810d0216016413a816f003a024c02d8083075e1aec0b4415f843e0b444e840f191de2082053c2f505e2057c07840238236008c47783230c8e15fc0da80a711b5029608d802306b616ec14788ef0c8e02940d988e282d3085c134415d83da14f20acc62d0edd055e313877e818f031c3d641538a9e089a0a4c3af0a9e07bc167821f05c21b5c36e88790eba19cc48482f50a7624141b1836101d614a449a409d813a021c2208a9a828f0aac14c88ae8287072c16781ef12e20b8209fc369158504ee1af832302ba1922096c3390e0a08f4567411d848a0caa08dc35d064209cc32341178bde0ba2084c3ed07ea16aa07cc2cf11e103de2b5834881df058408d40d98b3e179a069c0e902d102e636c8872816b030443940a9919e222444340a181862a2a04ac143080a18ea048c6c3044101ce168894280c3112422c401788760b1400b403d8902118c01e89af137501660ab820e80ab032404d848101d21b62025c6d70e5a171a022c59d0ffd00de26985c0805f18941a7402585ba1e4a00dc1fb0385003e206802e80170e7c02c400585e20bcc0fa81f312510006000860500c1000603086090016219c002884d0002216405a811c8003002c43380610002213400280370036206c04a8809019205ac43988530926003a00dc0370016012c42187bf1066001402a88210c16202410f80c9004a274c00d888705a205ec0c4837f0dae0abc0224055801600dc00281490fc2012c43287c10c16202402a87f7004a1ffc0ee80a8804b0014064800b10861efc41980250dfa21a443e88e5031e226426184d30e2d0096002800b10661efc4218621004a087c1c0837f014205ec0c48295021219a2012c0c90902018c2f884d300e61bf44348871061e240c01288c480e70e041bf817b03120a540cb86690f361b840c74055800a032410f800b02921f8402588650f82210c3df8833017100de005804b10ca0d2c410860b101201543fb80730fc202443ff81dd057e168401b83391221024600280c90016210c3df883301220624151838311aa1bf40e788e509a60c3a048c00506a60d54310800b10861efc41989b50cda04240c780d10bdd01ce00280c906a60d541a5804b0c42002c42187bf1066060c44a84d50f361c0c37086ab0706050c039809080ab0014005860b020e0dec109831c808b061c32e826b11dd00de0058345069600dc41040018002181442f85fd0001008648f82e88003001400587bf108620ec4338061008a206c1a8805500421ffc04a800110110086030800b1076011440d802108c623f430a8351000a219c42187bf106612343058809059e17c447384c310da1bfc050c62111020e041bf817b03120a54340866d0e82034422288d880b3) (ReplayFast.packedGroup 6 0x84615b85690bcd083643e83e083670974526419d856e09f419d4195856e06cc171418b8b420f620bec2b7033905861a786b10329042e1b5810a82bf0b0c19a838882b70adc45c82e300df007c25a807e8027004c557815b00de004c55480130bfe08340ad806f020e004c10e821903de07ac1758213124e1b7c34b87110e5220bc424816109162144088810d02fa062c08280e1082e0e1c0af8838841b056c0378013043217fc108820d124d084608381d6841b1b7c34b86d7114e084c17581ef0026056c2ff821f00de041c10e854903ca21240b08851020a0a6441c85fd1342069424686210b5a0844086416181d21204086415f818e0e6c28483c882b71804009412d80022092037c01300de04860008aaa81eb1e74327406f80260c5454a40138026217a01fca7b00fd00ee22380e9124212043cf401f856e0c3a009c21903de079c0f2803b0426004c4d28621003e21942a88431007e182c1068808807f21941ec803f1042182c419880911f21824436884d0f2a111c53383de807f1884000882b05d603d401f87e100de182c18d406f813e04cc09683350baa01bc0a5403f8c162024167803e81eb182442680f50fc203e414b40f5866a06ac1748133029e01be03c8186803f269400981ef000220ac10d82190a92079c0f581e500760bac10980f505460484410801f07b2182c2d082c3066a179c18d82d3035e0eca00fc8210c4200044158549003e182c40482cf05c21b7443686d10f2a094c31d806f097a18240d2884d0386230c18387e102660cdc0a7401f8b9218842568615106603442c785950d9e0d2c38a83550d6a182c40482cf05c21b5c36e88a70da208ec304884d049e19ac038801f06fa0ddc0b081d082430864090879b0dc20a9a090c35b05ae03d42e489a50c42004c25681ef0c2a20cc10e821b043215240f381eb00760fc443c865d0b76057c305880911f223bc19186dd0156056c090863b0afa0dd411c83ab07fe101436680270d46032c0954121914e1884000882b05460f642d082c30bbe16b432784e9024212f425d415f90f216ec32e835b05ae172431084ad0c2a20cc30588ef06462024119815b11f21b74368815f0b2a094c201863a82bf229c1a5871506ba1ad4327874102be119422243f184321b5c153c8f9052d03d64d282190c16182407a40138c12004a106c2cf07d9004e10c8013134a182c07ac84d0996202416782f88027087410d821903de079c0f581e500761824426820d0aa210c441d8447054e182c40489a5059e1fac2bb8001105620cc31083ed01f20f643f0859d067e0f7c4108241002603d21efc621059e185405288f909a6130c1ef86d6854f0a9c1cf860510ce188414b82cf01f21f8415483ed07b2167420943ed8b2623cc170420d909a000441586150a9221941518613041e1fac15685e705860f6410683bd0862154c46b89a5088e1dac4048621059e0b8436b86dd0efe1b4433d858f0b020942106c2a3055a179c13782e3109a20cc41d88d7034220241db82cf05c20ea415a86df08f60b9417f86970e521f6c15e84bd0552031c10687e087bf0d7c1ef41d983b20f620eec1dd07b109ee13d827f061105ee04c817a833b067403f43eb85ae0d6c47743e993020f62087c62d06b60bbc450864e817718541b1837d070e29da008c057091a004423a81ef01be054c05d8097021d09ae30a8879114e0bbc2dd828f03ca09aa1c5c2c307b10c9e19a83d885b31e8c3ca861506b6252431984e9097a0bf200bc01707b10b3615b856f0ca60b0c18f85e50b0a04fc0c840bb83de186417a82cd05b20d841b1837d071602ea13cc2b703660c9a12dc27904b500b601680dc87cf0f5c40d40198c5a006212ec2db04b9093e16d824e81fb0a8c07e43e18a8e29cc0bc8a6706950f7e295877e87bb15344bb43db8c4616bc22d43d98ffe17fc3fe43d784860c043fb43d58b5a06921e9c5eb10bd0f462b5857110bd0f3e1518864833b06b40ce808a878b0adc17941b7854606da1dcc2e305fd091614f8380821704dc19740938216024c08641fb86ba202a0d8c2a3116d067e0d8819f0116070c0fd8244818b07340628926826b061c09a808a876b0b0403b8266876709b41c4431f8ade0c7a024c04904510eae1ad82d711b623ba195c26d06550ea60cf82b500fd0d5e0468004864b074c4b2431d85ba0bea13ac2750bc50c1e0cf81b10115016e169807e80570adc1ee83e300b600aa135c1a50b5a084606f82ed04d611ca101c33703560e22100c627111503f62b9831e80d301a4115403f89a20be200ac015117203f410181d308e207fc1924015836622e415b821103a60c9c101821507c60e7c1008015007e25940ce830685c70a8c0d8819f063906160e0818480ab087c16882e30dae21e44fe89171242015437383570127024c1c043a5888e11fc22c4243800220aa0b0c1610c9d08361068242829308340a4401d841a00720a3c20d028d034610680d0871f08344374035841a00d2002c20d0009020610680808073083401c438b841a28fa1c3c20d0e6104061068100870708345174359841a0d621c0c20d13ad0dfe10687ce86fb08344f84377841a22ba1bac20d0b2d0dce10684d886e308344ee435f841a0fa21aec20d0ccd0d56106873a86a7083438e4351841a19b21a7c20d0d010d36106867c8697))) (q (q (ReplayFast.packedGroup 6 0x6c4433858b097a062c0df82e705d2213415f82b901090afe066874d050f21cc17b83e6835706c400888670546162c25e85c9056e0ae4042806b037e15a430484b5096e01bc42682bd057e08040d5882110a60b7403f832907520c1c136826f0bca0a1c19943198022172441382be85730044468424788e60eda0e1c0110b92214c24082be82170ae40e1408987ea0224123810a837b06f439c431780f2053a113c4e901be089a12bc14f04ae0cba186c3af090e0f2a0a9c79514ce18842d989cf134e058c0a3815285f707d41c042df891a015c50d891482a715340a982df0bb207b4216837685872314222414b82620d5a049c363012504f609e82c2815f052c057414f829e02ba0a6c14d015d0aa615480ae85d30ba40574199833202ba03cc079015d01ee03d80ae81af035c05740db81b602ba0d3c1a7015d068e0d180ae85f30cdc05740d581aa02ba03ec07d015d04ce09980ae825f04bc0574145828a02ba098c131015d0b6631382d8812726ec04940558002015216fc58d07b50b3615183b882df18bc0b742cb87221d6a087c611021d056e151815a8077186c01d401d890200720bec8b902f90a5e30883dc82ff03340bf40fd859203f20c2c18d0309031e24680c681ef0a5c07b400b8ad2002a0dfc0110c2501660df80588313087c0c4427384e6238a090c8690241025626b8094854f0a9c46742bf8fb600443ec4023914e1974168821f0046221a037c24f11720adc0d7806e847b08f405742a790d610041b942a586ba217a146c08510e6206a145ca47015d05460a880ae850b0b4c2f3426b851e1dcc0b841178b26045a001c39d000614aa03fc2dd05e201fa130c441059509563008840832b18840e583ec817f02fc2c4406b8022217a00ac2b7032a0a8c0e982dd002a0f8c179806b064a1e0211cc2b50115069619083230472049c0d241b3836623e2127c0110546090a10ec2f10439070e0e185de841b0bc418e40c3818603044024203856222720f9c23104660e3a07dc2e5056a03ea0d9c6d70cba0faa0d8c011133106ae0648481088e09544a1409d8c4e1bcc3ca8321064618ec1178127024602720d2c35f0d9900de36b878f006d067612780ae83131e3c3cd88790dc206ca04fc09f015d055615280ae824321f401b410990d20832067c1ab015f2a943f04037815e00bc01b8a67019e0d2a00fc2a3003d03661b3815e8097012c04d40b385e60bfc17884aa810f0b741d4403f838206c2015c2ad01b1004609086010bfe0c3454f8aa700220df43c28ab8802f072c17c40118056005c15b827d0ade0044090838b0516065401f808680570044090838b0516005c18f818b0c062a7c153856f056e0afc160858b04fa0dd41ae802b032e180443085db03ae0b34178882105f612f410040178bfe0dd400b87f48147032426a845f112e026a00bc1210c022a9c1be8839091a015c0088603153e0c1440c82cf0192087c1ae801701be02cc342810d14c21a44193887901460cb200bc61d02120a64008812107160a2c23a8473031e0ad4178801703e6177c56582c10bb5005e008828b034a083c0e185db002e022a084c3750fea0df43018a9f02420c143008aa7043e03244288481076e206441c82cf050a03a402b86e303120a32008c0111349021e0008aab032a0e1a008c61f0022021c54f837d06ea17fc4af860106ba00045558aa712061b7c39480c9060a0a2c0848839020a0adc0ca8851062e0bca084c5ff002218040008aab060a20641ba87f50c42187c0438a9f06fa257c553890310da1e5436e86730dbe1ca434b86d7114e21e4064821f03120a2c02b848d0eca1b9c086806102aa214406f826b08e6298427482b504de0424081864f03ca0f52084c82f0f7618841a2836105da080c11087df053e230c04ec35101a100461ba8011155d021e1868120802300441828120802318741ae82df063217fc4af863106fa0a2c13082990c022a9c48186d70dbe1b7443688790d2e19cc3ca8011056e0ea4137831f0bca162c0848585125e064404e8387033a021c19581ab1042189c46187de80231fd40c788390f7620bc008881884c30d742ff819700561fd4130883880570a2c1ae827d00550e1e145827d07890df61ae8a9480ab032402a437580020c4c555435d862a0482130c85108461f52124c009049209820b7c2d1043e19743bf858102dd057e0af83d8859b0b341ec427584ea0f62125c3b507b1017602e83d8840b08141ec4237846e0f620c1c18307b1085e10b83d8827f04fc1ec41098496042207bc0f707b10c2e18583d886af29441ec409f813e0f620edc1db07b10d3e4c783d8800f092c003434384962922141c28307b10cfe37c83d885030a041ec433b88220f6219cc98307b10cd635483d880f301e41ec407780ee0f6212cc25907b1095e12b83d885670acc1ec424184820f6203dc07b07b108fe11f83d885770aec1ec42478496091a187c88507b1099613283d884c309841ec426384c60f6203ec07d07b10b8e2d483d884bf097c1ec426784ce0f62161c24b06850b062cd83d8857f16941ec42a78b460f620f0c1e107b10a5e15f83d884bb0b041ec424f867e0f6211ec33907b108ee1a2835704d9087617282fc843721742ff8864843308f41ec40ef82c603ba0d9c2cf0366071c17041b3859e0b8443981cd0365) (ReplayFast.packedGroup 6 0x3e4174403f8426021412a884d10ce206c02a8593007e18d202ac085103609544268327040a03e40cc401d90ce206c04282cf0c42090c12a884d0f7e005c05983110fb623c4174801d1042276c02a81690dad02ce0078213010a095442688670486206c2c988f5007f1e6c370809b04ad007640d8085059e0954426832711e206640d3400f8486003c0dc801701b62194164802b0fd606fc01f400f810a005c121886501b60954426881b01fe20841ad800f097a0ba415c84b5019a0c440de81d10fb60b5406f84730039012e1018378801f090c07f8821010a005c432804b001e036c0cf82130622206c1ad883b04aa213441987bf002e1f6c18c80b3013605ac0b284250dae1b7c42980df10f2197438882f108f20fac01283ad045e07dc1cd804d079103fe12a884d1036021400b8865009606e418887db01361b7c3948319057a036c1038137097a0ae425a801d08be06f41cb82d305aa0a94045847301fe0f4a09bc865040e005c042804b001e0c440cf80db04aa02cc16982c904da022c06482b1026d012e43282c9002e036c0dc881b04aa213415b8211044e0ae40df87db059a0834274804b10a504f60c582c0801306d400441378976266c09b813d036d003e15d81dd03720954151802b03160b5c11b8217040e003c1c983270491052e0a5828283470e6c10c4015831a0a8c1c5818b0712259c2ef4009842a002400a417384ba09b408240af85460adc1c5818b0bcd019e16e822280670be41748198802f267412188d704b21fdc40d8085059e0954426886709960bd400b881b10ce09643fb8255109a188407c82cf099620cc3df80a5033a2084033883b02e6219401980af10a500ce21485510912188410f84cb088e13b42e685d10e6e13243c8866f0d821c9c1cd858d078200cc4ff82ca815f02bc0ec81e101ae107c098891a815f068c12a81f9033a01ec0578045061201f41328267047e04d20fcc09f01ad02be0ce8133041607e4057417384aa06340c5838b02e60b02033c83310361efc12a884d09960294410862101f209ec03342f5810a219c173c255109a1e143ed427b813e085212cc8d710ce021412a884d0f0a0c443ed420584aa077415d82e70409069e0ce81dd0576099c03c8150833304cc12c81a7033209b413d42c185820b9e007826685b70f4410d42d9826a097a11cc2a3031a059c17e82d30471092e17c8133029d001e17c80068023092c008400b8016004200ac015002100ae015801083c3078400841dd83ba00420dfc1bf00210a0e1418010808b01140084205840a0042108c211002107660ec8010833f067c0084185830a00420dcc1b9002106d60da8010842b0854008418d831a004210bc217002103de07b801085af0c2c00842c187d200420eac1d50021077e0ef8010856b15a400842b387420042155c3a700210a9629680108317062c008429b873e004214cc56d002109f62ff80108433013c1e5416982d2214a0fec07904cd05160ce8199034e0a04136808b0432051413141f980f209b2028c6b9069a014415581f882a3067409f82be820b0674082828080f705440a6807b026204cc02e841e835b09b40af40db85360f3a05dc2f503fa0b6c05d40d5813e03540a68151026206b206ac0d501b508de16081c1046d09ee0458219065d089e00f81ab01f905a6453887902d2089c2dd412f87120cb4097826e828b051419740db81b6107a09ac19d04ba0a04159812f026a06b40574257847a22fc3e2423d862222f20ebc2d706b2001206bc0d7078506b603d841e807b20844298085103600f4426401d8f7e214c042881b003a2132096c2bb0189032606782f907110316067819d071100f610f80c9007a015202dc1ad00b50006000872e8023217c096830510be0e8c40c899d10c21884403801101f20fea035c4d515190046008806b00020c044124011818a0e8c403895f025a217c03580c50746201c4ce88610022217430081170606075a035caed0746201c15287d5018a2064167884911ce21b43ca806b133a21844aa88f4841708f419640c590be1804062402980f20544057813302620c2419d8029047e09ea062c99d10c2031442483a3100e0a943c287d4820b04bc12b40c590be031414d812c818b217c062812d103e1804424819d019e0c1440c83a3100e1eec1058389062a0c4c12e82810faa1fd402a809b10a21b5c15a887905de0412105c849019e0c1440c899d10c20e8c403862705a220bc3dd8345054a1f540eb80550136059405488510dae21b407080e50986134c14c865d07060b62062c85f0002180442483a3100e08f441280cf060a2064167831506261fd4008885d133a2184310820b018a09f41c4834f04ba0a041598135025e0eec197807b0482053c17482a90bb509f613e899d10c218841d1880710320b3c3ea87f5002221741a2826d07de0ca408284e90dd62142062c3a3100e209418a81d710921f54182881906261fd441787bb10720b9c1a2826d011a031416f838112290316167821f0d221a4c43c8869018a0dfa173c23d019e0e2403b8280856b033c0088299056a0ea417e82a9083909660998317029e09b412c832e803b032400e42e3827e04cc18b82be803b007451442bf830e04bc0454077847a04bc196402980ee103c203802904cd092e0f082e304950ae6008885f0022)) (q (ReplayFast.packedGroup 6 0xc099800707ea0a6417c8017011209fc1448065045606a41a18ace802f04cc1fa829905f2006c15f82c700d20d0c198401182660be4125802d0299003604f800303ba0aec14c813f02a206a4034400985422192001c27d11ae26741218011010a219c001800d00460dec00483d7039620ec12a884d10661efc17587db057a123402b876512061b5c36f86dd0cba1a5c39486730da20b7c086806101be18840138013003a08841a28367002e20842ca82d10201009e48186df0e52135413480a10226034434780f2803b00241eb87bf002624f200bc25104a609c4047838080270a4c122401184860214433801700461f6a006c243004600241eb800310761f6c02b8255109a123404282bd06f6004443382eb0c42004c1a2836704ee208404682d113b624dc36b86df0cba1a5c394832106460b7c08680610156005426a82950142031c01c82350019005609481928027000c41d87db04aa2134246808510ce0454433862104aa2134001883b0fb61234042800907ae0af4008821f10661efc175819d019e002c41082d113b61b5c36f86dd10da197445386970e5219cc3ca82df00c228dc00a811b10d6134c432858d0aa20d54028400b819e06740058339008a1fac154807d029e0414009807a8023090c011808504860024433801d10420d9c1938339000620ec12a884d0912045400580450fd605141938367066a1a1c03b82bf02620a04014801101b9000e121800300470c0c004400390ce008c042800907ae1f6c1de8255109a000c0e589030dbe1ca401380a110a610c40e982dd041211d40ff81f1083e0104159805f0589009e04287db04aa213400483d70396240c36f87290dae0af408b8023010a090c067872d04aa0af43ed83bd043e2134419800910ca036c15b800f1042009c42981c31452018425e82ff09d2295c1e383b101ce038c384869d0256111c1fe816f06a9009e15b818500fe09e414d87ea801f0d9c17c812e8007008c04282430fb606d40578865000606d410f800907ae095442688330f7e188408481150f42120403388528007008c0da8243015e2194004800f1042021412a82bd110e21b43ca86df0e521b5c453862705a2008c3ed81b5077a087c426883311ea16342c88067005e0d2c1af88530e0e111c46280030efd008e1738084803b1f6c12a8acd1099003e0ce800b013e1a1c0228131001e107a00bc2550ec5004e133803102620372007c2b303c20a92005c36705f20a2a004c99d11ae219c3108255109a206c41987bf010a0b3c00787f70012002c410835b0026065401b88f1014a21e432e802309860072009c7f70096206c1ad82cf0c420954426824310661efc00b8865031a00ac26a80cd02e209ac10086d70dba21b40f581e70026197433983eb064615f40928127007e02bc0d288db10760e6403a804f039a009a01fc1cb013a1654126804903e500ae43281bf031a090c00b805900560aa402a87ea8057090c00b80db10ca06340df810b0fee188440d8615007e0edc0cd85ad03821fac156802b059a0e2c27480f512b9016600b80db10ca0adc00f818505521faa025c81b06b60b3c310861504aa213441987db057a276c0b2816b0dae1b7c07280e110f2197434b87110e52243c147832303ca004c218848d122a0184025838d082e1c244f98a0e809712340d1817b068d002e004808510361fdc1678621048609544268017001606544788327008a033c18d801905521fac120805d01ae04d40a5825e80330c9c03d817301ae08fc0ec825e801700243fb808504aa2134121881b002e219406d818d037e042c183831b001620ec00c895d0dbe1ca402c87eb055a00ac137804b09aa03341d2885305ca0ea2025c1bf001601643f5801705f20aa40254059831a01560e080bf041d012e00b818d037e042c183803f076e066c0e087eb055a0cf401582cd023209bc0b6814c807f0c1c172823880330e2c14281ac801706340df810b002e0adc108826102fa0614137826d02da1fac005805906650026042881b0fee0b3c3108255109a20cc3df84ad003220841ad8009032a00dc47880a510f21974011801d89a616ec43681010de9002640d882106b61fdc12a884d0486005c43280db031a00240ad883b003a1354066817104d6074436f81e501be1ca41d281a110a60b941788246803b005c12181af103620841ad84ad04aa213430a82e9043a214c223801d12ba072c36b81b30d6e21e40ab8231046616ec33f80ed01d61a8200ec2e9031a0e2c0c5819d0712042c025400990360d6c3fb824304aa213441980170fb60af44ed816b02ca1b5c36f885301be039407088790d2e1c4400482f108f20a3c41d8319075a0204009891503460f3404c83468033021440d87f7059e18841218255109a005c00c819511e20c9c06782e905c50066042881b0c4209544268243002e219406d818d0636056c41d801909aa03340b886df10da1ca43ca83a51186214c2c582e505e2042c02d80fb011500660d7818d05d20be4099814d0232059c1698186801f0074433800f03721884121803f10420c4400c403f90ce0c4440d8085059e095442687db11e200fc2c986351112026a01fc045034d0076433800f03721884121801d00aa00fc41080190622090a00cc81b010a095442687db0136006436b4055810a206c12a884d002e) (q (ReplayFast.packedGroup 6 0x25740e58a3b053e0a4c36b86df10da0524023804f10f219d43ca8853017625a417280df06c6047c1a4816106a202dc3458095014e02ac05681410efe131c29383528017000c00488650362219c06d881b059e06bc003883b10661efc188818b07161fdc1ca800b1042057c0d68327068a0da41b582d312d209d4372819110d2090417081c504bd002e0018621059e0bbc1ad86e510d21bc4439817911f20fac19180cb017a1cfc0e382730246049c08789c3075e1112004c99d10ce0024005800f0479002e4ce88670012003411e400981b6002411e80031036001c0f4814312ba0a4436b887912d20d1406482ef10410026001886501b6206c16781af0622062c1c5819d00561fdc1a289690dca21a437882e1038a099c12f8079045a06b407840059006000c04287db000a0f5c003883b10661efc00d8009001e095442682bd00d612340058821110e02a4090806310da134c35f87790f42054a007c2a10005002600187db000e20ec00283d700ae02140f482eb10661efc00d88650012030412a884d063205fc34982df021a003c0e58287004e1b7c3948060801f000c02b80c102fe1a4c0888175003e043416f875f09aa044c06d82eb043e03640078821007201cc2dc81ed07c9003e0018487075e030406d8057043e062c1c580d910420b4444389370dae1b7c0bb81810eba1c4418683cd084a0fe42f180350b5a0572004c00310ca1f6c003883b07ae015c04281e90f7e006c1bd8255109a0af418c80090396008448186df0dba1a5c33982df002608a2004c8650036036c0c5838b033a00ac005836d06de09dc169807904ea098c2c3830e800b200c18d800f10361f6c003883b010a20cc00d80050022095415e80090052208400e80330089004600185b3016a00b431586d6800b000c310808510360b3c3ed8007107620cc10d8011016a030436b86df10da21e434b87290f2a095442683190146230c0308083003e0e5c1cd839905ae00142c7836106e10046109821b0592003c310808510360b3c3ed821f000e20ec41987bf00360dec0088255109a0af418c809b0dae1b7c36e88790cba1ca43688061003220841ad85bb002e27f4191802501c204ac00a86610d4a01c404b81cf01a2094a00cc00301361b7c34b86d710f20b3c1bd80c9068a09b411d81650206023454880e505f5003e40d87db000e20ec04288330036036c0078175019e030400c802c801f000c003883b0036036c2a585b3010a206c16787db06f6003c42983af0dd203a424381f503c6113434886d70f1e02d4556819d005e213415e8093007500be419844f02aa03544108a67054d003e00d80db10361f6c042883308c600b412a82bd001220840148385001d00a6556879b0dc20a32007c00305f2006c003818f001e0aa417482af053a1fac19f8471048204e2004c0290011003e0ce81dd0576027c03d800f008a076c133841f00fa0cfa016c0030c4202d436b886d10f2229c3ca89cf01de008a015c38b0189008e5398a670a8e07ea00fc1811409004615180f705a60b6c188812d033a09dc0084017800602141f382cf0fb620cc3df8017017224dc36b80e100a6013443c81d7000a198c17681c90375006616780d28023004400c401b933a006a00ec145033a0c6c0c182bb03ba07f41364019800e086c16481dd04360b6c09e401180060b24003819d03160b5c0ee82670556097c03c804300da08aa003c99d04fa219c46b8011000e18840428255109a03e4325401191ae000c12a8011000e0ef41bd86110c42007400c87bf10661f6c042884d018625d43c7879b0eba229c37089a7139e005c05a81630a9a00b447881790bee1bdc12d83648033188412a8011000e1f6c432808501b621340618023056e0a1c36f886d0e521e5405088c310a6162c16e83a90031007612a800709aa213200cc26f0421005e1eb828c802309f4433864110ce235c0038017010a09643fb864b000620cc3df8463020e07bc0c48a5c800f09f4003400f81620042003c8d7003a001c4338085000622e4007823d0542219406d801f00de0adc15a892f052209bc1d4819707c6011c18180030396206c0f7809112b9003e18880230fee2194181800d8006067431080cf103600341f78821068a003c15482e90fd6011419f811d04820a0c06b82d8801f067400c81990089001e46b8006801b289400140099356000a003c003003a219c3ed800d000e002400680850fb6001c0e5821f019e095412782b7109a0af448186d70dbe1b7439486730056003c41082d10c4e00c425e82b9145200bc108403180061cb43df82f305fe11ec16e84e900c2214c52b83c7088e038c3bf83fd068214c429a8224805f214c043826e800f02141f3800710ca164c12a884d0bde026a003c3d70fee033c12a824f056e03f40d581bf05fe0bc4003803c801b02143ed88330f7e0ef412a8023109a0af4432800d0056002c410802d8006221c43687950dbe1ca4168854d043e188451b80370242130c269865d114e1afc09d89cf14ce051c1a583550e0e1cf44f082c280170d9c005402b84260c6a006c003004621943fb83e707ae00342d9882102b200a63ce888680470ad4057401d91ae006e00b8867010a0c0c42288330f7e206c11e8003099607bc0838621077e062431b401791ae0bd2003c007002e07540ef827e802f) (ReplayFast.packedGroup 2 0x446b827d000a0c0c00d8005010a002c00185b30012206c083821f000e20ec41987bf133a219c310823d03de04241f7875f0f420d8c14b8645075e0624011400b8006006c04280050012206c16781af020e087c003883b10661efc1bd88650362219c310800b06221fdc1ca81ef0286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h50 h60 h63 h64 h92 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4017,(R u1 Z5 1),(R u1 Z5 1)⟩,Z952,(R u37 Z1913 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u7 Z314 7),(R u71 Z1165 71),Z2227,Z3386⟩,⟨Z535,(R u92 Z1425 92),Z2435,Z3618⟩,⟨Z769,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2719 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4062 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z991 u28 28),(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u71 Z370 71),Z1195,Z2265,Z3446⟩,⟨Z599,(R Z1469 u30 30),Z2485,Z3696⟩,⟨Z795,Z1754,Z2792,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4121 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1058,Z2056,(R u63 Z3230 63)⟩,⟨Z452,Z1222,Z2332,Z3510⟩,⟨(R Z675 u30 30),Z1546,(R (R Z2641 u113 113) u123 123),Z3754⟩,⟨(R u65 Z849 65),Z1822,(R Z2853 u127 127),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z181,(R Z4156 u50 50),Z181,Z181⟩,Z1125,(R Z2165 u105 105),Z3321⟩,⟨Z496,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2368,Z3570⟩,⟨(R u7 Z723 7),(R u63 Z1571 63),Z2680,Z3787⟩,⟨Z909,Z1868,Z2908,(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z961,(R u101 Z1934 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u71 Z330 71),(R u71 Z1172 71),Z2234,Z3424⟩,⟨(R Z567 u28 28),(R u92 Z1429 92),Z2450,Z3644⟩,⟨Z775,Z1656,(R (R Z2748 u113 113) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4075,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z996 u28 28),Z2028,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u1 Z395 1),Z1200,Z2269,Z3456⟩,⟨(R Z620 u5 5),(R Z1494 u89 89),(R u57 Z2503 57),Z3713⟩,⟨Z799,Z1760,Z2798,Z3886⟩⟩,⟨⟨⟨Z153,(R Z4134 u50 50),Z153,Z153⟩,(R Z1075 u69 69),(R u57 Z2070 57),(R (R u63 Z3234 63) u64 64)⟩,⟨Z456,Z1226,Z2340,Z3519⟩,⟨Z692,Z1556,Z2647,Z3760⟩,⟨Z869,Z1840,Z2859,Z3942⟩⟩,⟨⟨Z186,Z1129,Z2193,Z3325⟩,⟨Z503,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2382,Z3577⟩,⟨(R u71 Z742 71),Z1581,Z2685,Z3793⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1940 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u7 Z337 7),Z1182,Z2253,Z3432⟩,⟨(R Z572 u28 28),(R u92 Z1437 92),(R Z2461 u64 64),Z3658⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),Z2767,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4092 u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,Z2034,Z3158⟩,⟨(R u65 Z418 65),Z1209,(R u37 Z2291 37),Z3472⟩,⟨Z631,(R (R Z1498 u89 89) u125 125),Z2597,Z3721⟩,⟨Z804,Z1788,(R u63 Z2808 63),Z3905⟩⟩,⟨⟨⟨Z158,(R Z4141 u50 50),Z158,Z158⟩,(R Z1098 u30 30),Z2124,Z3307⟩,⟨Z462,(R u57 Z1242 57),Z2345,Z3531⟩,⟨Z704,(R u63 Z1560 63),Z2666,Z3765⟩,⟨(R Z887 u50 50),Z1847,Z2869,Z3949⟩⟩,⟨⟨Z259,(R u7 Z1141 7),(R Z2218 u105 105),Z3334⟩,⟨Z515,(R Z1363 u28 28),(R u63 Z2394 63),Z3591⟩,⟨(R u71 Z751 71),Z1590,Z2691,Z3820⟩,⟨Z928,(R u101 Z1898 101),(R u57 Z2924 57),Z3990⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4044 u50 50),Z35,Z35⟩,Z974,(R u37 (R u7 Z1973 7) 37),(R u57 Z3014 57)⟩,⟨(R u7 Z343 7),Z1189,Z2257,Z3439⟩,⟨(R u92 Z588 92),(R u92 Z1441 92),Z2473,Z3666⟩,⟨Z787,Z1723,Z2780,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4108 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),Z2052,(R (R Z3182 u30 30) u64 64)⟩,⟨Z443,Z1217,(R u101 Z2317 101),Z3500⟩,⟨Z644,Z1534,Z2616,Z3746⟩,⟨(R u1 Z827 1),Z1814,(R u63 Z2824 63),Z3923⟩⟩,⟨⟨⟨Z162,(R Z4150 u60 60),Z162,Z162⟩,Z1112,(R Z2140 u58 58),(R Z3312 u127 127)⟩,⟨Z479,(R u57 Z1250 57),Z2351,Z3564⟩,⟨(R u7 Z714 7),Z1565,Z2676,Z3773⟩,⟨Z897,Z1853,(R Z2884 u64 64),Z3956⟩⟩,⟨⟨Z287,(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨Z525,(R u92 Z1375 92),Z2412,Z3613⟩,⟨Z761,(R Z1605 u127 127),(R u37 Z2703 37),Z3827⟩,⟨Z943,(R u37 Z1906 37),(R u57 Z2928 57),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4019,(R u1 Z6 1),(R u1 Z6 1)⟩,Z954,(R u37 Z1914 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1167 71),Z2228,Z3388⟩,⟨Z538,(R u92 Z1426 92),Z2436,Z3619⟩,⟨Z770,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2722,Z3837⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z992 u28 28),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57)⟩,⟨Z386,Z1196,Z2266,Z3447⟩,⟨Z602,(R Z1470 u30 30),Z2486,Z3707⟩,⟨Z796,Z1756,Z2794,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4126 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1060,Z2057,(R u63 Z3231 63)⟩,⟨Z453,Z1223,Z2335,Z3512⟩,⟨(R Z678 u30 30),Z1551,(R (R Z2642 u113 113) u123 123),Z3756⟩,⟨(R (R Z859 u89 89) u113 113),Z1834,(R Z2856 u127 127),Z3939⟩⟩,⟨⟨⟨Z182,(R Z4159 u60 60),Z182,Z182⟩,Z1126,Z2170,Z3322⟩,⟨Z497,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2370,Z3572⟩,⟨(R u7 Z725 7),(R u63 Z1572 63),Z2681,Z3789⟩,⟨Z914,Z1869,Z2909,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,Z964,(R u101 Z1936 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1174 71),Z2236,Z3425⟩,⟨(R Z569 u28 28),(R u92 Z1430 92),(R Z2456 u64 64),Z3645⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),Z2753,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4076 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z2029,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z398 1),Z1201,Z2273,Z3458⟩,⟨(R Z621 u5 5),(R (R Z1495 u89 89) u125 125),(R Z2511 u50 50),Z3715⟩,⟨Z800,Z1763,Z2804,Z3895⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,Z1076,(R u57 Z2074 57),(R (R u63 Z3235 63) u64 64)⟩,⟨Z457,Z1228,Z2341,Z3521⟩,⟨Z699,(R u63 Z1557 63),Z2653,Z3762⟩,⟨Z875,Z1842,Z2860,Z3943⟩⟩,⟨⟨Z188,(R u7 Z1132 7),Z2194,Z3327⟩,⟨Z509,Z1341,(R u63 Z2385 63),Z3578⟩,⟨(R u71 Z745 71),Z1582,Z2686,Z3794⟩,⟨Z922,(R u101 Z1890 101),(R u57 Z2921 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z1957,(R u63 (R u57 Z3011 57) 63)⟩,⟨(R u7 Z339 7),Z1183,Z2254,Z3433⟩,⟨(R u92 Z575 92),(R u92 Z1438 92),Z2464,Z3660⟩,⟨Z782,(R u101 (R u65 Z1692 65) 101),Z2768,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4097 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,Z2035,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z424 65),Z1210,Z2299,Z3475⟩,⟨Z635,(R (R Z1499 u89 89) u125 125),Z2607,Z3722⟩,⟨(R u1 Z814 1),Z1791,(R u63 Z2811 63),Z3906⟩⟩,⟨⟨⟨Z159,(R Z4144 u60 60),Z159,Z159⟩,(R Z1102 u30 30),Z2130,Z3308⟩,⟨Z467,(R u57 Z1244 57),Z2346,Z3534⟩,⟨(R u7 Z707 7),(R u63 Z1562 63),(R (R Z2668 u50 50) u60 60),Z3767⟩,⟨Z891,Z1848,Z2875,Z3952⟩⟩,⟨⟨Z261,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3335⟩,⟨Z519,(R Z1364 u28 28),(R u63 Z2401 63),Z3593⟩,⟨Z754,Z1591,Z2692,Z3823⟩,⟨Z932,(R u101 Z1899 101),(R u57 Z2925 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4047 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z977,(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57)⟩,⟨(R u71 Z365 71),Z1191,Z2258,Z3441⟩,⟨(R u92 Z589 92),(R u92 Z1444 92),Z2482,Z3668⟩,⟨Z788,Z1727,Z2783,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4111 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1049 u5 5),Z2053,(R (R Z3183 u30 30) u58 58)⟩,⟨Z444,Z1219,(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨(R Z647 u69 69),Z1535,Z2618,Z3750⟩,⟨Z833,Z1817,Z2829,(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z164,(R Z4153 u50 50),Z164,Z164⟩,Z1121,(R Z2141 u58 58),(R Z3313 u127 127)⟩,⟨Z484,(R u57 Z1251 57),Z2356,Z3566⟩,⟨(R u7 Z716 7),(R u63 Z1566 63),Z2677,Z3774⟩,⟨Z902,Z1854,(R Z2885 u64 64),(R Z3957 u60 60)⟩⟩,⟨⟨Z290,(R u71 Z1158 71),Z2223,Z3382⟩,⟨Z526,(R (R Z1393 u89 89) u123 123),Z2415,Z3614⟩,⟨Z764,Z1606,(R u37 Z2706 37),Z3829⟩,⟨Z944,(R u37 Z1907 37),(R (R u57 Z2929 57) u58 58),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u37 Z1915 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u71 Z320 71),(R u71 Z1169 71),Z2230,Z3390⟩,⟨Z540,(R u92 Z1427 92),Z2439,Z3620⟩,⟨Z772,(R u92 Z1639 92),(R u101 Z2729 101),Z3841⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4073 u50 50),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z994 u28 28),Z2011,(R u57 Z3111 57)⟩,⟨(R u1 Z389 1),Z1197,Z2267,Z3449⟩,⟨Z605,(R Z1472 u30 30),Z2487,Z3708⟩,⟨Z797,Z1757,Z2795,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4127 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1067,Z2060,(R (R u63 Z3232 63) u64 64)⟩,⟨Z454,Z1224,Z2336,Z3514⟩,⟨Z680,Z1553,(R (R Z2644 u113 113) u123 123),Z3757⟩,⟨Z864,Z1838,(R Z2857 u127 127),Z3940⟩⟩,⟨⟨⟨Z183,(R Z4162 u60 60),Z183,Z183⟩,Z1127,Z2183,Z3323⟩,⟨Z499,(R (R Z1312 u28 28) u58 58),Z2373,Z3574⟩,⟨(R u71 Z739 71),Z1574,Z2683,Z3791⟩,⟨Z917,Z1870,Z2910,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,(R u101 Z1938 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z334,(R u71 Z1175 71),Z2238,Z3427⟩,⟨(R Z570 u28 28),(R u92 Z1433 92),(R Z2458 u64 64),Z3651⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2755,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4085,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1023,Z2030,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z402 1),Z1202,Z2276,Z3469⟩,⟨(R Z625 u5 5),(R (R Z1496 u89 89) u125 125),(R Z2590 u113 113),Z3716⟩,⟨Z802,Z1765,Z2806,Z3896⟩⟩,⟨⟨⟨Z156,(R Z4137 u60 60),Z156,Z156⟩,Z1080,(R u57 Z2076 57),(R (R u63 Z3236 63) u64 64)⟩,⟨Z459,Z1233,Z2342,Z3524⟩,⟨Z701,Z1558,Z2654,Z3763⟩,⟨Z878,Z1843,Z2862,Z3946⟩⟩,⟨⟨Z189,(R u7 Z1135 7),Z2195,Z3328⟩,⟨Z512,Z1358,(R u63 Z2388 63),Z3579⟩,⟨(R u71 Z746 71),Z1584,Z2689,Z3801⟩,⟨Z924,(R u101 Z1891 101),(R u57 Z2922 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4041,(R u65 Z33 65),(R u65 Z33 65)⟩,Z971,(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3012 57) 63)⟩,⟨(R u7 Z341 7),Z1184,Z2255,Z3434⟩,⟨(R u92 Z582 92),(R u92 Z1439 92),Z2469,Z3663⟩,⟨Z783,(R u101 (R u65 Z1698 65) 101),Z2773,Z3876⟩⟩,⟨⟨⟨Z87,(R Z4098 u60 60),Z87,Z87⟩,Z1034,Z2048,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R (R Z436 u89 89) u105 105),Z1212,(R u101 Z2304 101),Z3477⟩,⟨Z637,Z1528,Z2610,Z3724⟩,⟨(R u1 Z817 1),Z1799,(R u63 Z2815 63),Z3913⟩⟩,⟨⟨⟨Z160,(R Z4147 u50 50),Z160,Z160⟩,Z1103,Z2135,Z3309⟩,⟨Z473,(R u57 Z1245 57),Z2348,Z3545⟩,⟨(R u7 Z710 7),(R u63 Z1563 63),(R (R Z2669 u50 50) u60 60),Z3769⟩,⟨Z894,Z1850,(R Z2881 u64 64),(R Z3954 u50 50)⟩⟩,⟨⟨Z265,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3337⟩,⟨Z522,(R Z1365 u28 28),Z2404,Z3596⟩,⟨Z758,(R Z1603 u127 127),Z2699,Z3825⟩,⟨Z935,(R u101 Z1901 101),(R u57 Z2926 57),(R Z3993 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u101 (R u71 Z1988 71) 101),(R u122 (R u92 Z3093 92) 122)⟩,⟨(R u71 Z366 71),Z1193,Z2259,Z3443⟩,⟨(R u92 Z591 92),(R u92 Z1446 92),Z2483,Z3670⟩,⟨Z791,(R Z1735 u50 50),Z2786,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,Z2054,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z446,Z1220,Z2329,Z3506⟩,⟨Z652,Z1536,Z2619,Z3752⟩,⟨(R u65 Z840 65),Z1818,Z2833,(R Z3928 u50 50)⟩⟩,⟨⟨⟨Z178,(R Z4154 u50 50),Z178,Z178⟩,Z1123,(R Z2142 u58 58),Z3317⟩,⟨Z490,(R u57 Z1253 57),Z2359,Z3568⟩,⟨(R u7 Z720 7),(R u63 Z1568 63),Z2678,Z3784⟩,⟨Z903,Z1865,Z2906,Z3963⟩⟩,⟨⟨Z293,(R u71 Z1161 71),Z2224,Z3384⟩,⟨Z529,(R u92 Z1422 92),Z2421,Z3615⟩,⟨Z765,Z1614,(R u37 Z2710 37),Z3830⟩,⟨Z947,(R u37 Z1910 37),(R u122 (R u121 Z2973 121) 122),(R Z4011 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,Z958,(R u101 Z1933 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u71 Z321 71),(R u71 Z1171 71),Z2232,Z3412⟩,⟨Z546,(R u92 Z1428 92),Z2442,Z3635⟩,⟨Z774,(R u92 Z1644 92),(R u101 Z2742 101),Z3854⟩⟩,⟨⟨⟨Z61,Z4074,Z61,Z61⟩,(R Z995 u28 28),Z2027,(R u57 Z3112 57)⟩,⟨(R u1 Z392 1),Z1199,Z2268,Z3452⟩,⟨Z609,Z1487,(R u57 Z2499 57),Z3710⟩,⟨Z798,Z1758,Z2797,Z3885⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,(R Z1072 u69 69),(R u57 Z2067 57),(R (R u63 Z3233 63) u64 64)⟩,⟨Z455,Z1225,Z2339,Z3515⟩,⟨Z684,Z1555,(R (R Z2646 u113 113) u123 123),Z3759⟩,⟨Z866,Z1839,(R Z2858 u127 127),Z3941⟩⟩,⟨⟨⟨Z185,(R Z4165 u60 60),Z185,Z185⟩,Z1128,Z2191,Z3324⟩,⟨Z500,(R (R Z1313 u30 30) u58 58),Z2376,Z3575⟩,⟨(R u71 Z740 71),Z1580,Z2684,Z3792⟩,⟨Z919,(R u37 Z1875 37),Z2911,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u101 Z1939 101),(R u122 Z2998 122)⟩,⟨(R u7 Z336 7),Z1177,Z2241,Z3430⟩,⟨(R Z571 u28 28),(R u92 Z1434 92),(R Z2460 u64 64),Z3652⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),Z2762,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4091 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,Z2033,(R u57 Z3123 57)⟩,⟨(R u1 Z404 1),Z1205,(R u37 Z2278 37),Z3470⟩,⟨Z628,(R Z1497 u125 125),Z2594,Z3719⟩,⟨Z803,Z1773,Z2807,Z3899⟩⟩,⟨⟨⟨Z157,Z4138,Z157,Z157⟩,(R Z1097 u30 30),Z2117,(R u63 Z3237 63)⟩,⟨Z460,(R u57 Z1239 57),Z2343,Z3525⟩,⟨Z702,Z1559,Z2657,Z3764⟩,⟨Z881,Z1844,Z2863,Z3947⟩⟩,⟨⟨Z247,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3333⟩,⟨Z514,(R Z1362 u28 28),(R u63 Z2392 63),Z3589⟩,⟨(R u71 Z749 71),Z1585,Z2690,Z3816⟩,⟨Z926,(R u101 Z1892 101),(R u57 Z2923 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57)⟩,⟨(R u7 Z342 7),Z1187,Z2256,Z3437⟩,⟨(R u92 Z586 92),(R u92 Z1440 92),Z2472,Z3665⟩,⟨Z785,Z1712,(R Z2776 u50 50),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4105,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1044 u5 5),Z2051,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z440,Z1213,(R u101 Z2311 101),Z3488⟩,⟨Z641,Z1529,Z2615,Z3733⟩,⟨(R u1 Z821 1),Z1813,(R u63 Z2817 63),Z3921⟩⟩,⟨⟨⟨Z161,Z4149,Z161,Z161⟩,Z1105,(R Z2138 u58 58),Z3310⟩,⟨Z477,(R u57 Z1248 57),Z2349,Z3563⟩,⟨(R u7 Z713 7),Z1564,Z2674,Z3771⟩,⟨Z895,Z1851,(R Z2883 u64 64),Z3955⟩⟩,⟨⟨Z285,(R u7 Z1148 7),(R Z2221 u123 123),Z3339⟩,⟨Z523,(R Z1366 u28 28),Z2409,Z3609⟩,⟨Z759,(R Z1604 u127 127),Z2700,Z3826⟩,⟨Z940,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4059 u50 50),(R u1 Z40 1),(R u1 Z40 1)⟩,Z982,(R u101 (R u71 Z1997 71) 101),(R u122 (R u92 Z3094 92) 122)⟩,⟨(R u71 Z368 71),Z1194,Z2264,Z3445⟩,⟨Z594,Z1447,Z2484,Z3689⟩,⟨Z794,Z1750,Z2791,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4120 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,Z2055,(R u63 Z3229 63)⟩,⟨Z450,Z1221,Z2330,Z3509⟩,⟨(R Z673 u30 30),Z1540,Z2639,Z3753⟩,⟨(R u65 Z843 65),Z1819,Z2839,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z180,(R (R Z4155 u50 50) u60 60),Z180,Z180⟩,Z1124,(R Z2143 u58 58),Z3319⟩,⟨Z493,Z1288,Z2362,Z3569⟩,⟨(R u7 Z722 7),(R u63 Z1569 63),Z2679,Z3786⟩,⟨Z906,Z1866,Z2907,(R Z3974 u50 50)⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1163 71),Z2225,Z3385⟩,⟨Z532,(R u92 Z1423 92),(R Z2432 u127 127),Z3616⟩,⟨Z768,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3833⟩,⟨Z950,(R u37 Z1911 37),(R u122 (R u121 Z2974 121) 122),(R Z4014 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
