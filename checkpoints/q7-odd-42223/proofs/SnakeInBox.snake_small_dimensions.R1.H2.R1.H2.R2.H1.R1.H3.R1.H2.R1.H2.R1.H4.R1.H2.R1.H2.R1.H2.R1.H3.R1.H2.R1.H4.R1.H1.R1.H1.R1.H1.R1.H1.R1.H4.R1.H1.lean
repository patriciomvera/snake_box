import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 1531963) (lf 53332690001951) (lf 3326231)) (node (lf 14295474325) (lf 35738356260897) (lf 843877) (lf 3375457)) (node (lf 6375596059) (lf 7315628109) (lf 1144046262788374702) (lf 102266124582956)) (node (lf 26941055131661) (lf 119311441666201) (lf 1153060609606910172) (lf 26941055131661))) (node (node (lf 95118293082253) (lf 35738221912093) (lf 1843297) (lf 3178809)) (node (lf 31338296188949) (lf 1613893) (lf 15772442795) (lf 3408249)) (node (lf 18144022470681) (lf 62128917192721) (lf 1007735) (lf 125357748158536)) (node (lf 7449600047) (lf 16846135515) (lf 1153061709118554334) (lf 7449600047))) (node (node (lf 3288473609) (lf 139101174472877) (lf 8302034753247350751392) (lf 3547567)) (node (lf 32437673631771) (lf 14362935495) (lf 130307900350637) (lf 3441023)) (node (lf 123705863954585) (lf 1794259) (lf 8523800679) (lf 123705863954585)) (node (lf 62126769446929) (lf 68725987057741) (lf 1157564758318907584) (lf 62126769446929))) (node (node (lf 1728661) (lf 106115691405471) (lf 130307497681093) (lf 3391829)) (node (lf 85837127663781805736230924) (lf 972891882211819716) (lf 69826572574823) (lf 125354795368476)) (node (lf 15369347237) (lf 12618104422856248672278) (lf 16980598971) (lf 15369347237)) (node (lf 12349374612) (lf 139103322218709) (lf 3326217) (lf 12349374612)))) (node (node (node (lf 2483134469) (lf 105016045559979) (lf 12913288357382577635358) (lf 3522841)) (node (lf 152837887868951) (lf 11806208975238779502624) (lf 925797) (lf 3514795)) (node (lf 10805829787) (lf 14832738501) (lf 7584210993) (lf 131952938975276)) (node (lf 90673421184014633310388236) (lf 123709622395033) (lf 1153060608667254972) (lf 90673421184014633310388236))) (node (node (lf 112160656195725) (lf 11658900734477227884572) (lf 1585320401457250336) (lf 3359035)) (node (lf 10330428900450345582600) (lf 11953940561512800755716) (lf 68726792478821) (lf 3539321)) (node (lf 35736342732825) (lf 132506252353737) (lf 1007699) (lf 138552693194836)) (node (lf 16040468655) (lf 14698569883) (lf 1148555359906676926) (lf 16040468655))) (node (node (lf 5436219409) (lf 9298023808194401632412) (lf 9445746396616225063072) (lf 3227975)) (node (lf 102815008792731) (lf 44535120453701) (lf 132507057823917) (lf 105563317338136)) (node (lf 106113677893777) (lf 1531274456545771540) (lf 8523849851) (lf 106113677893777)) (node (lf 132504104607917) (lf 68725718556701) (lf 3227907) (lf 132504104607917))) (node (node (lf 1220629) (lf 140200686117039) (lf 129757741859012) (lf 3408215)) (node (lf 121508719730843) (lf 972891882211803272) (lf 69826438291503) (lf 1409068)) (node (lf 15436464295) (lf 122610110881991) (lf 16846250171) (lf 15436464295)) (node (lf 104465954029718) (lf 139103322218653) (lf 3162383) (lf 104465954029718)))) (node (node (node (lf 1188989885118226436) (lf 1126003273486385306) (lf 140202833862871) (lf 3178785)) (node (lf 14429659287) (lf 141300197744829) (lf 7449976939) (lf 3359083)) (node (lf 10671579287) (lf 14832738445) (lf 141303419363565) (lf 117660227125306)) (node (lf 95119232770189) (lf 1008925627771322520) (lf 14093884496544902398014) (lf 95119232770189))) (node (node (lf 1302673) (lf 12685107357) (lf 141302345490653) (lf 3326269)) (node (lf 119309428007061) (lf 125908377247941) (lf 68727060930605) (lf 3391869)) (node (lf 35736342700049) (lf 1728595) (lf 13651140118577370775602) (lf 131956428636256)) (node (lf 12819226791) (lf 53332555817045) (lf 141304358904033) (lf 12819226791))) (node (node (lf 10805715081) (lf 69823350956091) (lf 15504023779) (lf 3195211)) (node (lf 120409073885339) (lf 44535120437257) (lf 139104127590605) (lf 131951596797976)) (node (lf 123708011454617) (lf 121510330671253) (lf 8523833451) (lf 123708011454617)) (node (lf 1080961229026328720) (lf 105181121517887267174711324) (lf 3293443) (lf 1080961229026328720))) (node (node (lf 1243008891927830532) (lf 140200551866543) (lf 1892455) (lf 3440987)) (node (lf 8117414157133615939732) (lf 1925339) (lf 140203907735787) (lf 1736788)) (node (lf 58827831877675) (lf 972895731106496662) (lf 1711436586065690716) (lf 58827831877675)) (node (lf 12752044182) (lf 139103053652125) (lf 3293455) (lf 12752044182)))) (node (node (node (lf 24740957921293) (lf 68723839311931) (lf 140202699612319) (lf 3522861)) (node (lf 1253401) (lf 9445602264933595545776) (lf 16846266603) (lf 3359091)) (node (lf 14966579351) (lf 62128917192781) (lf 1085498367919390896) (lf 125357211287616)) (node (lf 8707709976289488486540) (lf 6107586587) (lf 141304358887647) (lf 8707709976289488486540))) (node (node (lf 1187857) (lf 139100906021021) (lf 141302345474265) (lf 3408193)) (node (lf 7969822186296669536392) (lf 1630279) (lf 132507057873125) (lf 3539325)) (node (lf 88521357631641) (lf 14698586323) (lf 16779067602) (lf 88521357631641)) (node (lf 35737416622125) (lf 68725718605853) (lf 141304224686273) (lf 35737416622125))) (node (node (lf 14027071633) (lf 69823216705567) (lf 1876069) (lf 3178833)) (node (lf 1286173) (lf 119310502125765) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 8265006124671624741008) (lf 990909030104334484) (lf 8255135803) (lf 8265006124671624741008)) (node (lf 12684927125) (lf 139103053766869) (lf 3514795) (lf 12684927125))) (node (node (lf 1286293) (lf 9371810785588751483038) (lf 130857387704486) (lf 3211615)) (node (lf 4228128799) (lf 7315529805) (lf 140203907735727) (lf 1884262)) (node (lf 102266259734699) (lf 119311441764553) (lf 1711436585126035516) (lf 102266259734699)) (node (lf 1581241) (lf 1826911) (lf 3162391) (lf 1581241))))) (node (node (node (node (lf 872488965) (lf 94905178124558541550665770) (lf 69825498701855) (lf 3408153)) (node (lf 1237015) (lf 35738222010401) (lf 6913040457) (lf 3408225)) (node (lf 4228112407) (lf 14027432133) (lf 1144045712696983726) (lf 105564659515436)) (node (lf 33538393350181) (lf 123709622493385) (lf 1153060609606910140) (lf 33538393350181))) (node (node (lf 112710479126669) (lf 68723839311917) (lf 53332690051153) (lf 3277113)) (node (lf 10330320810210796666888) (lf 46734412161093) (lf 9224444023324234498218) (lf 3424633)) (node (lf 35736342749213) (lf 12396716465226405969936) (lf 974947) (lf 131954818023496)) (node (lf 11879702699) (lf 14832853147) (lf 1153061709118554302) (lf 11879702699))) (node (node (lf 5435957257) (lf 12684992669) (lf 9445746397716005191840) (lf 3178821)) (node (lf 50031738724379) (lf 15436677319) (lf 139104127639725) (lf 3506559)) (node (lf 123708011454623) (lf 1744981) (lf 8523800663) (lf 123708011454623)) (node (lf 11216124826914795126800) (lf 68725987057693) (lf 1157563658807279808) (lf 11216124826914795126800))) (node (node (lf 1269911) (lf 12953575599) (lf 130307497681061) (lf 3424597)) (node (lf 103914654638235) (lf 7969930299079227113608) (lf 69826572574767) (lf 131951865233436)) (node (lf 15302230181) (lf 12618104419007622332438) (lf 17114816747) (lf 15302230181)) (node (lf 12617810068) (lf 123709890928797) (lf 3178765) (lf 12617810068)))) (node (node (node (lf 4630618117) (lf 855787295844155546) (lf 123710025195735) (lf 3277083)) (node (lf 1253527) (lf 11806208975238511067168) (lf 827465) (lf 3539297)) (node (lf 10805829783) (lf 15906480325) (lf 62129856716849) (lf 138550008840236)) (node (lf 90673421238059478307651596) (lf 1008925627905638600) (lf 2089087) (lf 90673421238059478307651596))) (node (node (lf 112161729937549) (lf 12953559227) (lf 1585320401323032608) (lf 3195197)) (node (lf 119307280507029) (lf 117111747322053) (lf 68726792478765) (lf 3187075)) (node (lf 53328528777241) (lf 123709085524113) (lf 1007667) (lf 126458199326806)) (node (lf 11745452199) (lf 16846119067) (lf 141304359002353) (lf 11745452199))) (node (node (lf 82209907429036952849055752) (lf 1564735) (lf 1859683) (lf 3260743)) (node (lf 120407194837147) (lf 4899528773) (lf 139104396091597) (lf 109961363914776)) (node (lf 123705863938193) (lf 1531270608053633044) (lf 8389615723) (lf 123705863938193)) (node (lf 132503030833297) (lf 68725718491165) (lf 3252619) (lf 132503030833297))) (node (node (lf 46731190542357) (lf 140200686117023) (lf 129757741858980) (lf 3424599)) (node (lf 121508719763613) (lf 181426532859980) (lf 13503521126143666995246) (lf 1523770)) (node (lf 1400875) (lf 119311441649815) (lf 16846119099) (lf 1400875)) (node (lf 12752191654) (lf 139103053717709) (lf 3211535) (lf 12752191654)))) (node (node (node (lf 110511187435657) (lf 1548349) (lf 123710025162911) (lf 3277089)) (node (lf 1302679) (lf 141300197744801) (lf 109412288176133265261609002) (lf 3391851)) (node (lf 12819095707) (lf 8707854109071898083468) (lf 132507192107185) (lf 131953878499386)) (node (lf 130304812884133) (lf 1794139) (lf 14093884496544365527102) (lf 130304812884133))) (node (node (lf 1433745) (lf 16980091067) (lf 123710025212065) (lf 3277119)) (node (lf 119309428072601) (lf 116561924391109) (lf 68726792429645) (lf 3416479)) (node (lf 53330676293657) (lf 5839167571) (lf 2056419) (lf 131956697071716)) (node (lf 16040452263) (lf 68725987057755) (lf 141304358904001) (lf 16040452263))) (node (node (lf 11879456905) (lf 69823350956079) (lf 15772459235) (lf 3244363)) (node (lf 120409073901723) (lf 4899512329) (lf 139104127590573) (lf 138548666662936)) (node (lf 123708011454609) (lf 990910679573217476) (lf 8523833435) (lf 123708011454609)) (node (lf 3959840803) (lf 123709890978005) (lf 3350935) (lf 3959840803))) (node (node (lf 10537345173) (lf 140200551866527) (lf 127008828350631) (lf 3490139)) (node (lf 8117414157133615939724) (lf 15705260236) (lf 132507192090799) (lf 1753174)) (node (lf 102816082665643) (lf 999917878962077846) (lf 1711436586065690684) (lf 102816082665643)) (node (lf 1515577) (lf 8265136760400524181660) (lf 3326223) (lf 1515577)))) (node (node (node (lf 24740957888517) (lf 33539064438813) (lf 1008928926708973726) (lf 3178801)) (node (lf 18143619768341) (lf 9445602264933595545760) (lf 15906726059) (lf 3424627)) (node (lf 14966841503) (lf 53331750395921) (lf 9445818464107209818288) (lf 126456722931776)) (node (lf 4228259887) (lf 104576584825608357357961242) (lf 140204578824415) (lf 4228259887))) (node (node (lf 1140957193) (lf 12953559213) (lf 123709622460577) (lf 3440961)) (node (lf 7969822190145161576584) (lf 179227241021511) (lf 139104396091627) (lf 3359103)) (node (lf 106113677910173) (lf 1745107) (lf 1040503) (lf 106113677910173)) (node (lf 62126769446959) (lf 53332555767885) (lf 141304224555201) (lf 62126769446959))) (node (node (lf 14027202705) (lf 11732696719070832476190) (lf 6778806341) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 119310502125705) (lf 9298226494919463764140) (lf 116558702215196)) (node (lf 8265006124671490523280) (lf 990910679573102740) (lf 17114833147) (lf 8265006124671490523280)) (node (lf 103366442385556) (lf 121510733455517) (lf 3547567) (lf 103366442385556))) (node (node (lf 1745045) (lf 1581121) (lf 127008761233574) (lf 3244383)) (node (lf 6375612447) (lf 6241755205) (lf 140203773485287) (lf 1966192)) (node (lf 128654538801323) (lf 119311441764505) (lf 141304224768237) (lf 128654538801323)) (node (lf 1515673) (lf 53332690034775) (lf 3211543) (lf 1515673))))) (node (node (node (node (lf 1409359877) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3424537)) (node (lf 47830836387863) (lf 11806208975238779568176) (lf 925799) (lf 3440993)) (node (lf 6375596055) (lf 14832771277) (lf 1974385) (lf 109962706092076)) (node (lf 59926672416805) (lf 123709622493337) (lf 1153060609606779068) (lf 59926672416805))) (node (node (lf 112711552966797) (lf 68723839311901) (lf 1585320401457348688) (lf 3309881)) (node (lf 10330428900450345598996) (lf 55531042054213) (lf 1941613) (lf 3449251)) (node (lf 35736342749209) (lf 132505178579145) (lf 974931) (lf 138551887888456)) (node (lf 11879702695) (lf 14967070931) (lf 1153061709118423230) (lf 11879702695))) (node (node (lf 3288604689) (lf 16980091053) (lf 9445746397716005126304) (lf 3227973)) (node (lf 1270064576834289691) (lf 15436792007) (lf 139104396091621) (lf 85772107743256)) (node (lf 88521223381137) (lf 51132995510293) (lf 25233899576) (lf 88521223381137)) (node (lf 132503030849709) (lf 68725718556749) (lf 3187075) (lf 132503030849709))) (node (node (lf 1728667) (lf 12953575583) (lf 125909316706469) (lf 3490133)) (node (lf 121506840682651) (lf 936859236700815496) (lf 69826438324327) (lf 138548935098396)) (node (lf 161635054764071) (lf 12618104422856248573974) (lf 17114816731) (lf 161635054764071)) (node (lf 12819308695) (lf 139103322218701) (lf 3195149) (lf 12819308695)))) (node (node (node (lf 4630683653) (lf 1126004373065261226) (lf 140202833862875) (lf 3440925)) (node (lf 14429659287) (lf 11806208974138999439392) (lf 925769) (lf 3391845)) (node (lf 12819112095) (lf 13758931085) (lf 7584194609) (lf 105565599039546)) (node (lf 90673421238057828838834188) (lf 977398781112287384) (lf 14093884496544902529118) (lf 90673421238057828838834188))) (node (node (lf 253969) (lf 139101174472891) (lf 123710025212121) (lf 3244349)) (node (lf 119307817394327) (lf 125907840344261) (lf 68727060930661) (lf 3219847)) (node (lf 35736342732817) (lf 132505178546321) (lf 811091) (lf 131955757547606)) (node (lf 12819226795) (lf 9224371956933029675162) (lf 141304359002337) (lf 12819226795))) (node (node (lf 10805715085) (lf 35738356244527) (lf 7181475939) (lf 3490121)) (node (lf 12550643867) (lf 5436416071) (lf 139104396091565) (lf 116558433779736)) (node (lf 106113677861009) (lf 1531274456545656852) (lf 8389615707) (lf 106113677861009)) (node (lf 132504104607889) (lf 105180088500219139439820828) (lf 3260675) (lf 132504104607889))) (node (node (lf 46730922074117) (lf 12819325103) (lf 125909249589412) (lf 3490135)) (node (lf 121508719730837) (lf 1794253) (lf 13503584177088541540398) (lf 1572928)) (node (lf 32438613270563) (lf 999917878962176198) (lf 2072701) (lf 32438613270563)) (node (lf 12752191638) (lf 121510330736797) (lf 3244303) (lf 12752191638)))) (node (node (node (lf 10201727113) (lf 35738222026797) (lf 140202833862815) (lf 3424547)) (node (lf 1761431) (lf 141300197695649) (lf 16040960235) (lf 3211631)) (node (lf 14966579355) (lf 1712209) (lf 1153054011731837136) (lf 138550948364346)) (node (lf 130303739076749) (lf 6376104027) (lf 14093884494345342271550) (lf 130303739076749))) (node (node (lf 1433759) (lf 103916399599773) (lf 123710025179297) (lf 3350935)) (node (lf 6789122479188201341064) (lf 125358017413317) (lf 68726792429613) (lf 3441021)) (node (lf 53330676293649) (lf 6107603027) (lf 2056403) (lf 138553766936676)) (node (lf 16040583343) (lf 68725718605909) (lf 141304358772929) (lf 16040583343))) (node (node (lf 14026940553) (lf 69823350956063) (lf 15772475619) (lf 3260747)) (node (lf 14698373275) (lf 5436416009) (lf 130307497500845) (lf 1277980)) (node (lf 7084274890716363292816) (lf 990910679573217428) (lf 8523833403) (lf 7084274890716363292816)) (node (lf 12685090981) (lf 139103322218715) (lf 3416479) (lf 12685090981))) (node (node (lf 1253525) (lf 17114325167) (lf 131407143297191) (lf 3178845)) (node (lf 8117414155484147122316) (lf 5436448837) (lf 140203907735783) (lf 1835104)) (node (lf 129205167038635) (lf 999917328870719638) (lf 1711436586065559612) (lf 129205167038635)) (node (lf 4362543129) (lf 9298167940976811278492) (lf 3440913) (lf 4362543129)))) (node (node (node (lf 9887797112474236461060) (lf 68723570860077) (lf 1144037465621479582) (lf 3260721)) (node (lf 31337759301653) (lf 9445602264933327044768) (lf 16040943843) (lf 3252619)) (node (lf 8191210140627843104918) (lf 62128917192777) (lf 1153054011731607728) (lf 138551351017536)) (node (lf 7449485359) (lf 14967087323) (lf 140204578693311) (lf 7449485359))) (node (node (lf 5435957261) (lf 12953559197) (lf 141302345441441) (lf 3506497)) (node (lf 7969822190145161560200) (lf 179227241136199) (lf 132507057873069) (lf 3383707)) (node (lf 123705863954589) (lf 14698602707) (lf 974951) (lf 123705863954589)) (node (lf 35737416605713) (lf 68725987057749) (lf 141303419248833) (lf 35737416605713))) (node (node (lf 1237141) (lf 12953575611) (lf 7315693637) (lf 3260753)) (node (lf 85837127663781805736280076) (lf 119311039013061) (lf 1957999) (lf 117658213859356)) (node (lf 87650737709102135901454371) (lf 1761367) (lf 16980599019) (lf 87650737709102135901454371)) (node (lf 12617973924) (lf 139103053766813) (lf 3178761) (lf 12617973924))) (node (node (lf 10537345173) (lf 35738356260921) (lf 130857387475110) (lf 3277151)) (node (lf 2080595991) (lf 7315497029) (lf 140203773452463) (lf 2064508)) (node (lf 128655344124075) (lf 123709622509769) (lf 141304224653533) (lf 128655344124075)) (node (lf 12953526425) (lf 69825498701915) (lf 3227927) (lf 12953526425))))) (node (node (node (node (lf 4630585349) (lf 94905178115550791936065562) (lf 12913153249393756520478) (lf 3490073)) (node (lf 152834129723415) (lf 11806208975238779568160) (lf 843849) (lf 3490145)) (node (lf 6375858207) (lf 15906513101) (lf 62129856946225) (lf 125355869110316)) (node (lf 90673421238059478307651620) (lf 119311307448473) (lf 1139548160517701820) (lf 90673421238059478307651620))) (node (node (lf 94568470151309) (lf 68723570745373) (lf 1585320401457348640) (lf 3326265)) (node (lf 10330428900450345598984) (lf 55531042086981) (lf 68727060930667) (lf 3506553)) (node (lf 53330676293663) (lf 132506252353741) (lf 974899) (lf 125358553464916)) (node (lf 12819243183) (lf 16846151899) (lf 1153061708313116862) (lf 12819243183))) (node (node (lf 5436088337) (lf 16980091037) (lf 9445746397715736690848) (lf 3342661)) (node (lf 10671595675) (lf 1646665) (lf 132507057823949) (lf 1245208)) (node (lf 123705863938201) (lf 1531274456545771588) (lf 2056315) (lf 123705863938201)) (node (lf 132504104607919) (lf 51132995575837) (lf 3195139) (lf 132504104607919))) (node (node (lf 115459056910484) (lf 17114341567) (lf 130307497435301) (lf 3359063)) (node (lf 121506572230797) (lf 972891882211819656) (lf 69826438324271) (lf 139648446742556)) (node (lf 15503581351) (lf 119311441748167) (lf 17114816699) (lf 15503581351)) (node (lf 12416508055) (lf 123709890863261) (lf 3260685) (lf 12416508055)))) (node (node (node (lf 40133852274697) (lf 1126004373065261210) (lf 123710025195679) (lf 3522845)) (node (lf 10671562903) (lf 106115691421873) (lf 1925227) (lf 3424613)) (node (lf 14966595743) (lf 15906611405) (lf 7583965233) (lf 109963645616186)) (node (lf 103915728511147) (lf 1008925627905540248) (lf 14093884496544902529086) (lf 103915728511147))) (node (node (lf 148437157003280) (lf 12685107373) (lf 123710025212113) (lf 3277117)) (node (lf 101715631349909) (lf 125908377215173) (lf 68727060930637) (lf 3375485)) (node (lf 53330676293661) (lf 132506252353681) (lf 679987) (lf 138552827412566)) (node (lf 16040452267) (lf 1810525) (lf 141304359002305) (lf 16040452267))) (node (node (lf 11879456909) (lf 35738356244511) (lf 6778806307) (lf 3162443)) (node (lf 14698127515) (lf 5436416069) (lf 132507057627309) (lf 125354526933016)) (node (lf 123705863905425) (lf 119311307415701) (lf 8389615675) (lf 123705863905425)) (node (lf 864788446912544912) (lf 105181121531399715726917660) (lf 3285391) (lf 864788446912544912))) (node (node (lf 46731190509573) (lf 17114325179) (lf 1062975421309026468) (lf 3359067)) (node (lf 6936696433977169445004) (lf 1925325) (lf 132507192090855) (lf 1638472)) (node (lf 58826892337187) (lf 999917878962176150) (lf 68726792364093) (lf 58826892337187)) (node (lf 12349390998) (lf 139103053717661) (lf 3260687) (lf 12349390998)))) (node (node (node (lf 13422952585) (lf 35738222026781) (lf 140202699612375) (lf 3326247)) (node (lf 14429708439) (lf 7121298999747529801888) (lf 15906726115) (lf 3285391)) (node (lf 12819095703) (lf 53331750395977) (lf 1153054011731837104) (lf 109964048269376)) (node (lf 8707655931444491223180) (lf 6376087579) (lf 141304358985919) (lf 8707655931444491223180))) (node (node (lf 11678236816) (lf 139100906021037) (lf 141302345490593) (lf 3375425)) (node (lf 7969822190145161576596) (lf 125358554316997) (lf 68726792233005) (lf 3506557)) (node (lf 87046200935750735069642768) (lf 14430150867) (lf 1859795) (lf 138553901154406)) (node (lf 1450033) (lf 51133398294557) (lf 141304224686305) (lf 1450033))) (node (node (lf 11879587985) (lf 69823216705583) (lf 128658297356515) (lf 3342667)) (node (lf 981886983952629915) (lf 12101424440460528091144) (lf 139104127393965) (lf 94568469331996)) (node (lf 8265006124671624773784) (lf 972894631594852500) (lf 8255266875) (lf 8265006124671624773784)) (node (lf 12416491669) (lf 123709890977949) (lf 3449251) (lf 12416491669))) (node (node (lf 14295441557) (lf 17114325151) (lf 130857387704518) (lf 3277149)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 132507192058031) (lf 1867876)) (node (lf 129205167055019) (lf 123709622509781) (lf 14020088513050138345532) (lf 129205167055019)) (node (lf 171528109367320) (lf 9298154428528259072156) (lf 3277077) (lf 171528109367320)))) (node (node (node (lf 9887797121271134789636) (lf 68723570860061) (lf 1144036915530088606) (lf 3309873)) (node (lf 31338296188951) (lf 9445602263833815416992) (lf 16040943787) (lf 3375481)) (node (lf 1318945) (lf 53331750363153) (lf 1153054011597390000) (lf 117661166649416)) (node (lf 7449468971) (lf 14832853203) (lf 140203773386943) (lf 7449468971))) (node (node (lf 2214731785) (lf 16980123837) (lf 9445746397716005191888) (lf 3522881)) (node (lf 1269787) (lf 127008023060679) (lf 139104127639781) (lf 3408255)) (node (lf 106113677910169) (lf 1761491) (lf 974935) (lf 106113677910169)) (node (lf 62126769446957) (lf 53332555767837) (lf 1157564759124213952) (lf 62126769446957))) (node (node (lf 1269909) (lf 106115691405487) (lf 13134568224772871192612) (lf 3342673)) (node (lf 85837127663780156267462668) (lf 119310502109321) (lf 69826572574827) (lf 123155772080156)) (node (lf 1351717) (lf 12618104422856248672326) (lf 16980599003) (lf 1351717)) (node (lf 12617973908) (lf 123709890928845) (lf 3227913) (lf 12617973908))) (node (node (lf 14295441557) (lf 35738356260913) (lf 7584145509) (lf 3318163)) (node (lf 4228112411) (lf 5167947789) (lf 1080995317913796782) (lf 2080894)) (node (lf 1417261) (lf 123709622509721) (lf 141304224522429) (lf 1417261)) (node (lf 12953526425) (lf 69825498701911) (lf 3277079) (lf 12953526425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbca39cc2af06a5 0xda39dc3dd07e2 0x186a39ec14b027a 0x1a8230dc5e90d56) (w 0x1d06358873f8d66 0x160a3a1c54f0ae5 0x1a743294745847e 0x1d1e00082eb0b92)) (q (w 0x1d261ea83e505e5 0x18fa3a5c6b30cc1 0x172c2e4463f8bb6 0x1a9431d45c98002) (w 0x1d3614385cb8d46 0x1d3e0b4805d03dd 0x7ba3a8c4570a71 0x1d560fd87538116))) (q (q (w 0x1ac23abc32f0889 0x1d6e31c87598d66 0x1d7609982870aea 0x19923afc17d0331) (w 0x58423545d98bb2 0xa841a547618992 0x1d961e184268ec7 0x17ce01785d30be5)) (q (w 0x78a3b3c23103c5 0x1aac2ee47698102 0x177601780110bd2 0xda34cc6990a61) (w 0xf242ba476b829e 0x1dbe19d83548edb 0x1acc301477180ee 0xf9c1eb82f28ee7)))) (q (q (q (w 0x1dde35e86368eeb 0xbca3bcc3390a71 0x1a94335477b89a2 0x16323bfc6c10efb) (w 0xcec29c478187f2 0x1e161ff84268f07 0x14e23c3c6a50d45 0x1af435d47898ac2)) (q (w 0xefc09784268f17 0x1e3e04581ec8f1b 0x1ddc35d47918496 0x1dde0b081dc8d77) (w 0x77a3c9c4650a71 0xcdc1b8479580f6 0x1ac435986828f2f 0x1a1a3cdc4270f33))) (q (q (w 0x109c31e86878d12 0x1e7e3ad828c8f3b 0x16123d0c55b0b05 0xf8c1aa47a387de) (w 0x17ac35686508f4b 0x1a023d3c02f05d6 0x18429c47a98f16 0x1eb603a81e08f57)) (q (w 0x5a22fcc6ab0bf1 0x1ebe0f781ed0362 0x1bb23d8c4bf0ef5 0x54437a47b383fe) (w 0x1a3a3dac6ed02a3 0xcec033468f8d4a 0x1ee63a586a08f6f 0x160a3ddc23b03b9))))) (q (q (q (q (w 0x1d40ef47bd89a6 0x1f061df834c8f7f 0x1a123e1c3330695 0x13342c145d78bae) (w 0x1a36359868c8f8b 0xda307c5db0c1d 0x69e0d387c7821a 0xda3e4c6890d6d)) (q (w 0x14a42ba426184c2 0x1f362a785748f97 0x15ca3e7c33b06ad 0xa323e8c549096a) (w 0xafc1b847d38b96 0x192e34b864a8fab 0x16023ebc4f50b45 0xc242c047d98ab6))) (q (q (w 0x9dc0f647db8616 0x1be415f86f28fbb 0x11aa3efc53d0a7e 0x11a23f0c16109a6) (w 0x6b401b47e388a2 0x9a413580368fcb 0x1fa629f85448fcf 0x1fae19483890891)) (q (w 0x15743f6c55f05e5 0x1fc613781ec8fdf 0x1f923f9c2390b09 0x1f961078211021a) (w 0x9823fac3ff0b21 0x174c32b426184be 0xdba2e9c60105d6 0x10442d246018a6a)))) (q (q (q (w 0x15123fcc5ad0fef 0x19841a547d38fa6 0x1f4c31c85250baa 0x85438a45d5851a) (w 0x1ff632882ea8ff7 0x1e823ffc2bf06e9 0xabc23447a18b5e 0x200e198836e9003)) (q (w 0x77a3e2c5b70f89 0x1a94331480583f6 0x1642403c6b50cc7 0x80a404c5270a56) (w 0x14842c9480b8aaa 0xccc1b045938b2a 0x10401f828a8b2b 0x55c018815a901b))) (q (q (w 0x12ec26587ec82af 0x1fb62c4858502b7 0x1f52407c5490ae5 0xbaa408c3370122) (w 0xbca2e2c5c50c9e 0xcb401b464f8996 0x7340e380369027 0x205e11f8584902b)) (q (w 0x11a23ebc55b0fad 0xa1a40cc4b908a6 0x23c01b481b823e 0x13bc22a8476903b) (w 0x208629d8544903f 0x13c4411c4bb0a29 0x1144157846c904b 0x1e8611f87a0904f)))))) (q (q (q (q (q (w 0xd62414c33906b1 0xac41a9482b80f6 0x20be02b8036905b 0x18ca3a0c7410ae5) (w 0xbc12d85ef0d2e 0x199e35e86669063 0x15ca414c3d91051 0x1fba419c1330f3e)) (q (w 0x20d63f685830612 0x20de22882bf08f5 0x1daa41cc09103dd 0x1d242c0476b8282) (w 0x5f23a4c53308a6 0xde41a9417d8356 0x195241dc5350556 0x19dc2e7c2eb0b9e))) (q (q (w 0xab615684688cab 0x7b241ec2a10699 0xa943e1483f8122 0x210e09980a49083) (w 0xa1a3b9c7730cc1 0x194c17548458252 0x211e10b88448ca7 0x2d218ec31d0855)) (q (w 0x156c37f48498116 0x21360b081e29097 0x772427c1ff0f7d 0x6c40f6485183f2) (w 0x1d3e02e874f03de 0x17a2046c08d00cd 0xc8c01786590d56 0x2156125883e90a7)))) (q (q (q (w 0xd6242bc07903bd 0x2c629a83530162 0x3ce079805f01ed 0xba42cc07f03bd) (w 0x176c30445eb8bd6 0x182603d83548bb7 0x181a302c6a50c09 0x4ac21546078f92)) (q (w 0x186e30d802e90b7 0x15dc42ec8070691 0x217e29483488aef 0x1d0a430c3bd0691) (w 0x201c2ba48638432 0x8642ba486590c2 0x1ac439f854490cf 0x7b40d887c68d63))) (q (q (w 0xde41aa473f83de 0x8bc0f147c7866e 0x195e32b82ea90d3 0x15d2435c051002d) (w 0x21be2a7886d8786 0xd641ad8337071d 0x109c2eb866a90e3 0x19ae27a84768baf)) (q (w 0x168a439c7b9068d 0x1a742ef487584de 0x191634e86448bbf 0x15c243bc5490b21) (w 0x33407848798d6a 0x127e24f817a90f7 0x15d243ec4510cd5 0x152429d887f8d62))))) (q (q (q (q (w 0x220e19983629103 0x22162ba8529068d 0x1a9435986b50cc2 0x15e2330c6a30d42) (w 0x15e2332c6650f92 0x199c34f46a38d62 0x221e04880ba8f93 0x222613a8277006d)) (q (w 0x222e37784870df1 0xda3bac7750da9 0x1e02446c26504c6 0xc14170478189ba) (w 0xe741b6488f8612 0x12541794891873e 0x147428f830f1127 0x225e1998348912b))) (q (q (w 0x21ce19988730a89 0x10441be86010b49 0x13c425e851a8c03 0x226e06c83f69133) (w 0x3ba44ec4f50a39 0xe8c107489f8042 0x1a5c2f748a18742 0x228e15f83728bdf)) (q (w 0x168a452c5490ae9 0x1aac30848a789f6 0xb241af46118bd2 0x184401742c9884a) (w 0xc14187851a8c23 0x22a627885a2860b 0x22ae2b481750419 0x21742ba48ad846a)))) (q (q (q (w 0xc3c1888198915f 0xe841ce85a49163 0x25e04b81ec9167 0x184e30e86970c25) (w 0x11061c483290881 0x13ac32886ad0d29 0xa841a342eb85d6 0x18762b4820c89d7)) (q (w 0x7160e581c5006d 0x10fa0e5c6bd0d31 0x1946208832906fa 0x15c234cc09503d9) (w 0x152429d88b58d62 0x69e02b81a6916f 0x22d2314c6bd0c51 0x171c00048b5877a))) (q (q (w 0x22e62b385a88b8f 0x11da2f7c5ef005d 0x217c2ba48bb857e 0x127e0d7849e917b) (w 0x1bba45cc26f1171 0x16ac41248bf8916 0x17362e68000904b 0xba000c5d10001)) (q (w 0x17a401745d18bda 0xbe2f8802e8bd3 0x572025c5f50095 0x19cc1cd415d8c2a) (w 0x17c6337839a8bdb 0x124a1cdc6710735 0x1a4424945f58d26 0x14c634d85308927))))))) (q (q (q (q (q (q (w 0x124a2f8c6bd0be1 0x1a2432644938d7a 0x1936344866c8c2b 0x17d22f6c6890bd9) (w 0x1a940ae45f58d66 0x14c6352853082bb 0x17a230cc6410c31 0x1ab42f245e98d56)) (q (w 0x18ae356862a8bcb 0x1ff22e3c6ad0b8d 0x1a7432446418d5a 0x17f634e85fc8c93) (w 0x19722f3c6970bcd 0x1a5c2e6465d8d2e 0x633f80008b9b 0x1782017c67f005d))) (q (q (w 0x18d430b45e18c6a 0x189e31a86268c2f 0x1bea318c6350c61 0x72a256c6f7095a) (w 0xc2c1ac41cb889a 0x1dc0464635861e 0x236229853880ef 0x128a336c56b0759)) (q (w 0x1e9a337c4fb08aa 0x19ce0dd8671894e 0x11da33fc53506a9 0xc40e844fb89f6) (w 0x85c110870083a3 0x11ac18582b28d13 0x85436c469188da 0x109a349c6890dae)))) (q (q (q (w 0xbca34bc68107f2 0x15742af869b89ae 0x1e9a34ec5850b12 0x14dc23b46a58632) (w 0xdc61b983710b32 0x1e9a1b9c64f0e11 0x16222ccc3fd0806 0x1ab612086ab899a)) (q (w 0x1ace2a084e10b1d 0x14e235ec5430fe9 0x11c40b447f5867e 0xc7c18b85988ffb) (w 0xec41dd86568b33 0x11ec0d985009183 0x84c0ef48c388ee 0x231e228846a918b))) (q (q (w 0xd22464c5550d79 0x1d2c465c06b077e 0x1b7a467c639119b 0x1af2468c1330252) (w 0xdca469c55504a2 0x9542e843738d36 0x137423b469b84a6 0x235e04181f091ab)) (q (w 0x211a46cc2470b09 0x12fc2c348db84a2 0xfe41d648dd8aba 0x36c2138331017e) (w 0x237e03583bf1196 0xd22470c16303c5 0x292471c3350762 0x142c2c948e58106))))) (q (q (q (q (w 0x1e437248e78852 0x23ae132881491d3 0x77c476c0790da9 0x6542ae858691df) (w 0x9406781e305e6 0x23c612380f101ee 0x155412b84e30b1d 0x17bc2ff808891e7)) (q (w 0x3e407d859091eb 0xec41fe85f081f3 0xe541a440fb866a 0x41405245f1866a) (w 0x19e42034105824a 0x23de26985868cf3 0x23e6092824f050d 0x215a47dc5f1080d))) (q (q (w 0xbec1e748fd83f2 0x101c19987c30692 0x17a42f786750cfa 0x19dc1e744078be2) (w 0xbec1a543cf8b9e 0x134c39942fb8692 0xbdc17a834c8ceb 0x16b42d5873091ff)) (q (w 0x240e0fc81de9203 0x29a482c15f03c5 0xec421349078112 0x242e0ce858e9213) (w 0xa1a1e7c2fb079d 0x2332486c217025e 0xa343e986390a4a 0x131438348cd8252)))) (q (q (q (w 0x14fc2ca490f8e12 0x19d626686749223 0x1112489c64f0e65 0x1dec4894915864e) (w 0x245e26285809227 0xa1a48cc84b0b09 0x1e40f1491b8266 0x99c0f6491d82c2)) (q (w 0x7e413381ea923f 0x248e01283129243 0x249612781250515 0xa6a493c5cb1041) (w 0x7e4475c29f11d6 0x24ae13385a69253 0x854374807911e1 0x10342d2492d8daa))) (q (q (w 0x211c46f824b0dea 0x12ec36a82f30252 0x160410982470996 0x237e37f884b0b0a) (w 0x236c36a82470fd9 0x56c2c447ed91be 0x237e11f881702b7 0x14e23f6c7ed0dda)) (q (w 0x14fc379892f867a 0x1ba40df82150fa6 0x161c26884d305e6 0x6fc46644d391ba) (w 0x91412386e90daa 0x1bd409984d30426 0x114437f884b0b5a 0x1ba403488f089a7)))))) (q (q (q (q (q (w 0xa140988215080e 0x142436a828b124a 0x23cc2c8858f108e 0x10843c5863f0e96) (w 0x170434f86a90d42 0x14ec2aa82511042 0x1be413d84d30b16 0x1bec24486f7090a)) (q (w 0x6fc37444d38dfa 0x236c496828691e3 0x94441086a90c7e 0x16ac37a86ff0266) (w 0x134e37e84d30b6e 0xafc23b81670a01 0x7b2280c451106e 0x1654125808303f2))) (q (q (w 0x140437986bd07fe 0x1bfc2aa823f11ba 0x1be434f86670f16 0x12142a286ef0dee) (w 0x1bec29d848d0912 0x16ec2dc86ff0dea 0x1bf426986ed0b5e 0x1bcc1be844289a7)) (q (w 0x1f4c37a853f081a 0x1b541798129119a 0x160412384bf09a2 0x140637f884b0b0a) (w 0x94441085cb0509 0x14060df82150a02 0x162446e855f0ef5 0x1404376823f102e)))) (q (q (q (w 0x1be422887e10dd2 0x122424286ef0dee 0xccc4674501891a 0x92c37986f5050e) (w 0x16842d18417081a 0xbcc37c812909ea 0x132c25d84810daa 0x160437b8213048e)) (q (w 0x1bfc42589170b0a 0x1fb22d7c8df0dda 0x18fc307874b0d0e 0x208435486a10d4e) (w 0x134c28086fb0b5e 0x1bac37886c70dfa 0x15ec15682f289a7 0x114403085390abe))) (q (q (w 0x1bbc37b86f911ba 0x1bec2468489090a 0x140611f89030b72 0x122417984d10ded) (w 0x162437d855d0abe 0x8fc28088df102e 0x1bf426981f50dda 0x1a43b144d38d8e)) (q (w 0x15bc41e846e8a03 0x12bc2b8456f894a 0x19541e6457b878a 0x16be48e8708879b) (w 0x163a32ac1310519 0x5843dd44e789ce 0x1d8e099828c8e13 0x17223ddc3bd1101))))) (q (q (q (q (w 0x1682227c653089e 0xbaa3f6c4f10ac6 0x87c3b6483d833a 0x58446348cd8a9e) (w 0xef443f48c78992 0x1ad43318346919f 0x1d063a0854491e7 0x249635a86630699)) (q (w 0x12dc25583b50cad 0xf24440492d8be6 0x24ce29285449263 0x14e2061c0c301f5) (w 0xef43ae40fb8682 0x30409080da8ebb 0x58442b86d68243 0x72411d829e926b))) (q (q (w 0xf2449288cc926f 0xffc2c6492580d6 0x14d41b649398a86 0x1e7e3cf85789277) (w 0x7ba49ec53706ad 0x59c40e493f83f6 0x223440ec1eb03da 0x334107494183fa)) (q (w 0x25160d5817a9287 0x168a189c3250625 0x23324a3c1b10366 0x217603583c910ba) (w 0xa1a4a4c21303b9 0xe1c1ab494b824e 0xd642338586929b 0xd5418482b4929f)))) (q (q (q (w 0x160c1ea87b092a3 0x14cc23449538b0a 0x20d62628583106a 0x14e24aac55b0a71) (w 0x1dcc0524957866e 0x19a23b9c1290692 0x1d2c1a446698e96 0x1a7634e870092b3)) (q (w 0x256e2af83d90b09 0x147c28a81a90a05 0x2576296845e8353 0x14e2352c3210d49) (w 0x154c3d3495f88aa 0x94c0dd828a92c3 0x2596199835e92c7 0x11ea4b0c55112c1))) (q (q (w 0x1424145436b86d6 0x142613c81ec88f7 0x724b3c2130f7d 0x11a24b4c5e90bc6) (w 0x15442c7496b8566 0xada285c50b0d4a 0x88c14246a58612 0x25664ac868292db)) (q (w 0x15d23b2c12b0ec9 0xef4432479b8f36 0x137c3d348658666 0x152c2b944df89c6) (w 0x6ec33987a712df 0x129e253896e8ce7 0x240a4b7c1b30b4d 0x1e9a4b8c23b00f6)))))))) (q (q (q (q (q (q (q (w 0xa5a1fdc40107f6 0x15d214bc24b023e 0xbd43d349738a9a 0x25de121876892eb) (w 0x1e922e3c06d0b8d 0x1ea421349798102 0xef421347a98b22 0x1e924bec13312f7)) (q (w 0xafc1b847a58676 0xef43e5886086e3 0x15ca3e5c7590e96 0x1f724bfc54b0956) (w 0xc5428e47dd811e 0x32e06583ac9303 0xfe021803f0851 0x13d42d0811b0b45))) (q (q (w 0x10442d885a09307 0x22744c18812930b 0x4ee09d80369027 0x261e277845508f1) (w 0x262627784551175 0x261209dc1490275 0x132c2c3414989ea 0x16ac3eb498587e2)) (q (w 0x12408385d09317 0x26360cd842b084e 0x1f5c40a82691025 0x25ca3ebc55b1306) (w 0xdec3cb49738772 0x113422747978122 0x260e42f8570889f 0x24ba10dc21b0409)))) (q (q (q (w 0xb6c160492f8aca 0x26462a4886c931f 0x225a4c9c3c30f35 0xef42ba49958792) (w 0x10342b285a4932f 0x266e04981ec9333 0x28a4cec4950a05 0x266c01b499f8c0e)) (q (w 0x2564213499b911a 0x26860d6817a92b3 0x240a334c6690b29 0x27444b49a3847a) (w 0x1a0c333874b0b2a 0x2761de84270d02 0x21824d2c2230fa1 0x274050809f0cd2))) (q (q (w 0x8cc107409d8666 0x1e4370409f8ac2 0x1ac1e488ae8cd3 0xf2433283488dc3) (w 0x8c40ef466580d6 0x150c1ff809c90c3 0x4bc1df8958813b 0x94c274858e92b3)) (q (w 0x1e041b644e98a82 0x203a2a0c2bf1176 0x1740f647818962 0x10ac3cc85789177) (w 0xd5a3ccc12b0786 0x1d64442495192a2 0xf5c1d648858e96 0x21d62b38874934f))))) (q (q (q (q (w 0x267628f899d0a39 0x26a611a80cd01e9 0x26ae19f809506e9 0x25e4468097006d) (w 0x8424d6c4bf0b05 0xabc1ab49a19342 0x8460ba821086af 0x20d23b9c3c90ee5)) (q (w 0xc3401449af847e 0x13ee22a84fa8053 0x19ba356c5b90d59 0x19d4487466f8ac6) (w 0x243e26287e28ceb 0xab203bc33f00ed 0x114415649b1898e 0x237e2dc88de855b))) (q (q (w 0x21ba061c5590185 0x16ac3eb4559843e 0x19ce0e086728faf 0x17a432c84e10645) (w 0x174432482bb05ea 0x40c2138425008e 0xb2435e81a10b2a 0x198c1a386b70d0e)) (q (w 0x150c1ff835f0d6a 0x1e2c49c86670666 0xef42a485750d5e 0x158c2b282f2808f) (w 0x109629f88728593 0x1602270c06b0ee5 0x19b23b9c84b07b2 0x13bc251466d81a2)))) (q (q (q (w 0x3ba0bac175097a 0x251c0f8486f822a 0x1846308813690e7 0xbca4d9c1fd03d9) (w 0x1f443049b58972 0x26de19988ae90c3 0xcec30449b98792 0x187624d861c9377)) (q (w 0x26f62b580d1041d 0x260e3a587591305 0x832454c5631151 0x16320bbc25f02ee) (w 0x16220d0c5910342 0xef41a649bf8976 0x12e4278851a9383 0xdd616183749387))) (q (q (w 0x271628e83070a2d 0xd224e3c0250331 0xfa448c49c98662 0x97e12f820a9233) (w 0x15ca4c1c9830d41 0xc3c2c249cb8a42 0x11fc37c49cd8b06 0x151223fc6f70df6)) (q (w 0x274609989cf8e9a 0x274e0fa81290fa5 0x7c24eac1bd0f4d 0x1e1c2a249d782d2) (w 0x24ae2d9892a93b3 0x109a4edc33b06b1 0xa5e1ff86bd052e 0x17ca35ec0811345)))))) (q (q (q (q (q (w 0x2043b349dd826a 0x250c0f280668ecf 0x8cc0ef49df819a 0x1584119858293c3) (w 0x27964ec863a93c7 0x17c0f149e7850a 0x27a603e880480bf 0x7824f5c0751009)) (q (w 0x9f43d449ed83f6 0x1fc402427d8506 0x27be25281888507 0x15e24f8c4b10ae5) (w 0x27a24f9c4af0796 0x12bc2bc49f58486 0x13ae19984ea895f 0x27a24fbc2a105c9))) (q (q (w 0xbdc21449f9848e 0xe9c29c42f7884e 0x20dc0f388a293f7 0xdae1b581ee906f) (w 0x5d2451c33d0cd9 0xbca0bac4550ad2 0x148443648a19142 0x27f62b182f290db)) (q (w 0x83a4ffc1bf0ec5 0xb0c1b64a0180c6 0x281627c80369407 0x281e26583250a29) (w 0x14e2504c5ab122d 0xac41794a0b8ace 0xc1c18187e2941b 0x283e15087e2860f)))) (q (q (q (w 0x1c82107c239041d 0x1c8a390c48d0912 0x1c8639087330916 0x1612391c3eb05e5) (w 0xb641ac4a118b56 0x158c04642d986aa 0x14f429f872a9427 0x285608388308e57)) (q (w 0x20f2450c3e51141 0x4c01b483d8922 0x2076444881c942f 0x145a50cc5651419) (w 0x265a02dc51500b6 0x8dc2c149978a42 0x28760a280369437 0x5360a6813f006d))) (q (q (w 0x147a50fc5671285 0x158c4534a21839a 0x288e3ee8814914f 0x257a260c4c108dd) (w 0x51439f4a258aba 0x7c2513c0b3028b 0x234a136c16704da 0x1aee128890d0d76)) (q (w 0x16320a2c0ad0289 0xda0d0c1a105d6 0x11c3784a298072 0xc400b4a2b8de6) (w 0x23243bf8594945b 0x8943cd459587fe 0x4bc2a4877f8786 0x28b413c4a2f87fe))))) (q (q (q (q (w 0x5c05a4a2d90c2 0x243a086c031021a 0x152446742b38566 0x28c60938426919f) (w 0x16142c384cd0b81 0xace18482b29467 0x25922e5c5cb1219 0x9544a5496587fe)) (q (w 0x2b60568a269297 0x7ec0f68a2d0169 0x7ec0a2808b00fa 0x2442513c75502ce) (w 0x26c41794a2d8106 0x12541a088c3146b 0x11443f1806708ee 0xb6c16f811302c6))) (q (q (w 0x59c0f680b504f2 0x78443082430116 0x51403e8a2713d2 0x27aa089c75503f6) (w 0x1d408641458466 0x7ec0f6814504f2 0x514086827885b7 0x260216fc1fb03da)) (q (w 0xa2421584dd036e 0x1e2c31f86870b1e 0x1abc35c86b70df6 0x4bc1128575091a) (w 0x1bbc36a8549077e 0xb7c2df86fd0de2 0x2440f6824b00ea 0xdec08986f503f6)))) (q (q (q (w 0x24449f81670702 0xffc48842df8dfe 0x1bc41c382da8b7f 0x4bc2aa87a9077e) (w 0x1bcc36a86eb07fe 0x7b40b3824b028a 0x1bba0a2c1fb127e 0xe1c1b28429059a)) (q (w 0x1b0c378864d0d0e 0x234c09782510b2a 0x1bcc36a86eb07fe 0x20c05588050466) (w 0x4bc3bf4145828a 0x1bcc51786d4859b 0xb7c08981450dfa 0x27aa089c6f50dfe))) (q (q (w 0x44c37641458426 0x8340d581688227 0xf7407842db83e2 0xd962fe869a85bf) (w 0x1656066889f006d 0x161c2c284c50b81 0x21dc14084268c9b 0x1dfe2b08a1a8503)) (q (w 0x11e02383bd0501 0x1ca411289e90db5 0x7ec10988590426 0x1b6e09789928503) (w 0x7ec3d7c08b0f5d 0x1f242a241138226 0x4e450e47c99222 0x11e1ff80468273))))))) (q (q (q (q (q (q (w 0xd223f1c3fd1211 0x124214489f9006 0x2dc028873e9187 0x244604889098172) (w 0x1ebe0fd84710f5d 0x2da4c0c4810ded 0xabc3e749e98116 0x1bac35d86d49437)) (q (w 0x1bcc0fd89e113f2 0x264443086d4943b 0x234c02386eb0502 0x1a9c3c587590d0e) (w 0x1bf42a2869f0d42 0xa0637981fb143a 0xebc1df876f0de1 0x1554128812f0f52))) (q (q (w 0x27844fc86eb0daa 0x7ec48886f307fe 0x28ac1de827c943b 0x152437983ff0de2) (w 0x22941d7876e84fb 0x1bac46986bf0eb2 0x84c36d86d50462 0x1bf42a4827d03be)) (q (w 0x1bcc1ff8281143a 0x1d408981fb1222 0x9f603a89108227 0x40c1b0428183f6) (w 0x44e08986ec86c3 0x1bd236dc2251261 0x9144f541138226 0xdbc03489c89263)))) (q (q (q (w 0x1bfa4e4c0911222 0x6fc3e941138226 0x2876122884c93d7 0xb7a461c0451185) (w 0xbd41a342df81a2 0x17342fb8070944f 0x1736506835880e3 0x1f82093c12713b9)) (q (w 0xf6439145f788a2 0x2776021842a8fc3 0x28de09a81bd0515 0xbc285861f0385) (w 0x844179402f8092 0x12ec1b94211819a 0x137c4b0858e8a17 0x1c2c10c87008c3f))) (q (q (w 0x4bc11282868e17 0x1c6e240871a9473 0xa1a51dc4bb05e5 0x208251ec12f0442) (w 0x8e416f474d8e9a 0xa2c024842a85bf 0x6740174135826a 0x28c2017c28b0856)) (q (w 0x88c4674a318806 0x198c4ae8346919f 0x257635a868f8d1e 0x208251fc4cb1475) (w 0x15a42e64a418f0e 0x163a2e6c5350ad6 0x135c2c34a43805e 0x137c22685f4948b))))) (q (q (q (q (w 0x137a2fac9610f4e 0x100c4734a478806 0x239e4b1828b0c3e 0x243a30dc61b0385) (w 0x2752159c9170566 0x291c2c8490f92fe 0x15843f949d58b1e 0x291e26885868fe7)) (q (w 0x228a524c1130d8d 0x70447348a387ba 0x142ee48e78516 0x17f404480a7014a) (w 0x12341ff83210d36 0x1a1c2ed84270856 0x1aa431f89630d4e 0x95409981f51042))) (q (q (w 0x1c7c4638a028643 0x157c51a83910e0a 0x193446e85330a6a 0x17a42a884e68e0b) (w 0xc8c32d86590c82 0xbd417c868e89cf 0x8a431886568cb3 0x196e2aa85510aa6)) (q (w 0xbe518802f0b1e 0x228c247898505e5 0x1bac2cc868f8ac2 0x1bcc01782150372) (w 0x10ac1fc83ff062e 0xa2c06c856d084e 0xbac3268980805f 0x16440ce85470aa2)))) (q (q (q (w 0x151434f878b0b26 0x29a175c3bb075e 0xdbc30d8083101a 0x28cc2c78535033a) (w 0xa2c2b686e90cb6 0x1a3c3d3431783ea 0x193610a81b90dd6 0xffc3798317146e)) (q (w 0xeec17583f90806 0xb1c1c8802f075e 0x1d3428280d90226 0xa2c2ed869f0f16) (w 0x1a1c3f186a90c7e 0x4cc0fa85450d4e 0x131428c402f9492 0x163c22f84dd0dee))) (q (q (w 0xbe41a385290a5a 0x4d418a84e705ea 0x1f8c2828a310856 0x186a17cc28b036e) (w 0x193418bc65b1216 0xe4628280d90ada 0x14d424087ff0df1 0x29c51986f70106)) (q (w 0x28dc40686e90e0a 0x100c1ff86f30722 0xebc1dd82eb07f2 0x1f8c01786ef05f2) (w 0x1d2c34686870516 0x1a9c3c5863f0bb6 0x151434f86a90d42 0x4cc08981f50e9a)))))) (q (q (q (q (q (w 0x241a017c5051492 0x17442ee82eb8bfa 0x1b4294858f033a 0x139c17a88ff068e) (w 0x1aa435085db0e96 0x10ac51887e30a8a 0x4cc145842707fe 0x15b432d42f9826a)) (q (w 0x1294227845e8723 0x113e51985870e0e 0x290c2948a270cb5 0x1f8c34f878b0e9a) (w 0x1a843a586a90c7e 0x1a1c099842b1462 0x14b60fa85450d4e 0x228c24789130b05))) (q (q (w 0x1c4c2cc848b0ac2 0x8540dc872d05f2 0xfe41ff852d037e 0x3642b684270856) (w 0x1a1c34f878b0e9a 0x1aa431f828b0d4e 0xbe609981f50a8a 0x1c4a1b9c8e706e5)) (q (w 0x15741b981bf042a 0x23643f985890abe 0x1f8c17c83af0776 0x1e2c31f86870516) (w 0x151434f86a90d4e 0x170409981f50e9a 0x139a017ca49005e 0x1f0447f80a905a2)))) (q (q (q (w 0x28c4215813500d6 0x1aa42ed863f0a5a 0x1a7c3c586a10e96 0x151435386870fc6) (w 0x134a09ac13303ea 0xefc36b8a330ac2 0x55c2b68135075e 0x14145248113005e)) (q (w 0xbe411086d485f3 0x4cc0fa874d005e 0xc6447342f99492 0x1aa431f842b026a) (w 0x1a1c3f1869f0f16 0x4cc0fa85450d4e 0xeec47386e2826b 0x1b8a18cc7e3077e))) (q (q (w 0xc6409a8221037e 0x18fc343828b05f2 0x1a7c35486a70f16 0x15b40fa874d0a8a) (w 0xbe0178a490266 0x4d616889d509cd 0x8a43e983210c35 0x95412885ef0c5e)) (q (w 0x17ea168c13304a6 0x1f4c04482290c56 0xb440218049014e 0x1aa42ed825504a2) (w 0x1a1c21383ff0856 0xb4609985450d4e 0x2a4044804306c9 0xffc168806b014a))))) (q (q (q (q (w 0x176c34384270856 0x4cc2a286a90d4e 0xbc2b682d184aa 0xffc04442f99492) (w 0x16142b0869c8633 0x18bc11487d286cb 0xaea1b9c5ef0c36 0x224460896509ca)) (q (w 0x10c18f858d014e 0x1584227431f8846 0x3c211c7050dd6 0x10a402583f907fe) (w 0x1b41a2801f063e 0xd942e083b10226 0x18c41d783bb0722 0x179c31685fd0c92))) (q (q (w 0xefc2b682290c5e 0x2a418c803e801f 0x18b42fe800f014a 0x199c3c387d30452) (w 0x1aa42ed869f0f16 0x1a1c1b986a10d1a 0x170428285450d4e 0xbe41df83af06ca)) (q (w 0xbc128825504a6 0x3e2b68a490266 0x108c16b84870579 0xd1404485ff0c96) (w 0xffc05480a700da 0x124461804107f2 0x18543438373001e 0x1a8435385db0d1a)))) (q (q (q (w 0x15b408985450d52 0x2924099825304aa 0x14141d883bb077e 0xbe41d783650b82) (w 0x1772007c02f04a2 0x210c053806d05aa 0x95434d85fd0112 0x10ac35485db04a6)) (q (w 0x1a9c343842707fe 0x146200fc1330a8a 0x170424f817b0346 0x1bac2b08583041a) (w 0x123c0b78189094a 0x2242fd86410b8e 0x10c01e80a9014e 0xc5400f831b037a))) (q (q (w 0x1f8c213842b07fe 0x1a9c2ed86190d0e 0x94412585450d52 0xbc0bf813304aa) (w 0x27ba00fc00f1492 0x1584106858702d6 0x7401fc6eb007b 0xebc128824b00da)) (q (w 0x95412985e90bc6 0xe00189688097 0x92c02580a9007e 0xebc129825504a2) (w 0x18642ed83bb077e 0xfe09985450d52 0x1874053894511ad 0xf410685870076))))))))) (q (q (q (q (q (q (q (q (w 0x18642ed817f0ac2 0x92c09986eb0d52 0x15141d7803f04a2 0x5ac252818c8077) (w 0x1bac2b0820d0b0e 0x92c036801d007b 0xc01e403f84a2 0x17a42f1803f0152)) (q (w 0x186401d827f037a 0x4cc2a286a90bb6 0x94c12a82510496 0x7c1dd83bf075e) (w 0x7d40178a49001e 0x23fc09a40039492 0x1814054834d10be 0x18e431d878b0e96))) (q (q (w 0x3e21587e30c6e 0x1ea4341874b10bd 0x2a200fc4031462 0x18f4302868713ba) (w 0x7c007402f8c76 0xbc31e86870266 0x9443a6400f947a 0x7e09986d903ea)) (q (w 0xbe09982d10e99 0xefc0358133001d 0xee12886ea801f 0xefc2b6802f001e) (w 0x84c1238233003e 0x1bd40018a4903ea 0x3e1e7885e8007 0x1d7a00fc3f1148d)))) (q (q (q (w 0x22c41888305035e 0x1a1c5188a42805f 0x1a9c1fe878b0c7e 0xf63d4869f0d52) (w 0x1bf42a483bd0a8a 0x88c3ae403f8266 0x1b1c01f86fd0a92 0x21e201fc1130006)) (q (w 0x15c2025c4b30cb2 0xc8c25482a512ba 0x1f8c215804b0f4e 0x17cc32f83bd0a92) (w 0x10c17586528097 0x10ac02584b30952 0x1a1c37b80470fc6 0x1a9c426878b0bb6))) (q (q (w 0x23b4190869f0d52 0x151436d88b5045e 0x1ba43758549077a 0x94c12a82510dfa) (w 0x233c37e40438266 0xc01f86c70086 0x1e40ed40038226 0xc0fa8a48807f)) (q (w 0xcfc04a836e8007 0xbf425485d28087 0x210c1a686690112 0x1a449a88e3112e) (w 0x88c11288c503ba 0x1d6445285710426 0x1a2c34185db0e96 0x1b52023c3bd0a92))))) (q (q (q (q (w 0xd0c001404b8462 0x23d2001c58b04f6 0x180c3b188430092 0x84c1ff87cb0c72) (w 0x7744be842b00d2 0x94c12a804703c2 0x1d72023c133077a 0x2922023c0471292)) (q (w 0x7d4036c27b0b16 0x84c01f86c4826b 0x162c08988810db6 0xef4001815f04f6) (w 0x1524023403f826a 0xc0af8135007e 0x11e0f987ba807f 0x84c11288ed03c5))) (q (q (w 0xfc001815f008e 0x8cc02f809e807f 0x17e06882f2808f 0x92c0af80470df9) (w 0x9443758003007e 0x1bbc24186f6808f 0x5be109874c826b 0x1a843a5885f0079)) (q (w 0x16442018316807b 0xefc1dd865b11ce 0x1e2c054880d007a 0x18fc14585db0d3e) (w 0x1a9c34387e30d52 0x60c145403d8266 0x18fc01e81331236 0x4cc2a2874d0d52)))) (q (q (q (w 0x11c03681f500d2 0xa01ec003007e 0x7d40b7803d120a 0xe023806d0266) (w 0x1bd201ec1310bd5 0xe6406240038006 0x1b1c0f98790807f 0x1b602586ea808f)) (q (w 0x1b52062c3b50ae9 0x1db20b7c6e913ea 0x88c3c04183844a 0x1afc3ac816f0313) (w 0x1d640c185490d66 0x6be2a486b30d7e 0x1b540a3807d13d1 0x13ac17042298306))) (q (q (w 0xa964e482c50de6 0xf2422081470da9 0x21dc1fc82a5075e 0x1abc35a878b0cc6) (w 0xe2411483290712 0x7cc001888b0df6 0x1b1c0d7854908e2 0xdfc13e41af808e)) (q (w 0xa961c4827c8453 0x145400984f3039d 0x6a43b082e70a3e 0x16dc26283290e92) (w 0x121437d42bd8712 0xa9416282bd05a3 0x11c42c586ef0dfa 0x9ec0d784871302)))))) (q (q (q (q (q (w 0x6be36381f30006 0x9e215ec2251371 0x24fc0f6810d02ce 0xb5603a89e10116) (w 0x1b5216bc48b0ded 0xaf6034807d057a 0x1abc3c588d50b1d 0x9e4100806d0306)) (q (w 0x24fc0f6810d02ce 0x1bcc15e88050116 0xb1c2c5827b0582 0x1bf215ec54908a2) (w 0x1be411482bd05aa 0xb1c001858b04f6 0x285a114c1f305ae 0x1dac05b80bd011e))) (q (q (w 0x59c3a942bd8712 0x1bbc37c8075057a 0x6bc11481f30006 0x1602023c0470d8e) (w 0x1d640c141af87ca 0x24c06380668453 0x24e3ed82b680cf 0x60a063c1f5008d)) (q (w 0x181c05242b78eb6 0x8442b482f2857b 0xb561eb83e70423 0x843f2856b0421) (w 0x26a407882eb804a 0xbe603c80cd05aa 0xc1606682d501e1 0xc4637488ed10d1)))) (q (q (q (w 0x60a17cc23105f1 0xaf6094806b057a 0xb544d480250421 0x1b54374824311da) (w 0xf5c1a0866c862f 0x1fca18cc6d5062e 0xf54179431b87d2 0x1fba190c4c3063f)) (q (w 0x12ec18f434587ca 0xd962c18585139a 0x16221b9c5610466 0x160a1c8c3e509ae) (w 0xe443f785850642 0x254a190c2130d26 0x16121ccc2130ac2 0x1dfc1c884c3063e))) (q (q (w 0xf211bc561046e 0x125c22b403d824a 0xeee266877e8763 0x163c092813109bd) (w 0x7ec42a43cf850e 0x108e125894287fb 0x1e3a220c1610621 0x27d4374444f83f6)) (q (w 0x1b5435087590312 0x31c36386db0a8a 0x123e4de83168907 0xf3a254c4890ded) (w 0x94410c85910be2 0xc440f186eb00d2 0x1ba412184a902c2 0x1d2c3ac81890af6))))) (q (q (q (q (w 0x1aa4350878b0c7e 0x1b6c2a286d50d3e 0x1bec2a480c70906 0x14a400741898dfa) (w 0x16442718406801f 0x154c00743118b1e 0x20c441400f8aa2 0x4c40e0828a879f)) (q (w 0x4a403580a4880f 0x12ce17d89608907 0x4162c881050621 0x37a188c5290965) (w 0x4b414640df85fe 0xcd41db839a8967 0xf1c06f834c8737 0x23ec2c6839b09be))) (q (q (w 0x37e2f7867d0622 0x1b1a06ac0d505e5 0x17a188c24b089e 0x83c11c801f11ba) (w 0x122436a86f707d2 0x27e436a405f8ac2 0xe6e18682b48473 0x83a227c22510d9)) (q (w 0x156c508420f8ac2 0x138e1bc881089bf 0xb52108c2350421 0x150c4b242d5846a) (w 0xc1611a830489cb 0x1652086c1170219 0x16dc1b94117846a 0x139e29f89d286e7)))) (q (q (q (w 0x243a007c549001d 0x16e44d744eb8446 0x13ae0dc84ea89e7 0x6fc28cc9310dd1) (w 0x31c4f385050312 0x14b636381450622 0x17b22a1c2a70849 0xf1c30f4551866a)) (q (w 0x11443fa43c7876e 0x9e608682788aa7 0x1a62296c53b0a59 0x14ec0c445698496) (w 0x10e444f457b8a0a 0x1be22c6c3af0862 0x9fc06f4595890a 0xc21087870382))) (q (q (w 0x258c307869f0f16 0x1ac35481290c7e 0x7d42a286a10e96 0x37e12a853b0a5a) (w 0x28a202fc24b00bd 0x129417985f501a6 0x11442c384d70dee 0xbec1d783b702f6)) (q (w 0xccc44b8a250f12 0x8cc2b086f300ca 0x1960b5874b00d6 0x2284069c8f70951) (w 0xa3411086e91156 0x9b4032835d01be 0x258c2ca86a10006 0x120c04181290c7e))))))) (q (q (q (q (q (q (w 0x14ec2a286a90bb6 0x83412a852d03ea 0x27c05f85610466 0x225a032c57b0496) (w 0x2160358085078e 0x8dc379858d01a5 0x6fc04285610dd2 0x20c03284070516)) (q (w 0x4a4035848312c6 0x18fc34f878b0006 0x1a843a586a90bb6 0x14ec29681f50a8a) (w 0xa032c57b0466 0x1942bd853b00be 0x15b4007810480bf 0x176c00184210af6))) (q (q (w 0x1a7c3c586a10e96 0x1514354863f080e 0x3e29681f50a76 0xb7a042c11f10f5) (w 0xc6c18c8317086e 0x21414540d38daa 0x3c03480d3037e 0x8cc00186d507d2)) (q (w 0x18fc02f80650af6 0x7d429d85450d52 0x236c375400f8a5a 0x1514354863f00bf) (w 0x3c29d852d03ea 0x163c08f847a80cb 0xfa4128855509a6 0x2641a186d50dd6)))) (q (q (q (w 0x1e2c001857b0ada 0x1514354863f0d3e 0x3c29d852d03ea 0x23c4146400f80ca) (w 0x3f447a40658252 0x34e2408734810b 0x1bf429d80c70db5 0x269418286e881bf)) (q (w 0x1b5437b807d028e 0x80403688ee81fb 0xfb41ed8210820b 0x8de2db891682f7) (w 0x9b619384cf1245 0xbca13fc0810f49 0xef43cd42df87da 0xc662638468862f))) (q (q (w 0x182218dc39b06b1 0xcd445743b7875e 0x12ac32b4335876a 0xc041e643c7896e) (w 0xf3640788a512fe 0x20f2203c3b3078d 0x203c4528301072a 0xe5612286aa8603)) (q (w 0xd6421bc6350569 0x100c404821a88f7 0x1b5a060c5550182 0x1ba210dc231045e) (w 0x1bea263c6d50486 0x14dc304452d837e 0x163615582f28af7 0x1ec50d435386a6))))) (q (q (q (q (w 0x174603589588b33 0x161a2e9c3f91355 0x20fa2f3c5610466 0x8c436e45e983f6) (w 0x19e40d045eb8e22 0xc36641a18c82 0x14ec2c5827b0226 0x3f607e86fc8bdb)) (q (w 0x3f2082c1fb0209 0x14ec02385ed0d62 0x4da07ec0df0d8e 0x11407c81c30c26) (w 0x163c1428287033a 0x6c41c48278826f 0x22c49f80b703da 0x9ec03a86d5028e))) (q (q (w 0x3f42f681fb0b16 0x1bea06fc0df0d8e 0x142c28d40fd801e 0xf541fc859309ba) (w 0x6dc08f87eb088e 0xe242db8285050e 0x150c4b041b18652 0xfe42c882a50de6)) (q (w 0xca40dc83af088e 0x1bbc0d887eb0712 0x47c09681230916 0x7ec0a28285050e) (w 0x16dc29d8047001e 0x1aa431f869f0f16 0x17b42a280fd0472 0x37c29d80470622)))) (q (q (q (w 0xbca06fc6f70d8e 0x37c37840fd8aba 0x1e2c31f813681bf 0x48e29d869f0d52) (w 0x4b62af83d5046d 0x16dc2c483450b05 0x3e43084137898a 0xa1414381bd0372)) (q (w 0x1a7c354878b0c7e 0x14ec02385450db6 0x1b6c09141458a92 0x14ec023800f0a8a) (w 0x1b6c08241238a92 0xec363853b008e 0x4162f68421028a 0x9b4186807301ed))) (q (q (w 0x8d445689bd05e6 0xebc12582510dd6 0x1ba40a388810246 0x11c2f684210daa) (w 0x41429d81890d8e 0x1bf429d80470db6 0x48e26289e2820b 0x6dc28b41458b6e)) (q (w 0x18fc2c7828509ba 0x151434f86a90f16 0x51437582510aaa 0x37c2f684c50b6e) (w 0x1bec082853b008e 0x8643754047801e 0x4de1098136820b 0x1ec406889a11379)))))) (q (q (q (q (q (w 0x5162b082f90bce 0x84c38982150b5d 0x1b8c1f488dd028a 0xc09b8213001e) (w 0x200c39641458a76 0x10e421888970692 0x20c1cc85e7075e 0x1ac24187130cea)) (q (w 0x3c0a282170442 0x1164350874b0bb6 0x7d42a286a9026e 0x1b6209bc53b0006) (w 0x88c3fd414580f2 0x88c37441898e16 0x6c637e82230882 0x213447482190289))) (q (q (w 0x5160d881890426 0x5140d8c2250df9 0x941084137826e 0x5160e28198804b) (w 0xc12012c0251351 0xc03c89a905d6 0xb5406682130a76 0x70e36a853b0006)) (q (w 0x1e409b821311c1 0x88c36b41378386 0x70e0e181370dca 0x4dc37185b706c9) (w 0xc00781c30ac2 0x41409bc2130a76 0x56c46c41c38dfa 0x1bec1f482130b6e)))) (q (q (q (w 0x14ec001800f0386 0x1b942db832082b7 0x56c37186d90432 0x14ec001800f026e) (w 0x1bea0adc1b1026f 0x14ec001800f06e6 0x1fba0e1c15b0363 0x1c4c2db87c50722)) (q (w 0x70c10b82130d12 0xc007813702b6 0x7d402f400f8a76 0x94440d84d280bf) (w 0x17c36a86eb07d2 0x6c42b681f50132 0x1aa431f80030686 0x3c29d81f50a8a))) (q (q (w 0x74c0b6880a80bf 0x7d436d86fc826f 0x123c36a415b80be 0xc0ad824b0436) (w 0x24b440740038a76 0x6f437e815b9102 0x1d64354863f051a 0x14ec0fa85450d42)) (q (w 0x94c12a805f001e 0x70e02f86fc8363 0x1514350875902b6 0x954007853b03ea) (w 0xc0d8813104a6 0x67424887a68007 0x203c2c783b5078a 0x1a843ac85491102))))) (q (q (q (q (w 0xa14022869f0f16 0xc022c287024a 0x7d42a286a90c7e 0x17c37e800f0a76) (w 0x1aa431f80450076 0x3c29d81f50a8a 0x153406240038386 0x1b5450f86fe801f)) (q (w 0x11612580030436 0x1fda02fc3c5095d 0xbf42e740c58b62 0x15d42bc88850a96) (w 0x1e9a0adc759001e 0x15420cec33505f6 0x17ba0d8c54d076a 0x56c30180a90082))) (q (q (w 0xf24035825b0c66 0xaf429484e08387 0xa340ad86388423 0xc12d81c30c66) (w 0x7d410881030792 0x18e4290822882b7 0x56c0cd828d0fa6 0x217c0c1415b83ea)) (q (w 0xa3431c874b0eb2 0x114100815a8307 0x5ac482818c808b 0x31436f415b841a) (w 0x8c42f586e70dc6 0x740ad40c58402 0x86e2e285e3031b 0x1bd437d85b10b45)))) (q (q (q (w 0x314106849f0dfe 0x159c37f40c582fe 0x8de29f87c88453 0x8dc062c3bd0189) (w 0x92c4188103020e 0xaa211cc2290402 0x194c002864505a6 0x40c2ed80a7014a)) (q (w 0x151441886a90cc2 0x15e429084b7096a 0x3c4bf82390aea 0x17940c642398402) (w 0x86c24984ed0d2a 0x636114820d02d6 0x1d1c0ae861702c9 0x6342558185078e))) (q (q (w 0x576114820d02d6 0x12dc1a382ff02b5 0x1a4114815d078a 0x6c405380a5000a) (w 0x14f407f8103020e 0x149c29085230a4a 0x1b542a288310462 0x176c30c86630f0e)) (q (w 0x1abc35c86b50d6e 0xc0df81bd0472 0x1602282010496 0x92c052c2290189) (w 0x1d642b985750962 0x1f4c31c85210a7e 0x1140018005051a 0x15d425880a4800b)))))))) (q (q (q (q (q (q (q (w 0x148429f87590ae6 0x66c14687d30c72 0x1141258003000a 0x11625b8578800b) (w 0x66c10881030385 0x60c00282010006 0x1600283c900d6 0x12052c65d0c15)) (q (w 0x2400e400583ea 0x287a004c18b030e 0xbfc1a3401d8462 0xf1402240c5878a) (w 0x4a421186d4808b 0x14094804b000a 0x250a002c0030452 0x89436a804b8426))) (q (q (w 0xc114824b000a 0x1e1c4e58544800b 0x8c07940ff8eb2 0x171c0ce402387ce) (w 0x3ce2a7817102da 0x3cc0c580c50011 0x1864098803d0bca 0x15cc35a86630d72)) (q (w 0x4a4292854f0432 0x18fc3c3828d0a8a 0x12c42b986b90d6a 0x153c10c81f5037e) (w 0x1e9c33986548013 0x1d6400784a700be 0x7d435486a10c7e 0x13ac32a87a6807b)))) (q (q (q (w 0x25d2062c1f512fe 0x15d433080490a96 0x18fc0fa8763001e 0x10ac35087590d52) (w 0x4cc1de86a70d0e 0x168c20a8a0481e7 0x21ca0adc5b10b4a 0x105411b80370106)) (q (w 0x1baa0aec5a507f2 0x1d644cb4165800a 0x7d43b187d30c72 0x13ac30d416b8266) (w 0x5b600780390a0a 0xa84374826d05e5 0x8dc04d87c3018a 0x1b5400781f50de6))) (q (q (w 0xebc1e2816d051a 0x1d2c3ac88cd0aea 0x151435486a10c7e 0xfe427a84f10e56) (w 0x1fdc2d285a31332 0x8640fa85b102b6 0x20dc3bb409b8a9e 0x1bdc37484c706fa)) (q (w 0x12240df86f90dde 0x14f442e86fb091a 0x3160fa85450a4a 0x1d642b9850d0df5) (w 0x86420880c50d42 0x1bca062c09b0a9e 0x704338416d8a7e 0x15d42b983c50df6))))) (q (q (q (q (w 0x15143508759001e 0x8640fa80c502da 0x12b2062c09b0a9e 0x12c437484c7123a) (w 0x21742b986d50df6 0x1f4c31c85250eb2 0x8640fa80c5051a 0x215a062c09b0a9e)) (q (w 0x241be8837098e 0x123437c86f70dde 0x5b624486d5090a 0x3c253805f0f4d) (w 0x1bea02fc6a10eb2 0x4a404d841102da 0x1fa4379416d818a 0x5b437d805f03ea))) (q (q (w 0x86404d80c50262 0xb3c024885280bf 0x1a1c1a3842b05ea 0x5ac35a86b70cc6) (w 0x14944cb8133077a 0x26e0fa85450dea 0x1d642ba83bd0de9 0x153c10c809b0d42)) (q (w 0x4cc18b40c58a0a 0x170c2d283f90dea 0x934127805f018a 0x9ec0b282190a9e) (w 0x1bfa02fc56d0496 0x17c37f416b8006 0x18041ba405f8006 0x1d5a0b6c4110a6a)))) (q (q (q (w 0x271a0c1c73d07ce 0x13e439e41858486 0x58a0c3c5a7088a 0x6360f0818b8486) (w 0x112439e81a51389 0x6761f38327071a 0x61626781c50309 0x61e19383e7030d)) (q (w 0x5b20d8c1c50a35 0x10442d384f5012a 0x12d43a0416d8b62 0x1bcc37486f70a7e) (w 0x6740c289b10387 0x8dc379418582fa 0x166c0c281f10106 0x2640c383f9082a))) (q (q (w 0x158c2a385330686 0x1bac10c85b103ea 0x1bcc199885c830b 0x1bac0b681850daa) (w 0x158c2b2800505e6 0x5b637d805f0496 0x594126824f0189 0x3cc04d40c582da)) (q (w 0x1cc410c824d049e 0x140b680c50e26 0x26e26a86e8800b 0x1bdc3778009055a) (w 0x121424686f905e6 0x594126824f0912 0x17c2b28563000a 0x20da002c0030dfe)))))) (q (q (q (q (q (w 0x41c11b400986fa 0x159c38a405f8206 0x13c417940c58ab6 0x168c4e6841701e7) (w 0x1437e41038b4a 0x5b61df80da82cb 0x1614106849b063d 0x16b411989cd0b06)) (q (w 0x16b437e419d8e5e 0x314125819d0fee 0x24cc46540c5800a 0x18343318787033b) (w 0x287c36a416d82da 0x1ac0b6420d8466 0x27c05f86f5041a 0x1bd205fc1650496))) (q (q (w 0x31405f816d8266 0x67437a40bf8dd6 0x24040818730818b 0x22cc07941038ff2) (w 0x16ac4c284df0b46 0x846123820d8df6 0x1fe44e688b307e5 0x8e62d586fa8437)) (q (w 0xc42583430436 0x1e1c06286d48437 0x31634186850e96 0xfe406284270de9) (w 0xebc10d857f0b4a 0x264108815709a6 0x804002834304f6 0x92c001884b0ff2)))) (q (q (q (w 0x234412381028437 0x212c3fc821b0266 0xbca081c24b0006 0x7c25f8451125e) (w 0x121424486f90dee 0x91c001884b0b0e 0x1f7c27d86f88437 0x96e0df87d3090a)) (q (w 0x122437c85f70ded 0x96c136c6e9090a 0xf7424682f30dde 0x175210dc21b07e2) (w 0x1be437b857d141e 0x121424485a50a1e 0x1ac1df83f90856 0x31436a84d30f1a))) (q (q (w 0x26437a821b02ae 0x1fe4002834304f6 0x5b412580031096 0x212c3fc82010206) (w 0x59405f824b0006 0x2fe2d68918800b 0x232a002c0050de5 0x1f4a062c7e90f72)) (q (w 0x2462081c1310382 0x9143de4131848e 0xc425821082af 0x23dc37b416d8496) (w 0x1c2ee83af1082 0x70605488970f86 0x7040348a1d0951 0x27fc3b186e90336))))) (q (q (q (q (w 0xc42586f50266 0x1aa42ed863f00be 0x40c2a286a10e96 0x58437b405f8a7e) (w 0x17c0b641038dd2 0x17e0018247017e 0x2fe4e688930b05 0x6cc0b4898b0df5)) (q (w 0x92c2d1808303e2 0x16941fc82370b5a 0x92c001884b0b5a 0x161445980be82d3) (w 0x314371416d8b46 0x31619985ab1202 0xccc39885d10dc5 0x275c04182368383))) (q (q (w 0xfe40e0898b09f2 0x5a406285a50b46 0x316001884b0496 0x5b412280650da9) (w 0x18fc001884b0b5a 0x1b52032c7e90d52 0x1d2c03286f51196 0x17c06287e90d42)) (q (w 0x140b283330496 0x141098a1e800b 0x83202fc6eb0496 0x92c001826d1096) (w 0x594109805f042a 0x8e40b6405f800a 0x19610980031096 0x31636a822104d9)))) (q (q (q (w 0x140b2805f00ca 0x160b581f50496 0x11402fc00f09d5 0xa1c29089e4808b) (w 0x24520b2c1330eba 0x168427882f307ce 0x18e407f863a82d3 0x3fe0df84b1050a)) (q (w 0x250a0b5c33d134d 0x12e40b141c184de 0x1e40bc81e30946 0x158c0c282f2841b) (w 0x52c01182f2830b 0x6142d1815b09e2 0x8464cc8411143e 0x8442d3818701e5))) (q (q (w 0x104437942119332 0x5a42b187748437 0x222439e875707ae 0x27f40b4423784ea) (w 0x1cf40c1875707ae 0x84413a821b1112 0x13f42ca86fa82d3 0x122418386f68307)) (q (w 0xbcc3ba86fb088a 0x26640c184ff0e7a 0x1fdc2b184110b4e 0x84624e87f48307) (w 0x84417980cf02d5 0x9d4444873d0046 0xb220b5c4110b42 0x222439e816b0046))))))) (q (q (q (q (q (q (w 0x5a4379818304ea 0x1a4400481dc82d3 0x1bdc37c816108a2 0xd0c3748489090a) (w 0x104437d800501fe 0x1b540b485b10de6 0x59600281648013 0x260b280090de9)) (q (w 0x5742d1802301e5 0x266450f81851332 0x18fc143811f06ba 0x1429f85450d52) (w 0x226424b820c82bb 0x167c19782f30a36 0x2224011840d0b3a 0x57413a826f046e))) (q (q (w 0xa140db8287023e 0x14fc2a286a90c7e 0x6ec01e4023800a 0x16c4011403d8df6) (w 0x49414286d5007a 0x1514354863f050e 0x2437a80050a7e 0x27f2004c6fd02ca)) (q (w 0x266420887f7030e 0x8da011c6f30b62 0x1bd42d880230436 0x3fc37d402382ca) (w 0x8e01184c7000a 0x17a01ec0450e01 0x15d41e284c7024a 0xa14092803d0a9e)))) (q (q (q (w 0x1a8431f8759050e 0x8c29f85450d52 0x1b541218231000a 0x7aa004c0090dfa) (w 0x9bc00e402384de 0xf62d88650803b 0xc2d681310da9 0xcfc20d40458012)) (q (w 0x2fc24b85a10a72 0x5b41ee82f304ee 0x212c46c8583139a 0x17e00482470006) (w 0x122437b85530df1 0x1e1c3f484850de6 0x1bd409982870c76 0x212c002805f0472))) (q (q (w 0x1b5402280030012 0xadc143400983ea 0x17e00289ce808b 0x19ba05fc4cb035d) (w 0xb0c4d540ff8976 0xf540a48411007a 0x24e04982e4807b 0x1402f85210089)) (q (w 0x22240ad40458252 0x2402286fc824b 0x1fb401e82f28263 0x24a01ec0bf0822) (w 0x10fc3ab838d00a2 0xbcc1ea812d081a 0xb14092832f104a 0xf405f83430132))))) (q (q (q (q (w 0xf609880031096 0x10bc28d818f02f1 0x12ec07f85830b02 0x9bc2d0840d05e6) (w 0xf44c584f504ea 0xc098884b017e 0xb4044403d8df6 0x191c2fc85e10022)) (q (w 0x123424482a90c86 0xbec24180a9000e 0x14fc3a586050696 0x17c31c863b0a4a) (w 0x4a4002803d050e 0x672003c00900d6 0x18ec3c386390e96 0x4a40028286805b))) (q (q (w 0xb437a403d8012 0x7d40038009007a 0x1c941be8370800f 0x1bd42d687370e5e) (w 0x120c054808305a6 0xb43a586050696 0x14f429f86390c76 0x11402f82870a4a)) (q (w 0x4a4002800703ea 0x2652002c00900d6 0x1e74143400780d6 0xb61d2841e8013) (w 0x1600180050dfd 0xf6002826f0095 0x11607a804d01e1 0x412025c1bb0645)))) (q (q (q (w 0xf637e8005007a 0x14026c2250da9 0x1baa01ec03d0dfa 0x1410c803d0ace) (w 0x9bc032403d8dfa 0x7040628005007a 0x84c01e80031096 0x12ec39d4051800a)) (q (w 0x84c2d584df0b06 0x19610a86ea80bf 0x14425805f0df5 0x9b202fc003007a) (w 0x14028805f00ca 0x1064065403d807a 0x1d7c010803680bf 0x1bac10b86d480cb))) (q (q (w 0x1bfc028803d000a 0x156c50440038006 0xf65068318800b 0xbca028c0030de1) (w 0xf6417940898672 0x27ac29088328127 0x2fe09981bf0962 0x31619b837712f1)) (q (w 0x44a065c1f903d5 0xe3a07fc14f029a 0xad2082c1e103f6 0x44e17685650f26) (w 0x106c1d382f10ea1 0x4b62b283ac824b 0x204098c18d03bd 0x14e424e85a88293)))))) (q (q (q (q (w 0x1edc17981e50ac6 0x19c092812d02b7 0x7ec1aa838f0556 0x1bea092c08106b2) (w 0x1ba437686f5017e 0x11f427a86fd0d8e 0xb6409287b703ce 0x38c0758355071e)) (q (w 0x1af410982470486 0x5240fd81f30102 0x38e24486fa817f 0x158c4af40eb8dee) (w 0x151c1d78866824b 0x282c29c82d90dd6 0xf6c16f415d8cd6 0x12940e2806482cb))) (q (q (w 0x58c4ef806702ce 0xb64150847d08be 0x112c299816506b2 0x1d6407584f502ba) (w 0x14fc2a286a10d1a 0x1bcc37e86ed0dee 0x57c0f980810d7a 0x112032c1250ed2)) (q (w 0xbcc02f8159019e 0x2fc032814880bf 0x5761c7895080cb 0xfbc2c3863500bd) (w 0x4940ae80650ab6 0x7ec05f80810d7a 0x1c6c38c40658292 0x1944c086f8817f)))) (q (q (w 0x21c407287b680cb 0x1cf40f281fb0102 0x1d7c0b140e584ea 0xad4177830b034e) (w 0x9bc0ea80e50736 0x7d436340e584ea 0x3cc2e141498dda 0x16a42d283ef07da)) (q (w 0x58c073814481e7 0x20442b876902b6 0x158c29c84a1092e 0xfb41ed82f30676) (w 0x28b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27179368452),(1,5704785945),(2,1148557009375502556),(3,12544348967910376710169),(4,240188780772618394743259725856),(7,1711436583985127484),(14,17114292381),(15,9335178527111715979421),(17,140200283406502),(18,8117549279966917795988),(20,108312365498509),(22,1144036915261628574),(23,42540184510210216843025164645447368877),(29,102263104741439),(30,72846414739456477959463117),(31,1270060728543592475),(33,14899937495),(34,8117414155484147122321),(35,7821991491139132686360),(37,831920189951852135087438422032),(38,85770296107069),(40,14227611673),(45,1153054011731837073),(47,23295470256652599871294407714528330644274029985940),(50,631418337072367206515730555037),(51,115459392512148),(54,12684050460),(56,153137782104170500),(59,118211795435673),(66,387334858533429264),(68,128657156366540),(70,137454725931218),(73,1139539363417989324),(75,968380035106193552),(77,130307497500716),(78,38388006895679902000291865),(79,139100973129882),(82,2760987),(86,119307817427097),(88,9261256434031359631513),(95,126459139588160),(96,7748657933326583041130878101348381),(97,124826276785104381853261853),(98,123709488275613),(99,572022029566877753),(101,12953567398),(105,138553766936679),(106,128656552190107),(111,1026937271796375576),(113,1966181),(114,5172579013971769543909635179946141),(117,1966308),(121,42374213522709347503696594342524731549),(124,14093884496544901898271),(125,16779067611),(126,139105067024588),(127,9371729704300569567350),(129,11073781804),(130,8265118743802185810068),(134,7379557918178389729428),(137,9408825881372409766053),(139,56523702313132271911280788),(144,703177749821822150881258446868),(145,1153060609002873019),(146,140203505017042),(147,1842025578270933025),(150,9408839397670125191322),(152,125356674883732),(154,15302459495),(155,94905362591999278646140963),(156,95668317429913),(157,106114550341789),(162,5172611204947074579214268709978269),(164,12886147129),(166,106114550341785),(168,106113677860960),(171,1153060609606852781),(173,5172564160202935094789378929803412),(183,10268016668),(186,1085496718316232877),(187,9224430488882697953455),(189,995412628188012701),(190,128655344099495),(196,1135009372222005309),(197,125357010493597),(208,4259615216634865394156568640982651166125555742),(211,12819243169),(212,77380624486822979907141840),(216,77380144857966262831390878),(225,68916667699185274218577976),(226,132503030833310),(229,124826092412248034099478578),(232,1080961229026328735),(263,1139515171880018074),(276,16845856894),(303,7121289991997915218074),(304,106115691405456),(318,118761685713049),(319,123709555384477),(320,14497276057),(321,14295728281),(331,520009946601979083047069390682692925489239),(342,1062976521022054601),(345,633901773896662857417586540744),(356,17114816716),(358,4612235510914549817373),(360,1966183),(363,1867849),(365,9224407969235293659286),(379,1585320401457225760),(384,7707630123940677681275092622344241),(393,72846488485888830138253452),(397,68916889244808477934780557),(398,12987016787981905764384),(410,4612235507615410913300),(425,70730277996751719241498825),(427,8449581680390569533588),(432,103367511432038389123637279),(437,8523413694881040105638),(458,1153060609002799277),(461,125357748953229),(472,130307564798179),(475,118761551708253),(477,1153060609002528941),(483,1837537374759501869),(486,7707630123940087290879243788328988),(487,12618253054838091456582),(509,32040113316027771239383056),(510,14429659199),(515,15053106174030309466157),(530,414379000178704440),(539,71637267486846572931096724),(551,14020088511400132485149),(573,71637267518373420261245076),(575,16108011748),(591,16040427691),(595,1711436585461702716),(596,1867889),(601,96716463916146683407474705),(608,8671001163216125796516),(611,12683935772),(617,8117522257818525302908),(623,1148557009375428796),(625,1040449725718405273),(626,12618144956902162473030),(627,3210026235789811359769),(628,14093884496543895527471),(629,940872212109508208661860032542),(633,139104396026049),(640,1531332185201221714),(644,76773873933023954500567190),(652,16979796012),(662,131945757810733),(664,15532708014095745040434),(672,63475322594962364151321611299569221750),(684,1711436584387567645),(692,14429913151),(695,6896586310089920551600576849747988),(699,309521886043754412736338427924),(701,124809335472341),(710,1053962173867958469),(716,125908578640073),(735,12618144956902162472982),(740,26642497540),(741,113944837459797163968495645),(742,9261296970277437530260),(743,220459195646028),(745,14430027871),(747,1544788004811014176),(748,3514709),(749,3547417),(750,2656538328690782707716),(751,3252489),(755,139104060407995),(756,14429962393),(759,220455168622608),(761,224853215133712),(764,3186967),(770,3449113),(772,120960776315090),(775,3547421),(781,4132291374184401190928),(787,3350841),(788,3383611),(794,1067470223769706644),(799,3547457),(802,3252549),(805,3285319),(807,1139543212782600410),(809,217710416576588),(814,3285329),(817,3449173),(818,37782916742528135302717465),(819,3383639),(823,1148547663124029610),(825,7707625168552931266524532009476126),(831,1130524467246309524),(835,3514721),(838,3416421),(843,1855605648533454880),(844,14429962424),(849,4612217502563220029496),(850,125359158362309),(854,1139543211641413805),(856,25569443896),(861,38386973832963681618952221),(862,14295769245),(880,37783433251362199170162713),(900,125907034898605),(912,16107995336),(913,1139539363418030293),(924,8449599696438547857609),(927,101165875511440),(929,1711436585125773371),(930,1153060609606910145),(933,3416405),(935,15436546197),(937,12349391001),(938,1360025),(940,3416445),(943,584378427639960483573290868876),(945,96717644530287598515912729),(946,12987070831177568067609),(947,117110539059357),(948,117110606168221),(951,120960776315028),(952,120960776315033),(953,9445872506202085826686),(956,137454121869525),(957,1139541013557977306),(958,3449175),(959,1153060608666984621),(961,16779067605),(962,12987079838376689066016),(963,3449209),(965,3383679),(966,12986944728738130567197),(970,14295728312),(971,118211795796121),(972,37782916796570231319535641),(973,37783433305411993916112928),(975,309517654212968340239942025248),(976,140204713017537),(977,9445872513898264363165),(979,3911115109377417396240),(981,16779067541),(982,12349374617),(983,1253479),(984,139104127590618),(985,12416393280),(986,88520954478656),(987,117108324352148),(989,4686035998007666114616),(991,12617973913),(995,990910129817329812),(998,1711436584052031547),(999,118761551593620),(1000,14020097521898190503981),(1001,4353724368360340586528),(1002,8523368657784919367830),(1003,9408979020804251001025),(1004,1153061709319864540),(1006,140200081875097),(1008,139103926198485),(1010,9224218816399864447120),(1011,140200686117008),(1012,25233645624),(1015,16980598988),(1016,140200283406486),(1018,16779067607),(1022,11678310503),(1024,1062975421309165769),(1026,12617719956),(1027,3121493),(1029,94905362591999278646181930),(1031,1711437685778645052),(1033,633902378359572664730294550702),(1034,132504104607902),(1035,1153060609606779073),(1036,132506923606212),(1038,1148544910921769104),(1039,132506923622598),(1040,25233973304),(1041,9445872508952140144848),(1042,1148557009375551696),(1043,1040457422299799716),(1044,1139531116543770772),(1045,120960574963908),(1046,8449599696438547857613),(1047,97318457319582),(1048,4648863265240255807504),(1050,1153060609002873020),(1052,118209849376921),(1053,9261256435132012273865),(1055,118210252177561),(1058,96716463925156082222342169),(1059,96716463925155532466528281),(1060,828750302635262088),(1061,16980598910),(1063,12953551001),(1064,12953551012),(1065,33852911664062715025145872),(1068,117110606332057),(1069,12986944727638283100185),(1072,102816686514329),(1073,1711436585125814331),(1074,37783433305408145155653652),(1077,13423091849),(1079,67404551139950653372268684),(1082,140754603065531),(1083,14093884498194169839678),(1086,1148550411634647238),(1087,4612235522459287650360),(1088,572025878327296056),(1089,12618104419007823659030),(1090,15385147558010427047996),(1091,7969961814928219381896),(1092,17114325136),(1093,1884360),(1094,12953575568),(1095,995414278663643334),(1096,995415928669397190),(1098,9445818454760153022640),(1099,1531274456680013844),(1101,9298154428528259072029),(1102,9445881516150924902576),(1106,1711437685778513980),(1107,1153061708111863998),(1108,1153061708514549950),(1109,1058450378654703789),(1114,37783433399995283008036920),(1115,572025879401300024),(1116,140203706269883),(1117,12752191637),(1118,114860497212360430753120276),(1119,1638501),(1121,1585320401456996369),(1124,14093884482798926413883),(1126,1711436583582261277),(1129,14093884482798926438459),(1132,1153060609606779037),(1133,96718751334931471333040153),(1134,1139539913710731452),(1135,139104395952321),(1138,10330856755609555116052),(1140,138548465336348),(1141,9445818439364976771232),(1142,1220636),(1145,1715922041267961924),(1148,96716463916148333211803673),(1150,12953551005),(1153,12953550996),(1156,972878684850667668),(1158,96717644530288698228932637),(1160,972895729361297556),(1163,9445872513900143747292),(1165,96717644530288698296041497),(1167,140200686059670),(1168,17114341542),(1170,4612068861783069401113),(1171,21542985784),(1172,1153054008711544992),(1173,1148550412104351937),(1179,9445818439364708245664),(1180,14093884496544365551703),(1181,1130525566757953734),(1182,1022435876964696212),(1184,127006546272400),(1185,1126004373065261213),(1187,1153061709118038183),(1189,96718751479049958212435999),(1190,7859258841836089974932),(1191,5132068668962636007108238560764052),(1194,140204712935634),(1195,137454121836757),(1197,1153060607526346940),(1203,12349284413),(1205,8707894651364618895560),(1206,96718677547956825762431021),(1207,9445881505702812704935),(1208,14295769261),(1209,1711436583984922653),(1211,117109599535261),(1212,1013428677710069917),(1213,12987070831177568526368),(1216,1867879),(1217,13909408040910225842196),(1219,132506923622566),(1220,1085496718316462281),(1221,1148557009375518910),(1222,119696643086575925438324768),(1223,119311374540937),(1224,14020097521897922068509),(1225,37783433305411991768399901),(1226,12544348967910376710164),(1229,106115221536912),(1230,77380624486819679626985646),(1231,14056563113100126093320),(1233,12953297044),(1234,14020097521898190544941),(1237,14899929286),(1238,9445872513899741094076),(1241,106115624018070),(1242,1085497817693896908),(1243,37783433282890147018801172),(1245,14765719765),(1247,9445872508951938695356),(1248,12544348973407935168532),(1249,77380661380310577234706608),(1254,1153060609606656188),(1256,35666890639749924973379609),(1260,28253798456),(1261,120960574849172),(1264,139100771778708),(1266,21542912056),(1268,972878685320454292),(1269,35667480935559183898877984),(1270,11007107220),(1272,14020088513050473627693),(1273,14020088508100255383581),(1275,936859236700323909),(1276,16979828889),(1277,124259781009618),(1278,140204578652364),(1280,1126004373065261207),(1283,9445872508952139899081),(1286,1053968221517553861),(1289,140203505000658),(1290,4649007383177916170256),(1291,905319193217540233),(1292,9408970009756571443397),(1293,1031443076219478164),(1296,9445818463005819019409),(1297,9408924951217289175193),(1301,7896161296496068403260),(1302,1540314091997552725),(1303,4686035998007800373277),(1308,96718677692073663508447261),(1309,1139543212782469324),(1310,96717644530288698027515933),(1311,139104396091610),(1312,28253872184),(1314,9335178522163913654445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ce1ed83e301e5 0x14e42e1849d0b41 0xfbc35e833b028a 0xfb41ed82f307c6) (w 0x5161ed83e30836 0xbcc0a2833b0119 0x27f20a2c3db07da 0x1eda0aec3ed07b6)) (q (w 0x9dc07981150232 0x20435e815d028a 0x6640e2847e81e7 0x58c07384970942) (w 0x49404687b70a72 0x19c17980950ac6 0x2043b480f3066e 0x62c046c3ed07b6))) (q (q (w 0x56c04a841a81cf 0xf8c04080670f6e 0x23407483ed07b6 0x23407381e0811b) (w 0x284c179408d8102 0xcec1f683db011a 0x39e2a781c2811b 0x7cc074c6eb0dfa)) (q (w 0x1c0c10e870c81e7 0x3cc08ac1890e3a 0x127444485a881e7 0x14e4067841b05e6) (w 0x3c407b80210592 0x204121806500ce 0xaac0798065811a 0x2041ac8355071e)))) (q (q (q (w 0x1af40fd833b011a 0x3cc0b1876681e7 0xd541c782ab00ca 0x234040833b06b2) (w 0x22fc37b406583f6 0x2041aa837901e7 0x1960328337011a 0x39a092c38304fd)) (q (w 0x1bf437580c503e6 0x31635e811500ca 0x10d401b896f03e1 0x18c0a580e5087a) (w 0xe6c03380f501ee 0x20419d835912f2 0x25dc1218125011a 0x7600e8065018a))) (q (q (w 0x4b404a840d0209 0x283408980cf0f6e 0xd641aa8a13055e 0x7404680810676) (w 0x284c50c8538803b 0x2244a7406386b2 0x1da4040801f11ba 0x17c07b401f848e)) (q (w 0xbb419c84d9032a 0x1da426f86bd0102 0x23642d682470b0e 0x7e046855b003e) (w 0x161c040833b0c69 0x17e046855b048e 0x1e0a00fc01f05e5 0x161c02f801f092e))))) (q (q (q (q (w 0x7ec046855b048e 0x17e44485a4803f 0x4c400ec01f0039 0xcec031401f8102) (w 0x784046801f08ca 0x2344ed801d0102 0x113c2a2401d8102 0x18e431d87590f0e)) (q (w 0x156450a8764803f 0x1a8435387590d0e 0x6f40cd83c31102 0x89400f87630dd2) (w 0x60406e406383ea 0x19f42048397040e 0x18a430785ef1062 0xb3435786b9020e))) (q (q (w 0x1fa42938521089e 0x1ba40de80630a8a 0x66c1e188810266 0x7d4112801f0ec6) (w 0x124287861a80c7 0x1adc08386870856 0x1514290844f059a 0x1d8c0cd83c30266)) (q (w 0x5fc0fa8225003e 0x124418406380c6 0x15643b2842b020e 0x1a8435387590d0e) (w 0x22043b1819b00c6 0x7d411283c3003e 0xbc426d40638266 0x15842c2406585da)))) (q (q (q (w 0x80c0cf858e80cf 0x6b40bc408984ae 0x19bc453808d8412 0x3164938a3c812b) (w 0x33e09782210519 0x8d409d817304bd 0x814080859081bb 0x43c01640e584b2)) (q (w 0x203c2838300805b 0x1d6443b858f050a 0x1aa4350878b0c7e 0x39e2a4853b0d3e) (w 0x22f2080c2510432 0x15e2082c74b0eb2 0x1e12083c4b1044e 0xcb44ce410f8d0a))) (q (q (w 0x21d2089c0530066 0x17641a6411589ea 0xf242b886b700d6 0x1e9c33984b2824b) (w 0x4b6253897313e6 0x147a098c2670bd1 0x4ee1aa835905ba 0x15ca0a2c4ef0a2d)) (q (w 0x3020adc575080e 0x7c51c40c184b2 0x5760fa806380c6 0x21220b2c08b0fe1) (w 0x198c087416980ea 0x5ae1df885a821f 0x5b61e4821f1101 0x1f620b9c21d13e1)))))) (q (q (q (q (q (w 0xdec1aa41818b56 0x3241074183866e 0xcd2064c261006e 0xe0444341858a9a) (w 0x6261de87cc830f 0x5ca0c5c1b50a05 0xc02341738a9e 0x6361fc8876808f)) (q (w 0x63e0b084530981 0xb0a0cac4b90a29 0x11c4281419988e2 0x67e23882c4833b) (w 0x1be20d6c4510df1 0x11c422b41af88aa 0x6fe23986f88377 0x1be20e0c4f50df1))) (q (q (w 0x11e437c41c388ee 0x79627786f8838b 0x1be20f3c4fd0df1 0xafc37c420389ee) (w 0x81e23a86f8840b 0x1be20b3c1670df1 0x209c37c42098faa 0x83e238874e841b)) (q (w 0x222a108c89d0df1 0x19bc37c421b88e2 0x8e615686f8846f 0x1be2121c9410df1) (w 0x1f5c37c425790fa 0x97e4c586f884b7 0x1be2136c9870df1 0x204c37c42799312)))) (q (q (q (w 0x6a623881a884ff 0x1be2152c5410df1 0xdac37c417582ea 0xab640e86f88557) (w 0xb6a15bc4e30df1 0xacc37c42bd88e2 0xafe23883b08567 0x1be2161c81f0df1)) (q (w 0x11c405f4095812a 0x45608a86f8817f 0x44a0a2c1450df1 0x11c40c5411388e2) (w 0x14ac29785768317 0x13e413485a6858b 0x19e11980668593 0x109a169c37906d9))) (q (q (w 0x1a8a07cc40301f2 0x42c41742d58786 0x60a16cc29b034a 0x7f4475418380fe) (w 0xa64131814c85b7 0x16c444414d85b6 0x794251405b8b46 0xd4a16fc55d035e)) (q (w 0x279442342eb8fc2 0xde410442f983ea 0xbee0e085a08413 0x23f217fc1ad0a71) (w 0x13cc0b14301847e 0x2052182c23f10a2 0x78209fc14d027e 0x7042d1414d869e))))) (q (q (q (q (w 0xc2e0fc81e0860f 0xc364d28a410d69 0x3c2188c1ad1001 0x45a022c0450fca) (w 0x3c613982710272 0x13aa08bc23b1205 0xf0431f87591296 0x220435486a10766)) (q (w 0x1241fd41398a8a 0xbaa138c42b084e 0x9ce29a855d0abe 0x200211cc4d10471) (w 0x7944114317897e 0xc7e1c186f48633 0x1bd2190c5bb0de9 0x16b437a43358b6a))) (q (q (w 0xcfe2db86f4867b 0x1bd21a2c3e10de9 0x16f437a4349870a 0xd3e21686f48697) (w 0x1bd20a5c14b0de9 0xf8c37a4147828e 0xd962d886f486a7 0x1bd21b5c3e50de9)) (q (w 0xc9c37a436d87be 0xdc620886f4864f 0x1bd21b9c40d0de9 0x105437a4375881e) (w 0xe1620986f48707 0x1bd21c6c42f0de9 0xca437a43918866 0xcae19586f48653)))) (q (q (q (w 0x1bd2197c32f0de9 0xe2437a43978876 0xdf61be86f48713 0x1bd21bfc37f0de9) (w 0xddc37a4399887a 0xe9e1e986f486ef 0x1bd21d8c3d50de9 0x102c37a43b387ae)) (q (w 0x50e0a186f4876b 0x1bd20a0c1410de9 0x54c37a413d827a 0x53e0a786f482a7) (w 0x1bd21e0c4490de9 0x110c37a43c5887e 0xf5622286f487a7 0x10721ebc4470de9))) (q (q (w 0x10842e043db8842 0xe3e210838e87bb 0xfd21efc42107e5 0x10840ac43e18842) (w 0xe2e210838a82b3 0x3fa063c53b018d 0x16cc16440ff8066 0x9ce18f82728593)) (q (w 0x4fa175c31f05d5 0xbb401e413f83fa 0x3962aa80e4807b 0xf02044c5550111) (w 0x1472176c38902a2 0xf8e01b88150406 0xbca1f2c3450b09 0x223414c43e78762))))))) (q (q (q (q (q (q (w 0x24a40a18153102a 0xfc61b5858887d3 0x16021f9c36b07cd 0xbae17582730976) (w 0xfd61e980590789 0x1662169c20505a5 0xdb41e243fb863e 0xe9c1794407864e)) (q (w 0x9e4448858c8817 0xdf41704279840a 0x54c1eb440d840a 0x50c01b440f8656) (w 0xea41d585388823 0xe961d289fa8753 0xb6a171c32b05c5 0x15743bd413f827e))) (q (q (w 0xfac41542db8abe 0x14d42ae8a0d0fde 0x1344235432b8abe 0x7421d5c5330fde) (w 0x22ec0ef41d1806a 0x162426982950526 0x11a4179884f0612 0x15742b085330ada)) (q (w 0x8fc16d832b0abe 0x83e10789028527 0x1bba14ac32107e1 0x85402342db891a) (w 0x58437586f10dd2 0xeac19585610643 0xa4e14986ed1096 0x194a195c57b12ad)))) (q (q (q (w 0xcdc16943ab8c8a 0xbca1f8c3f905a7 0xc5e15783171052 0x1ce20cac1e50329) (w 0xf8a209c339074e 0xf8e1a581530286 0x105603f81ff016d 0x105e009888d107d)) (q (w 0x26ca140c37f0501 0x11220cc815011e 0x1692022c56b01a2 0x5dc06440d186e2) (w 0x32611689bf07be 0x245a0bbc1f513a1 0xed41e2422d8526 0x55e4258156876b))) (q (q (w 0x54e0a18153006d 0x21121efc53b10ed 0x814448441b844a 0x9dc1c185a4883b) (w 0xfde18483f684ef 0xf5a10ec21d0e85 0xdc420782c90822 0xe141eb44118652)) (q (w 0x94406243858286 0x1e603c89a2818b 0x32a210c37305f5 0xdf420844238366) (w 0x109e19483188823 0x1cfa216c3450b01 0x3fe0c3809101fe 0x8720c3c34b126d))))) (q (q (q (q (w 0x12d42bc442f8d62 0xd6418f82b48863 0x9c215ac07b0c12 0x1a843ac85750a96) (w 0xf02219c6a70d0e 0x51e19481470712 0x230a21ac05d1205 0x54414e443987fe)) (q (w 0x13142c3443b8696 0x10fe3d986c6887b 0x1dc2220c3290a29 0xca41e044438692) (w 0x250a223c31f088b 0x159c11a807301e2 0x212c14980de80e7 0xda078c0030686))) (q (q (w 0x4120a0c14f0282 0x23cc0c442358792 0x112e018873e8893 0x84c227c0470de1) (w 0x5c1c387bf0dfe 0x1d422580b5016e 0x7ec3ee808f0062 0x2d60fd8908802f)) (q (w 0x7ec3d6444b8116 0x22c03a80b488a3 0x2ec15c83ce88ab 0xdc50b814f05c6) (w 0x7ec1bf89108177 0xf3e03f844a85c7 0xbcc11c838b06d5 0x2563d887d9012a)))) (q (q (q (w 0xcf417982390715 0xd043d88095046e 0x14e43fa808d0676 0x22c0d681ed016a) (w 0x201412281fb0f5e 0x20a403240958ab6 0x8de1d483ac816b 0x2642088c1110759)) (q (w 0x62a1a0c12b133e 0x62e28e851f092a 0xd2c0a9c1530539 0x54e19a81528753) (w 0xc721d6c4190875 0xd941834419825e 0x112e18f89ba860f 0x11841ac4457868a))) (q (q (w 0xcf4216807b057e 0x84215fc539068a 0x159c183446186ca 0x11a6511843a88cb) (w 0xda0a1c1431029 0xb6414c410b8216 0x2ec28080bc85b3 0xccc1c480330026)) (q (w 0xa6c0a1829888d7 0xb243fe41438696 0xa6e13384688533 0x21fa164c3ab0551) (w 0xa4c18d43ab8786 0x37a139c53504e6 0xc7c20940df8006 0xcdc1bb83548637)))))) (q (q (q (q (q (w 0x11a61e1885a8827 0xdc4068840f0fcd 0x15744d640d186fa 0x157c2c68358881f) (w 0x2e2238c5350aba 0x16a05cc0b710d6 0x1e5c378405b8382 0x872239c6f30d8e)) (q (w 0x1fbc216421d896a 0x5e40d581c488eb 0xca420641ab893e 0x9fe0db827e881b) (w 0x1ba223bc77f0dd1 0xef42b844798392 0xace14982b288fb 0xed619483b505d5))) (q (q (w 0x247c07f80131119 0x7f604881fd1366 0xd820a0c14107ad 0xebc20943618802) (w 0x7d4128888113a2 0x89c332447f8a76 0x123e00186ce8907 0x147c1ea83751029)) (q (w 0x264a1bac34b07c6 0xf8e2a4812b07fe 0xbca176c32905d9 0x37c378449186da) (w 0x126e1f581808927 0xb220a0c3290281 0x4142a582fd001a 0x3c43f8579110a)))) (q (q (q (w 0x4c174400f8eb2 0xd142c342c9865a 0x127626486e885fb 0x1ba2122c2450dd1) (w 0xe54374418f831e 0x127e19f8916872b 0x1524274825301cd 0xa32129c69f0f16)) (q (w 0x14ec09c815b024e 0x1d64354863f0a92 0x49e41082530d42 0x169a09cc1610dd1) (w 0x17a0adc36506e2 0xdcc179416187ea 0x72401786ac84a7 0xbe26b82410b72))) (q (q (w 0xed20e4c069112d 0x270a120c345066e 0x2340d185a7071a 0x128c091815702f2) (w 0x114c19f884b09e2 0x7fc0c386e8811b 0x1f4437412382a2 0xfdc40a802b047a)) (q (w 0xe7444a888f0026 0xfec1eb82e705c2 0x61c1a5832905da 0x54a015c15103fe) (w 0x55e01a826b03a2 0xeaa0bcc07f1435 0x24ec06841878a9e 0xcd41b8837d040a))))) (q (q (q (q (w 0x3ee23180fa81a3 0x1ba20d1c23b0dd1 0x64c37441d1845e 0x8be26686e88327) (w 0x92211dc4bd0dd1 0x65c374424982fe 0xa363af86e8832f 0x9a0e7c17f039d)) (q (w 0x5fc0b1402782fe 0xb860bf84da82c7 0x1ba2173c4c30dd1 0x8437441918322) (w 0xbb645586e88043 0x1ba21d5c7090dd1 0x374374417b82f6 0x3a60bf80e881bb))) (q (q (w 0x1ba2032c17f00c9 0x5fc182417582ea 0xed64b886e8860b 0x1ba208bc1170dd1) (w 0x9437443bb8776 0xfde52286e8804b 0x1ba2039c0730dd1 0x5fc05a41b18362)) (q (w 0x6ae0bf81aa816b 0x55a017c02f0dd1 0x114012415782fe 0x1162478718804b) (w 0x1c9a0bfc2e705e5 0x43c44b4045808a 0x13441b587d8821f 0xd461a886a485cf)))) (q (q (q (w 0x1bc0fb80010c49 0x62c1d4400180d6 0x2bc1e0418b8696 0x1b4c0018728815f) (w 0x1dcc24d82f2891f 0x58c18544a18b16 0x7760b181dc8947 0x11b2253c22707c5)) (q (w 0x17cc1e3414d829a 0x157c391839488db 0x8bc12285830aba 0x1bb401782f28957) (w 0x1bc4078855d0abe 0x8bc12285830956 0x12ae51586fe805f 0x1a7c333846b006d))) (q (q (w 0x28b2256c6a10e96 0x251c2d281e907f2 0x199c23584ad1112 0x9dc350874b0d3e) (w 0x5a60fd816884ef 0x6b414987ab1205 0x72e2ab81ca895b 0x80c2c7824b0751)) (q (w 0x12be29d854909ba 0x10a104c3370411 0x88c218404386ee 0x12c624382568863) (w 0x1d0a259c16310a1 0x87c3e644bd843e 0x12fe13d87b2843f 0x120424481c10df5)))))))) (q (q (q (q (q (q (q (w 0x130e4d186d48983 0xfda017c3bb005d 0xc0436a43bb86d6 0x13261a986d48603) (w 0x19fc0588303015d 0x2be1a2842d08ea 0xba058c41701fd 0x37c37680ff860a)) (q (w 0x9fc14443038686 0x1e34345863f04ea 0x1bb412583f9025e 0x212c12d825f05f6) (w 0x96e37783030dfe 0xbec18c84cb04a5 0x96c37f832900b6 0x884377834301be))) (q (q (w 0xe941794253805e 0x15ec1e283190996 0xd14194831f085a 0x1bcc27386c684bf) (w 0x1ec30487c7070e 0x132c17983d90672 0xb7a13ac1b70976 0xf6417981af0356)) (q (w 0x160c2c0823307d6 0x84437f41af805e 0x2d40a482dd018a 0x1bac2bd807b070e) (w 0xf6419c80670a72 0x12ec265827505e6 0x94c378825f035e 0xbc37682210dde)))) (q (q (q (w 0x147c027802680cf 0x132c1f583250626 0x157c37882f30b1a 0x1b54033855d01e2) (w 0x9e37686ef005e 0x2041f784710f45 0x27e436380030de2 0x1bb43778027048e)) (q (w 0x13e4e682f2804f 0x1182033c4210dfd 0xcfc01340b58652 0x122c240827b08b2) (w 0x5220d7c4890df6 0x1e1c2a2827b079e 0x14ec24986b5063e 0x122c3778459134a))) (q (q (w 0x3a2129c1af0dfa 0x88c4b6824b02b6 0xd4405e415b8dfa 0x53c02982c90782) (w 0x7cc0a482ad0712 0x87435c863f02b6 0x130405a86eb036e 0x94c37f8365022a)) (q (w 0x1bbc19481af0dfa 0x122424584810df6 0x52205ac27b08b2 0xd3205ec27b08aa) (w 0x8d4341842b059e 0x165c29c4115877e 0x6dc37d83150a3a 0x1a1c14484190856))))) (q (q (q (q (w 0x233435c86b70c7e 0x1bac10b89550dfa 0x81c0df86ff1172 0x1bbc0cc824b018e) (w 0xda4378812f077e 0x20e41c0883f06ce 0x5240f9837b06fe 0xa220adc0bd04f6)) (q (w 0x92c32e85ef0096 0x21c17a81ed0bfe 0x1a1c441842b0106 0x1adc20086670c7e) (w 0x112416686af0d72 0xccc097854f119a 0x1a5a025c225077e 0x81c44188b90cce))) (q (q (w 0xae43f880230106 0x1bec2d585a08047 0x25437b84890982 0x72404a40ab8156) (w 0x122431c86f70e96 0x16ac37d852d0512 0x7b4103824b0b42 0x2f40f980ab03de)) (q (w 0x146437880c70dfe 0xd7a055c27b0292 0x212c05583f90bae 0x1bac10b804b0dfa) (w 0x1bfc15680390046 0x1bc40638333077e 0xb1c1c48387025e 0x1bcc0cf82c10a7e)))) (q (q (q (w 0x7d40f982b902b6 0x8e05e827b0292 0xa84172805902d1 0xccc341874b068e) (w 0xd1a025c013077e 0x78202cc66313ee 0x1bf428c809502c6 0x1d40b286eb043e)) (q (w 0x10ac18a80590d6a 0x7cc15680130096 0xccc011827b0292 0xefc09780c70dfe) (w 0x9ec0a4838b0f5e 0x12e1a186f3017a 0x123437b82570df5 0x1d6377848b0436))) (q (q (w 0x9ec0a4804b0712 0x31c37f8023017a 0x2ae1c388be8097 0x1bc413d8149017a) (w 0x121c17f415b8096 0x1fc437f41998526 0x1bf41248a2f035f 0x40c045833b0332)) (q (w 0x784377815b0dee 0x1fc42c83870692 0x7cc379804b0de2 0x36405e827b0292) (w 0x40e03a86fe8097 0xd741c08473018e 0x5240fa80230096 0x1422011c0bd04f6)))))) (q (q (q (q (q (w 0x1bbc243875502ce 0x22c430801d070e 0x56e24686fa8097 0x4c12b81998dde) (w 0x2b41568169131e 0x12c19086ff0f5e 0x78443080bd002e 0x52436a81f300fa)) (q (w 0x56a00bc02304f6 0x15402985970422 0xab40d681690fea 0x1ebc05686ef0dfe) (w 0xdec1c0883f0642 0x7cc43081e1002e 0x8c36a807d017a 0x22fa00bc27b0292))) (q (q (w 0x9ec0a480bd0702 0x1c2025c0170dee 0x3422d853103a6 0x21940c484490d6a) (w 0x122c3778389077a 0x1bf40fa82190a9e 0x14fc00b86f713f2 0x2f402586f30666)) (q (w 0x9ec0a480230daa 0x340b286ea801b 0x5240f980c70dfe 0x2ac378400d84f6) (w 0x2f400b86f7001a 0x1bf2006c27b0292 0x131c4fc8017824e 0x742011c2130daa)))) (q (q (q (w 0x1aec37589e1002e 0x1bcc08182130046 0xe1c1a4837b0582 0x5e006807f10b2) (w 0x20c415481d30395 0x12432285c904e2 0xd844c6806f05ea 0xa1c44b842b0336)) (q (w 0x199c31f874b0d0e 0x1a8435387d3084a 0xefc163869f0d52 0xd741c587e9025e) (w 0x1d2011c3330a7e 0x8c1c480498582 0x5c378800d06ba 0x16ac17d40238dfe))) (q (q (w 0xfe437e848701e2 0xa1c00486fb003e 0xefc377824b091a 0xdfc1c0883f025e) (w 0x1bc400680230de6 0x1bf2004c6ff002e 0x2411082250a32 0x88c03986ea8013)) (q (w 0x165c28e40238432 0x1bcc37d82070fea 0x21fc29f848d00ea 0x56a025c1ad0dde) (w 0xef4171898f04ae 0x1bbc2a787af0096 0x154029801301e6 0x1d4c0f686eb055a))))) (q (q (q (q (w 0x22c0b287af02d2 0x2b437e80230dfa 0x2436a89f900fa 0x5c378800d0dfe) (w 0x244b380468013 0x1b52004c0170de2 0x1a403e8897077e 0x1bac25a81d08027)) (q (w 0x84c1de81890af2 0x1bdc240825a802f 0x37c37f80e30b56 0x8fc12386ed0daa) (w 0x1bdc24580170dfa 0x5e3ac86f10426 0x79c14e81a50389 0xe2423580bb0fce))) (q (q (w 0x1bdc37782a1035a 0x12242468347090a 0x8e19a853f0666 0x198c01181310de5) (w 0x41c35786b50cce 0x1b541e486fb02ae 0x8f40d1829b0dfa 0x205421d4023847e)) (q (w 0x14ec058821a8097 0xe2401540538dfe 0x67c240821b0dee 0x220a015c2d100a6) (w 0xb2c2fc8259010e 0x43778621026e 0x2654235834703ee 0x1bcc01883330a8a)))) (q (q (q (w 0x1e1c01582810486 0x1ad431486670cc6 0x1bfc29d88a50d5e 0x68c10987b50046) (w 0x1bac11e86d50792 0x1bb411f86fd0456 0xaea011c43f0d8e 0x20c31183630c96)) (q (w 0xb1c21f891f03ee 0xccc2a284ab0092 0x1bb41a1835d0a7e 0x1ad43c386af0cce) (w 0x4c4363402b8312 0xb1404440538de6 0xe409b85ef0002 0x189c121824b078e))) (q (q (w 0x3040fb85e90c46 0x1bfc29d87bb0186 0x1bb401586f300a6 0x1e2c31486c70792) (w 0x8c3d781890d5e 0x1b540d182130d8e 0x1bf411586eb047a 0xd02000c6ed047e)) (q (w 0x6c04280238bba 0x4ac07080db0032 0x147444684228057 0x205420681130316) (w 0xd2c19482e9070a 0x6b4254405386fa 0x14c37d8485054a 0x1bcc163802b06fa))))))) (q (q (q (q (q (q (w 0x229435c860f0a76 0x15a4405402b8dfe 0xa8c0b581a102e2 0x1bbc10d848d059e) (w 0x18a407280890056 0x14bc15086830d7e 0x61435781f30662 0x5b43708925020a)) (q (w 0xf2437f853b114a 0xae379806b0a9e 0x25c0a981cd02b5 0x99c49085a70366) (w 0x1bcc1b8833503f2 0x452029c6ef0056 0x14c0958189100e 0x28a029c06b0dde))) (q (q (w 0x19ec04185df0022 0x102400c801b123e 0x151409080e103e6 0x149430186a10c1e) (w 0x4140c2879b0d72 0xf2409581890dc2 0xac2c5806b0a9e 0xb42008c053058e)) (q (w 0x4419a80d10822 0x26dc379802b00a6 0xf242a7800100d6 0x8ac37e86d50dd6) (w 0x1bb411f81a3047a 0xb0425840018426 0x1bdc00782c70023 0xf2408384310df6)))) (q (q (q (w 0xd741a180470dfe 0x342a286a10eb2 0x44377400f8a7e 0x1bec1d78365028e) (w 0x153c0b980e910fe 0x3c36a806d0462 0x15b42a286a10eb2 0x84c02386ff001a)) (q (w 0x400186c70686 0xbca008c53f06ba 0x1417383b1011a 0x11c37f833d098a) (w 0x6e1a182130002 0xd0c02380490dfd 0xae109800106ba 0x27ac08f81fb04ed))) (q (q (w 0x11c37f800d0fd2 0x14fc00186c70686 0x15605a86f680a7 0xac02986fb0036) (w 0x11c37f833d01e2 0x1bf41a182130002 0x25437e40118022 0x84c02386ff001e)) (q (w 0x1d2c0098343002e 0x4400687e90d42 0x3e00080030d8e 0x1b412381890df9) (w 0x1a843ac800f0daa 0x3410980110fd2 0x153c43f400f8002 0x74437e86eb0792))))) (q (q (q (q (w 0x14fc0078245098e 0x3e000800d0426 0x1b1c0fd800904f9 0x400786f30006) (w 0x1bc400e86d48003 0x1b1a007c0010013 0x1bfc23f812705c6 0x2042638213001e)) (q (w 0x91c37e80010de2 0x8f4376800d00da 0x10141e6400f8daa 0x1bfc469825107be) (w 0x1a843c58759003a 0x1bc410985450d3e 0x1bf403684c70002 0x8f4376800d048e))) (q (q (w 0x3c379853f0daa 0x1bf40628244801f 0x3c109853b030e 0xde41ab4011801a) (w 0x131402d4013866e 0x123410d86fb0b56 0x1bcc03d80130dde 0x1bfc2ad80010de2)) (q (w 0x206404940138022 0x1600284c50936 0x8e40d681d9062d 0x1437d8485041a) (w 0x4c1ae8049055e 0x4437f80010de2 0x1bec2d58026800b 0x1bdc13d84810912)))) (q (q (q (w 0x1437b88bf058e 0x1bca002c0110dfe 0x14fc48686c707fa 0x1bf40c3801f00c6) (w 0x340078213000a 0x461b88042800b 0x1bfc00280010de2 0x4d4183401384a2)) (q (w 0x14dc29a831f08de 0x65c014835906b6 0x7b40f881d502fa 0x29c054808300d2) (w 0x6dc30d80390082 0x4378812909ce 0x80413d80d90492 0x176c2a7887f075e))) (q (q (w 0x22a443184a50d52 0x4b437d83650496 0x14fc2a286a10eb2 0x84c00680130de6) (w 0x3c37e824f049a 0x5e12886ff000a 0xebc00b84430d8d 0x4c379853f10fe)) (q (w 0x3400086f10426 0x4e37e854f000a 0xdbc034812911c9 0xddc1b884130d8e) (w 0x14fc37983370bd2 0x1e1c10f8545075e 0x18e431d87590c0a 0x92c12886ff0026)))))) (q (q (q (q (q (w 0x3400780010de2 0x1bca009c6fd000a 0x208429f86ff0022 0x1bc431d87870a8a) (w 0x46002800d0002 0x1fc1a481fb13d1 0x106c14386c7023e 0x84c37e80130022)) (q (w 0x3400780010de2 0x8b402a4011800a 0x115c3774013867e 0x1bc4002801102b6) (w 0xfec37b40178002 0x4c00b401b816a 0x140088245068a 0x139a002c0010de2))) (q (q (w 0x255c23286f30a5a 0x13aa008c56704de 0xf2c35082550eb2 0x208407387d30772) (w 0x4437f853b1102 0x18c094821b035a 0x2e2008c6eb001a 0x1b1c03f81fb0116)) (q (w 0x84c24586f70022 0x74400780010de2 0x1437582330dfa 0x6c37840138dde) (w 0x3c00086c700c6 0x8cc37e81d1001a 0x5e00980050dd6 0x74405a8a1b0ded)))) (q (q (q (w 0x1fc00980050dd6 0x6e00086f1002e 0xcdc0c182791299 0x1ad43c387e90de6) (w 0x122424084310df6 0x1fc00681790dee 0x4c00b801b0786 0x74400780010de2)) (q (w 0x1437582330dfa 0xe1c03186c68027 0xb5a00bc00d063e 0x4600b86ef0022) (w 0x15140dc84b70865 0x1bcc067853f05aa 0xdec09783c3003e 0x4c00886c70692))) (q (q (w 0x1bac11981d10dfa 0x1bc4109800d000a 0x70a002c00f0002 0x6b437f893909ba) (w 0x1e2c10d80490dee 0xb0410f86af0916 0xdec1e186ef0de6 0x462a78349070e)) (q (w 0x7642b2863505e5 0x6b4188820d0a72 0xa6437d40139426 0xfe419d8013090a) (w 0xe3c2a7812b0f36 0x1bcc1f186ff1242 0x1bac00886c70786 0x4378800f0456))))) (q (q (q (q (w 0x1bb411f86fd0426 0x24ac37d4013800a 0x4c37b84890982 0xfe437983e30dfe) (w 0xf0c2a7812b0f36 0x8ac37580110d8e 0x84c00086f1001e 0x14376823f0dfa)) (q (w 0xa44103851c8027 0x25c34c89ab039a 0x86c0d682ab02ce 0xc7437d848b0dee) (w 0x7e400983790dde 0xfe43438469062a 0x4ac10f879b0d6e 0x44363854f0786))) (q (q (w 0x8fc37e822b0dd6 0x1bc400780050dda 0x266a008c2130002 0x70c2578203039a) (w 0x1e2c37b86ff035a 0x87c357848b0092 0xddc18f82c10dde 0x8ac37581f90022)) (q (w 0x14376823f0dfa 0x4e00086f1001e 0xbcc233832f06e9 0x80c01e83591336) (w 0x534161833b00f6 0xc7c16081ad0386 0xebc16b81f906ee 0x4418f86ef0026)))) (q (q (q (w 0x437880050dda 0x1bc4008831f0436 0x1bbc24686fb0002 0x43788011063e) (w 0x14e41d083e08023 0x1f3c19d82b10c12 0x122c37b81ad00f6 0x36400086f1090e)) (q (w 0x14376823f001e 0x71c4cd400f8022 0x79425c832f0a2e 0xdb41d382f3032a) (w 0x1bbc24586f70696 0x4400086f11376 0x1bbc00286ed001e 0x4e0fc86ec801f))) (q (q (w 0x86c0074017800a 0x1ec251400f802e 0x1bb40d180010de2 0x43788599000a) (w 0x1600780018022 0x1437d800105b5 0x22002c7950003 0x1b1c0f9800300c6)) (q (w 0x49a004c6fd0026 0x1bfc009800f8446 0x984105401183e6 0x37407780210322) (w 0x1bc40bd8024802f 0x33400b86ed0006 0x1b540318012802f 0x75c0f98001002e))))))))) (q (q (q (q (q (q (q (q (w 0x8640bb40118022 0x1bac48186ed04a2 0x14ec00081d70022 0x1da436a40118dfe) (w 0x1bb400180630de2 0x440f9800103f2 0x2637e86c70012 0x602008c0810da9)) (q (w 0x168441284bb071a 0x4e2ad833f09e2 0xcfc24f82e707cd 0xafa00bc0130ab6) (w 0xbcc2ad86f10672 0xcfc17d80130996 0x1284378401b8ab6 0x6e009833f0036))) (q (q (w 0x1b1c0a783f307a9 0xcfc009801b0006 0x5c05f401b9112 0x6c2ad833f05f6) (w 0x5e2ad833f0b4a 0xcfc00b832f00bd 0xd3c0c040178ab6 0x5c1b9864f002e)) (q (w 0xec40b040178026 0x156c19f82f306e6 0x132c00bc0170026 0x7602886ec8037) (w 0x6c00b836b0301 0xf9a00dc7a1002f 0x205c00d84cb0026 0x4e19f855b002e)))) (q (q (q (w 0x193c11f829505e5 0x6e19f8426802f 0x7e25d855d0e89 0x1c9a00bc33f002e) (w 0x1c5a010c71901be 0xbbc23a80df090e 0x4c37f833f0976 0xbbc25d84750de2)) (q (w 0xc9c0d44025867e 0xcfc01282f30996 0x82012c013002e 0x4c37f80170902) (w 0xf14120802c8043 0xd14223831f05d6 0xcfc01283290042 0x42c140218026))) (q (q (w 0x84262833f0526 0xfcc00d896a8043 0x13140d6836b068a 0x6e010833f045a) (w 0x1bc406f80170dd9 0x6e00986ff0036 0x6c23a83270a3d 0xe52012c33f147e)) (q (w 0x107c01a8031039e 0xc9c1e083d506ee 0xcfc00d834508ea 0x940098017147e) (w 0x73c01a81548027 0x9e02b802f048e 0x7ac0f681670215 0x9c05980ae8053))))) (q (q (q (q (w 0xcfc2c480210052 0x5c51f801b068a 0x940098057034e 0x157c00085848027) (w 0x4e19f80130762 0x20b200bc48f0e39 0x134452401b86da 0x3fa010c3af06a6)) (q (w 0x9639987350b72 0xfa2013c32d1441 0x1b52014c1f90696 0x3dc36a402b80f2) (w 0x1a043608296805b 0x8a018c6670efa 0x38404480850016 0x4ac297811501b6))) (q (q (w 0x18a449286e100d6 0x1ad433186b90c1e 0x14ec357878b01f2 0xef42ba86b70d0e) (w 0xdc437f400b8a92 0xf429b801a8047 0xc7c157881905e6 0xd9437f401b8636)) (q (w 0xe613786fe806b 0x38201ec2470da9 0x7b2021c06b0256 0x11e0fc80cb05b2) (w 0xfda024c33d0dfd 0xdcc37f404d87d6 0x15625d82de80a7 0x50202bc33b0569)))) (q (q (q (w 0x8fc256405b8712 0x10e1df804280bf 0x1bfa031c0c90025 0x159437f406d8ac6) (w 0x1c62d586fe80df 0x1bfa039c1c10dfd 0x13e437f407589e2 0x20613386fe80f3)) (q (w 0x1bfa042c2690dfd 0xcd437f408784d6 0x2361c186fe8113 0x1bfa049c5a70dfd) (w 0x169437f40958b46 0x28e2d086fe812f 0x672053c58b083d 0x162c1ed40ab8b16))) (q (q (w 0x2be2c583dc815b 0x1b52058c3ed0da9 0x8f436a407d80fa 0x2e61f786d48167) (w 0x1b5205dc0ed0da9 0x52c36a40bd8766 0x30609e86d4817f 0x35a061c0f50da9)) (q (w 0x3640aa40c581b2 0x32606c8248818f 0x2b2065c079006d 0xe404a40ad8232) (w 0xddc011836e819b 0x122c01240d1866e 0x16e4159856d0a0a 0x157439140258dde)))))) (q (q (q (q (q (w 0x9411f87450b12 0x8fc4ad8a3f0b72 0x1622012c5b9004a 0x35e4ad89bf0c9e) (w 0x35c1f5895b01f9 0x2b416940d98b72 0x28ec2c140ad8412 0x256c06b83eb01b2)) (q (w 0x223402340d78b72 0xbcc26580270b72 0x36601285b904da 0x51403181ab08f1) (w 0x157425d8055004e 0x81c0df8a0705e6 0x35c01285b901b2 0xb9409f801480ab))) (q (q (w 0x132c01385890612 0x15416182f3064a 0x4fa00ac0250b72 0x20d40ee40258b72) (w 0x16e43a285b9045e 0x8fc0fc80150abe 0x9e08c8110802b 0x156037806d05e5)) (q (w 0x46c02d807d0219 0x18e000802880b7 0x35e24b84990f05 0x52406cc0b30051) (w 0x4c17980d71136 0x20404b40d7861e 0x118c02e830a812f 0x147206ec53903da)))) (q (q (q (w 0x98c147832f0156 0x3740d680df911a 0x68c03280970a72 0x4c0a4834b0052) (w 0xe841ce82f103e6 0x52204bc0d7073e 0x16c40a40d780c6 0x2cc0a1829f038e)) (q (w 0x1ebc033405b82a2 0x3437640678742 0x54408e804a81bb 0xd2c06f813e81c3) (w 0x12c04780e081bf 0x19403382ff01be 0x226c17883a10746 0xc3c009812300b6))) (q (q (w 0x29c04040658696 0x2dc08c80910096 0xe741a7889b0176 0x544187801300ca) (w 0x29a032c34b027e 0xcbc06283d700ee 0x204446826504ba 0x1de1a481510696)) (q (w 0x1dc025808f0829 0x1941d384c90692 0x29c1eb404b82a2 0x16c44d8349066e) (w 0x2044468265065e 0x4c025839f075a 0x12e1a58151061e 0x19604b80dd03e6))))) (q (q (q (q (w 0xea41c880790125 0x1de1a58081053a 0xda03cc0350145 0x1c7201bc087010a) (w 0x12040394085916e 0x21a047c493010f 0x23c38e8087916e 0xebc17983a7008a)) (q (w 0x1254032830f094a 0x21c38c40458026 0x12941d780130e3a 0xbca043c49d00ca) (w 0x15e4112808f817a 0xebc2a286a10eb2 0x124c03980d30a7a 0x1254032830f094a))) (q (q (w 0x21e043849d0026 0x1fc42c819313d9 0x11624e8045010e 0x114014c1a30051) (w 0x1c74110844e808b 0x226c0338343116e 0x144403284a5075e 0xd0c1878013008a)) (q (w 0x12c1878495011e 0x12c20586f08097 0x102a025c495061e 0x1da033c495061e) (w 0x6cc0f440778a26 0x1dc17f80ab036a 0x11417081e100ba 0x1254179839f0742)))) (q (q (q (w 0xb8407d8013061e 0x125417983a1008a 0x21202ec013061e 0x1a8a001c6c70006) (w 0x129400180730a7a 0x2f402282270026 0x174187849505e6 0x19402580670de2)) (q (w 0x19c02e8017075e 0x1a8a022c0130096 0x19425283af044a 0x1512025c0730a7a) (w 0x12c364806b1306 0xc039853d002e 0xbcc1d380bd0de2 0xc3c25283af0026))) (q (q (w 0x1140fd849500ca 0xbca022c04503f2 0x40a1404b861e 0xe74022807880bb) (w 0x8c05140678742 0x1e600986fc80ef 0x3cc25c806705e5 0xe840514067861e)) (q (w 0xc3c4da4085873a 0x23e05a86ec810f 0x24a048c23b0dee 0x73440a8037011a) (w 0xd4025851d0122 0x21404380670652 0x1b1a01bc045006a 0x894227404580a2))))))) (q (q (q (q (q (q (w 0x12941d788b68097 0x1bf401bc03700ca 0x259c22740518026 0x19e1cd802c80cb) (w 0x21600884c90edd 0x124a043c4570925 0x2b2046c0010506 0x1bcc1bc832b083a)) (q (w 0x42048c4931302 0x20ec1ac871111b6 0x157c179858d07d6 0x24429a85610aba) (w 0x2084354863f0926 0x11c2048c08d0d8e 0x954429409380f6 0x33c51e84390372))) (q (q (w 0x173c226845e812f 0xd6433b815f0542 0x25c00883d103c6 0x28fc11783930672) (w 0x161c05784a50a0a 0xbdc1d780930b0a 0x2441ff87850852 0x1a9c31f868d0d0e)) (q (w 0x208409986a90d42 0xb1c249834304f6 0x1bdc000808d0d8e 0x21e37e80870dfa) (w 0x27c176804d01a9 0x78c0b182330ac2 0x92c01d82330926 0xee37e849300f6)))) (q (q (q (w 0x28f414280130a59 0x5d2046c9270442 0x179c1ec82f30436 0xec046804d045e) (w 0x15841198493010e 0x256c0bf40918dfa 0x24e2b0804d08ee 0x24c057834500ad)) (q (w 0x8cc046804d0122 0x1bf4249827b0ac2 0x172c2a2404d8076 0x1c8400982d70e1e) (w 0x21c37e804d0a76 0x157414640138076 0x56401984370b0e 0xe6c01680c30212))) (q (q (w 0x8540db89db0676 0x2e413d891b0516 0x2642498011007a 0xe6401640338266) (w 0x162433f8273005b 0x11ea026c0b905fa 0xe6c01640578a6a 0xf9419d835906aa)) (q (w 0xf405c804d00ae 0x60c363402d8022 0x18fc46480330e3e 0x151434f86a90f16) (w 0x14ec01682d70e1e 0x11ea016c4930172 0x2e401685e70676 0xec00984930022))))) (q (q (q (q (w 0x4e00686fd010e 0x12043f482b70de5 0xce03980a2805b 0xee19d83b70ae9) (w 0x6ea026c16303b5 0x15e29c809500ea 0x19a023c081008d 0x21426489db063e)) (q (w 0x16e401740678022 0x21e11480cc805f 0x1bdc37680b502dd 0x11ec06581b0811b) (w 0xc7c1cb80c1017e 0x443b780670676 0x19e01a84c9098e 0x38a048c04907c9))) (q (q (w 0x1b1c00e86f700ce 0x212c0484067811a 0x2d4033408d8dfa 0x1112033c6f70dda) (w 0x1d403b40918712 0xfd4063407580da 0x1bc1d3802707a6 0xddc203807505e6)) (q (w 0x8e01180d1066e 0x6dc3cf811f0121 0x110428e84a5006e 0x1ca013c32900e6) (w 0xe4043833b00ae 0xec40bf40378452 0x122c01386ee8073 0x3424486fb0902)))) (q (q (q (w 0x9e1e482250dee 0x9c01ac03501c5 0x414140278dee 0x9c039c6f100af) (w 0x1612013c6ed00ce 0x42c183bb0072 0x9c37e884b0092 0xcec09d88be804f)) (q (w 0x10425280a900d2 0x176c3ac861b097a 0x1aa435083af049e 0x21fc17c81b70336) (w 0x14fc273854f0a8a 0x8c01b86f30dd6 0x1bdc00684890df6 0x9c363801d0252))) (q (q (w 0xd43768067044a 0x74000808d0dee 0x1bdc04780270d8e 0x22400080468047) (w 0x43df40238046 0xd6363802783f6 0x4201bc0570d8d 0x400481df02ba)) (q (w 0x26437686fd003a 0xca011c023006a 0x12ec179839d0902 0x1c42c18585139a) (w 0x212c00084890df6 0x12ca011c0230dee 0x22ea019c0230002 0xcc08b808103f2)))))) (q (q (q (q (q (w 0xb437740238046 0xce00986ec805b 0x23a418080358046 0xe426180348073) (w 0x10624986ec8073 0x132023c0230686 0x7cc02380b311da 0x1bdc25a853b116a)) (q (w 0x12601180390a92 0x13600080111009 0x1340a4830d0dd9 0xe437b80230de2) (w 0x1bf201cc02b0092 0x1b1c0238001004a 0x28ac0fe86ee804b 0x14ec24580470686))) (q (q (w 0xe401282270046 0x1bf2012c6c70dee 0x560238981002a 0x2c19180a5007d) (w 0x183c02180db0032 0x1e6435c82a70806 0x264409284830f36 0x5425a8549044e)) (q (w 0x4ac035848b021e 0x8c37b83bf004a 0xdc378400b8072 0x662dc801e802b) (w 0xf6400c872311bd 0xd437886fd11be 0xfc437940198016 0x12043b286f10dde)))) (q (q (q (w 0x1adc3438015094e 0x6411389910916 0x8c37b80390016 0x1bec03c800b81d6) (w 0x1bdc005808e802b 0x21dc125805c8033 0xe2419483d707f2 0x1abc3c581510a76)) (q (w 0x7fc02d82270fa2 0x8c00580190696 0x7e07986f7002a 0x6600580d90031) (w 0x21200fc01f0d8d 0x35c4104025863e 0x89c40786b50f0e 0x8c00f80990032))) (q (q (w 0x1bdc00a84b50016 0x1bb2005c4a901d6 0x124c00586fd005e 0x8a00ac6fb0046) (w 0x16436040198082 0x223443b8a17065a 0x26cc125826304ca 0x16fc27280830572)) (q (w 0x1bcc19983ff0062 0x68c24586ef03fa 0x152429d86f7097e 0x11e400a83bd0046) (w 0x7e37d800b0032 0x270405085d312f5 0x1d64343847d08ba 0x1bdc35f86c30e96))))) (q (q (q (q (w 0x632017c0230a92 0xc634c89ab0496 0xc4360802f13b1 0x14ec24586ef040a) (w 0x1092017c6f70046 0x1bcc04e88b708ba 0xef401186f7005e 0xc61028030805f)) (q (w 0x1b1c0048981005d 0x5600a856d003e 0xed200fc0790df5 0x14428f402f8016) (w 0x2c23c834b0896 0xd637d80f30652 0x208435087590075 0xd43768085044a))) (q (q (w 0x8c2a486fb01ae 0x1cc079831f003e 0x6437b84890686 0x122401486fa8033) (w 0x6600c800b0dee 0x6437b84890029 0x7e37880158686 0x540394029805e)) (q (w 0x131c0048794806b 0x5437880190016 0x15b4019400b806a 0x2e01480230016) (w 0x5600f802f0dd9 0x1ad43c3800d0059 0x89436389910916 0x2c009849302ba)))) (q (q (q (w 0x5400c80230dee 0x4426381e28017 0x8da006c00b0272 0x1bc02983a70672) (w 0x560fc80048027 0x2a00cc2af0015 0x114c005401f898a 0xa6237800a8047)) (q (w 0x2a016c4670015 0x15bc005402f8136 0xd6506800a8067 0x2a01bc5cd0015) (w 0x20040054039835a 0xfe18d800a8077 0x2a020c43d0015 0x103c00540438526))) (q (q (w 0x1261d5800a808f 0x2a026c18f0015 0x17c00540518272 0x6e00d800a80a7) (w 0x12005c2ff0015 0x8401b40578012 0x40403d87590dd6 0x7cc41086ed0d42)) (q (w 0x15c19d800b000a 0xa2002c34300e6 0x8601a82f3005e 0x2c1ac806d0069) (w 0xa403684908053 0x15c009833b0016 0x4e002807b0072 0xbe01c806f0ef1)))))))) (q (q (q (q (q (w 0x8a406480b100a9 0x14419d800b0052 0x1fc0fd885913da 0x1bf4002802f0026) (w 0xcec0054005802a 0x213a002c0050086 0xdf4152400b8002 0x7436340138072)) (q (w 0x76002802b002b 0x7403e80011009 0x140188a2a803b 0xb3c4e040298a76) (w 0x1b1c377806b08d2 0x198c34386f10052 0x1abc35a86b70f16 0x12411380051322))) (q (q (w 0x4c379402983f2 0x1b1c481800700c2 0x1e2c29d85490002 0x229435a86630d5e) (w 0x1401486f10792 0x1e0fc8049044e 0xa400380630331 0x14401940078dfa)) (q (w 0x220435082270e96 0xf2403580031042 0x1bc400b86c70292 0xe0028039000e) (w 0x2040f680010869 0x7400a800303f2 0x12c3764003800a 0x1c72003c0050016)))) (q (q (q (w 0x7ec002800700ca 0x6bc06440078016 0x4e0fd808b0f7e 0x1c009805108a1) (w 0xe00e80030016 0x9c00280530029 0x410740038006 0xa002c00303f2)) (q (w 0x11c0274007890a 0x1bb2005c04312b6 0x3c0064013800a 0x1b1c009815d03ea) (w 0x8c01d821a801b 0x7c1f583d905e6 0x3e001800d0dfa 0x10c00780010081))) (q (q (w 0x86a006c00d0dfa 0x54001800d0036 0xb41ac400d800a 0x2e40f185870676) (w 0x3e01e80430022 0x36003800d0df5 0x13403d893d0041 0x14400c803f063e)) (q (w 0x400481de802b 0x1b2a004c00f0022 0x1c4005400f890e 0x1bec00686fd0002) (w 0x4c0ae8007800e 0x86a004c6c70012 0x2e0018009004a 0xc00480150435))))) (q (q (w 0x8a450082bc8023 0x11b2006c003001a 0x34375842f11f2 0x106c4b9824b0002) (w 0x6e40de863f0eb2 0x15143e986a90d42 0x4411081290a7a 0x1c00180130016)) (w 0x1b4400d800e8003 0xc0008009090a 0x140a48013008a 0x4e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h20 h44 h52 h58 h60 h64 h73 h84 h90 h91 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z1447,Z2389,Z3430⟩,⟨(R u90 Z485 90),Z1609,(R u60 (R u52 Z2649 52) 60),Z3758⟩,⟨(R u7 Z720 7),(R u37 Z1913 37),(R Z2856 u103 103),Z4001⟩,⟨Z1079,Z2258,(R Z3205 u122 122),Z1079⟩⟩,⟨⟨Z287,Z1514,Z2435,Z3581⟩,⟨Z558,Z1712,(R u101 Z2745 101),Z3859⟩,⟨Z759,Z2031,(R u57 Z2919 57),Z4108⟩,⟨(R u7 Z1149 7),(R u101 Z2310 101),(R Z3258 u123 123),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1541,Z2483,Z3620⟩,⟨Z602,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2786,Z3883⟩,⟨Z791,(R u121 (R u73 Z2109 73) 121),(R u57 Z3010 57),Z791⟩,⟨Z1202,Z2343,(R Z3315 u124 124),Z1202⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1582,Z2573,Z3708⟩,⟨Z678,(R Z1865 u116 116),Z2811,Z3974⟩,⟨(R u90 Z908 90),(R Z2193 u44 44),(R u121 Z3138 121),(R u90 Z908 90)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2367,Z3359,(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1475,(R Z2408 u39 39),Z3439⟩,⟨(R (R (R Z519 u3 3) u9 9) u27 27),(R Z1630 u64 64),(R u60 (R u52 Z2658 52) 60),Z3763⟩,⟨(R u71 Z733 71),(R u101 Z1936 101),(R u52 Z2866 52),Z4013⟩,⟨Z1099,Z2267,(R Z3210 u122 122),Z1099⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1525 u26 26),(R (R Z2460 u44 44) u64 64),Z3589⟩,⟨(R Z572 u44 44),(R Z1735 u33 33),Z2758,Z3864⟩,⟨Z770,Z2054,(R u57 Z2924 57),Z4138⟩,⟨(R u71 Z1165 71),(R u101 Z2320 101),(R Z3263 u123 123),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1550,Z2487,Z3645⟩,⟨Z628,Z1819,Z2792,Z3945⟩,⟨Z798,(R (R Z2140 u44 44) u58 58),(R u57 Z3106 57),Z798⟩,⟨Z1223,Z2348,Z3321,Z1223⟩⟩,⟨⟨Z440,Z1588,(R (R Z2588 u116 116) u122 122),Z3718⟩,⟨Z688,(R Z1870 u116 116),Z2824,(R (R Z3980 u20 20) u84 84)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2201,(R u121 Z3149 121),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2371,Z3382,(R u91 (R Z1388 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z1498 u89 89),Z2414,Z3469⟩,⟨(R u91 Z529 91),Z1636,(R u37 Z2703 37),Z3801⟩,⟨(R u71 Z742 71),(R u101 Z1940 101),Z2887,Z4057⟩,⟨Z1108,(R Z2275 u124 124),(R Z3234 u64 64),Z1108⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1532 90),Z2464,Z3604⟩,⟨Z588,Z1755,Z2768,Z3874⟩,⟨Z775,Z2064,(R (R u57 Z2929 57) u58 58),Z4149⟩,⟨(R u71 Z1172 71),Z2330,Z3298,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1557,(R u121 Z2516 121),Z3663⟩,⟨Z635,Z1831,Z2796,Z3956⟩,⟨Z803,Z2161,(R u57 Z3116 57),Z803⟩,⟨(R Z1231 u84 84),Z2354,Z3325,(R Z1231 u84 84)⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z1594,Z2594,Z3737⟩,⟨Z701,(R u101 Z1901 101),Z2834,(R (R Z3990 u20 20) u84 84)⟩,⟨Z1032,(R Z2220 u123 123),(R (R Z3179 u58 58) u64 64),Z1032⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2375,Z3388,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z261,Z1504,Z2424,Z3534⟩,⟨Z546,Z1654,(R u101 Z2734 101),Z3833⟩,⟨(R u71 Z749 71),Z2025,(R Z2908 u116 116),Z4073⟩,⟨Z1126,(R u37 Z2294 37),Z3245,Z1126⟩⟩,⟨⟨Z334,Z1536,Z2473,Z3615⟩,⟨Z596,Z1765,Z2780,Z3879⟩,⟨Z785,(R u121 Z2096 121),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z785⟩,⟨Z1184,Z2339,Z3305,Z1184⟩⟩,⟨⟨(R u71 Z369 71),Z1569,Z2541,Z3689⟩,⟨Z652,Z1846,Z2802,Z3964⟩,⟨Z809,(R Z2168 u122 122),(R u57 Z3124 57),Z809⟩,⟨(R u90 Z1331 90),Z2361,Z3337,(R u90 Z1331 90)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1603,(R (R Z2642 u116 116) u123 123),Z3752⟩,⟨(R u7 Z713 7),(R u37 Z1908 37),Z2841,(R (R Z3994 u20 20) u84 84)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2251,(R (R Z3184 u58 58) u64 64),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u91 (R u90 Z1421 90) 91),Z2382,Z3422,(R u91 (R u90 Z1421 90) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1469,Z2392,Z3433⟩,⟨Z493,Z1618,(R u52 Z2650 52),Z3759⟩,⟨(R u7 Z722 7),(R u101 Z1932 101),(R Z2858 u103 103),Z4002⟩,⟨Z1087,Z2260,(R Z3206 u122 122),Z1087⟩⟩,⟨⟨Z288,Z1515,Z2437,Z3585⟩,⟨(R Z568 u44 44),Z1723,Z2748,Z3860⟩,⟨Z761,(R Z2034 u39 39),(R u57 Z2920 57),Z4110⟩,⟨(R u71 Z1158 71),(R u101 Z2311 101),(R Z3259 u123 123),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1543 90),Z2484,Z3632⟩,⟨Z609,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2788,Z3885⟩,⟨Z794,Z2117,(R u57 Z3011 57),Z794⟩,⟨(R Z1205 u20 20),Z2345,(R Z3316 u124 124),(R Z1205 u20 20)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u91 Z1584 91),Z2574,Z3710⟩,⟨Z681,Z1866,Z2815,Z3976⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R Z2194 u44 44),(R u121 Z3142 121),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2368,Z3372,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1494 u89 89),Z2409,Z3446⟩,⟨(R u91 (R u73 Z522 73) 91),(R Z1631 u64 64),(R u60 (R u52 Z2661 52) 60),Z3764⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z2869,Z4015⟩,⟨Z1100,(R Z2270 u124 124),Z3211,Z1100⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u90 Z1527 90),(R (R Z2461 u44 44) u64 64),Z3599⟩,⟨Z576,Z1749,Z2762,Z3866⟩,⟨Z771,Z2055,(R u57 Z2925 57),Z4142⟩,⟨(R u71 Z1167 71),(R u101 Z2322 101),Z3292,(R u71 Z1167 71)⟩⟩,⟨⟨Z360,Z1553,Z2488,Z3647⟩,⟨Z629,(R u52 Z1821 52),Z2793,Z3948⟩,⟨Z799,(R (R Z2141 u44 44) u58 58),(R u57 Z3110 57),Z799⟩,⟨Z1224,Z2349,Z3322,Z1224⟩⟩,⟨⟨Z453,Z1589,(R (R Z2589 u116 116) u122 122),Z3719⟩,⟨Z694,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2829 u39 39),(R (R Z3983 u20 20) u84 84)⟩,⟨Z1023,Z2205,(R u121 Z3150 121),Z1023⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2372,Z3384,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z185,Z1500,Z2415,Z3472⟩,⟨(R u91 (R u73 Z531 73) 91),Z1642,Z2722,Z3803⟩,⟨(R u71 Z745 71),Z1957,Z2889,Z4061⟩,⟨Z1120,Z2276,(R Z3235 u64 64),Z1120⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1533 90),Z2465,Z3610⟩,⟨Z591,(R (R Z1760 u66 66) u97 97),Z2770,Z3875⟩,⟨Z777,(R u57 Z2067 57),(R u121 Z2939 121),Z4154⟩,⟨(R u71 Z1174 71),Z2332,Z3299,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1562,(R u121 Z2519 121),Z3665⟩,⟨Z641,(R u52 Z1834 52),Z2797,Z3958⟩,⟨Z804,(R Z2164 u122 122),(R u57 Z3117 57),Z804⟩,⟨(R u57 Z1253 57),Z2356,Z3328,(R u57 Z1253 57)⟩⟩,⟨⟨(R u73 Z467 73),Z1595,Z2636,Z3739⟩,⟨Z702,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2836,(R (R Z3991 u20 20) u84 84)⟩,⟨Z1051,(R Z2221 u123 123),(R (R Z3180 u58 58) u64 64),Z1051⟩,⟨Z1394,Z2377,Z3390,Z1394⟩⟩⟩,⟨⟨⟨Z264,Z1508,(R Z2430 u103 103),Z3545⟩,⟨Z547,Z1655,(R u101 Z2736 101),Z3837⟩,⟨(R u71 Z751 71),Z2026,Z2909,Z4074⟩,⟨(R u7 Z1137 7),Z2299,Z3251,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u90 Z1537 90),Z2479,Z3616⟩,⟨Z597,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2781,Z3880⟩,⟨Z787,(R u121 (R u73 Z2100 73) 121),(R u60 (R u57 Z3000 57) 60),Z787⟩,⟨Z1191,Z2340,Z3306,Z1191⟩⟩,⟨⟨(R u71 Z370 71),(R Z1579 u27 27),(R u52 Z2544 52),Z3690⟩,⟨Z675,Z1853,Z2804,Z3971⟩,⟨Z810,(R Z2169 u122 122),(R u121 Z3132 121),Z810⟩,⟨(R u90 (R Z1335 u89 89) 90),Z2362,Z3339,(R u90 (R Z1335 u89 89) 90)⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z1606,(R (R Z2644 u116 116) u123 123),Z3753⟩,⟨(R u7 Z714 7),(R u37 Z1910 37),Z2843,(R (R Z3995 u20 20) u84 84)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2253,Z3186,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z2383,Z3424,(R u91 (R u90 Z1423 90) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1470,Z2394,Z3434⟩,⟨Z500,(R Z1628 u64 64),(R u60 (R u52 Z2652 52) 60),Z3760⟩,⟨(R u7 Z723 7),(R u101 Z1933 101),Z2859,Z4005⟩,⟨Z1089,Z2262,(R Z3207 u122 122),Z1089⟩⟩,⟨⟨Z293,Z1516,(R (R Z2456 u44 44) u64 64),Z3586⟩,⟨(R Z569 u44 44),Z1726,Z2753,Z3861⟩,⟨Z764,Z2049,(R u57 Z2921 57),Z4112⟩,⟨(R u71 Z1161 71),(R u101 Z2313 101),(R Z3260 u123 123),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1544 90),Z2485,Z3635⟩,⟨(R (R Z625 u5 5) u9 9),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2790,Z3939⟩,⟨Z795,Z2135,(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64),Z795⟩,⟨Z1212,Z2346,Z3318,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R u91 Z1585 91),Z2577,Z3713⟩,⟨Z682,(R Z1867 u116 116),Z2817,Z3978⟩,⟨(R (R (R Z942 u3 3) u20 20) u27 27),(R Z2195 u44 44),(R u121 Z3143 121),(R (R (R Z942 u3 3) u20 20) u27 27)⟩,⟨(R u91 Z1373 91),Z2369,Z3373,(R u91 Z1373 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1495 u89 89),Z2411,Z3454⟩,⟨(R u73 Z523 73),(R Z1632 u64 64),(R u60 (R u52 Z2664 52) 60),Z3776⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),(R u52 Z2872 52),Z4050⟩,⟨Z1101,(R Z2273 u124 124),(R Z3232 u64 64),Z1101⟩⟩,⟨⟨(R u7 Z304 7),Z1530,Z2462,Z3601⟩,⟨Z579,Z1750,Z2764,Z3868⟩,⟨Z772,Z2056,(R u57 Z2926 57),Z4143⟩,⟨(R u71 Z1169 71),Z2325,Z3293,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1555,(R u57 Z2493 57),Z3658⟩,⟨(R u73 Z631 73),(R u52 Z1824 52),Z2794,Z3951⟩,⟨Z801,(R (R Z2143 u44 44) u58 58),(R u57 Z3111 57),Z801⟩,⟨Z1228,Z2351,Z3323,Z1228⟩⟩,⟨⟨Z455,(R u91 Z1590 91),(R (R Z2591 u116 116) u122 122),Z3722⟩,⟨Z697,(R u101 Z1891 101),(R Z2831 u39 39),(R (R Z3984 u20 20) u84 84)⟩,⟨Z1028,(R Z2217 u123 123),Z3158,Z1028⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2373,Z3385,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z1502,Z2418,Z3481⟩,⟨(R u91 (R u73 Z535 73) 91),Z1651,(R u101 Z2729 101),Z3820⟩,⟨(R u71 Z746 71),Z2011,(R Z2906 u116 116),Z4063⟩,⟨Z1121,(R u37 Z2278 37),(R Z3236 u64 64),Z1121⟩⟩,⟨⟨(R u71 Z330 71),Z1534,Z2468,Z3613⟩,⟨Z593,(R (R Z1761 u66 66) u97 97),Z2771,Z3876⟩,⟨Z778,(R u57 Z2070 57),(R u121 Z2940 121),Z4156⟩,⟨(R u71 Z1175 71),Z2335,Z3300,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1563,(R u121 Z2525 121),Z3666⟩,⟨(R u73 Z644 73),(R u52 Z1837 52),Z2798,(R (R Z3960 u20 20) u84 84)⟩,⟨Z805,(R Z2166 u122 122),(R u57 Z3118 57),Z805⟩,⟨(R u90 Z1325 90),Z2358,Z3331,(R u90 Z1325 90)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R u91 Z1597 91),Z2639,Z3742⟩,⟨Z703,(R u37 Z1906 37),Z2837,(R (R Z3992 u20 20) u84 84)⟩,⟨Z1058,(R Z2222 u123 123),(R (R Z3181 u58 58) u64 64),Z1058⟩,⟨(R u60 Z1413 60),Z2379,Z3394,(R u60 Z1413 60)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z1509,(R Z2432 u103 103),Z3548⟩,⟨Z549,Z1657,(R u101 Z2738 101),Z3854⟩,⟨Z754,Z2028,(R Z2910 u116 116),Z4077⟩,⟨(R u7 Z1139 7),(R u101 Z2304 101),Z3253,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z338 7),(R u90 Z1538 90),Z2480,Z3618⟩,⟨Z598,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2783,Z3881⟩,⟨Z788,(R u121 Z2102 121),(R u60 (R u57 Z3001 57) 60),Z788⟩,⟨Z1196,Z2341,Z3310,Z1196⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u91 Z1580 91),(R u52 Z2553 52),Z3692⟩,⟨Z676,Z1855,Z2806,Z3972⟩,⟨Z833,Z2170,(R u121 Z3136 121),Z833⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2365,Z3351,(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u90 Z478 90),Z1607,(R (R Z2645 u116 116) u123 123),Z3754⟩,⟨(R u7 Z716 7),(R u37 Z1911 37),Z2850,(R (R Z3997 u20 20) u84 84)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2254,Z3198,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u91 Z1426 91),Z2385,Z3425,(R u91 Z1426 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1472,(R Z2404 u39 39),Z3437⟩,⟨(R (R (R Z514 u3 3) u9 9) u27 27),(R Z1629 u64 64),(R u60 (R u52 Z2655 52) 60),Z3762⟩,⟨(R u7 Z725 7),(R u101 Z1934 101),Z2863,Z4011⟩,⟨Z1098,Z2264,(R Z3209 u122 122),Z1098⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1520,(R (R Z2458 u44 44) u64 64),Z3587⟩,⟨(R Z571 u44 44),Z1729,Z2755,Z3863⟩,⟨Z768,Z2051,(R u57 Z2922 57),Z4134⟩,⟨(R u71 Z1163 71),(R u101 Z2316 101),(R Z3262 u123 123),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1545 90),Z2486,Z3641⟩,⟨(R u73 Z626 73),Z1818,Z2791,(R (R Z3940 u20 20) u84 84)⟩,⟨Z797,(R (R Z2138 u44 44) u58 58),Z3105,Z797⟩,⟨Z1217,Z2347,Z3319,Z1217⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R u91 Z1586 91),Z2586,Z3716⟩,⟨Z687,(R Z1869 u116 116),Z2821,Z3979⟩,⟨(R u91 Z961 91),Z2198,(R u121 Z3144 121),(R u91 Z961 91)⟩,⟨(R u91 Z1375 91),Z2370,Z3376,(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨Z159,(R Z1496 u89 89),Z2412,Z3458⟩,⟨(R u91 Z525 91),Z1634,Z2700,Z3778⟩,⟨(R u71 Z740 71),(R u101 Z1939 101),(R u52 Z2878 52),Z4053⟩,⟨Z1104,(R Z2274 u124 124),(R Z3233 u64 64),Z1104⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u90 Z1531 90),Z2463,Z3602⟩,⟨Z584,Z1752,Z2767,Z3873⟩,⟨Z774,Z2057,(R u57 Z2928 57),Z4145⟩,⟨(R u71 Z1171 71),Z2329,Z3294,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1556,(R u57 Z2497 57),Z3661⟩,⟨(R u73 Z632 73),(R u52 Z1830 52),Z2795,Z3954⟩,⟨Z802,Z2158,(R u57 Z3112 57),Z802⟩,⟨(R Z1229 u84 84),Z2353,Z3324,(R Z1229 u84 84)⟩⟩,⟨⟨Z458,(R u91 Z1592 91),(R Z2592 u122 122),Z3733⟩,⟨Z699,(R u101 Z1892 101),Z2833,(R (R Z3987 u20 20) u84 84)⟩,⟨Z1030,(R Z2219 u123 123),Z3178,Z1030⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2374,Z3386,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z1503,Z2420,Z3506⟩,⟨(R u91 Z538 91),Z1653,(R u101 Z2732 101),Z3823⟩,⟨(R u71 Z748 71),Z2022,(R Z2907 u116 116),Z4067⟩,⟨Z1125,(R u37 Z2291 37),Z3241,Z1125⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1535,Z2471,Z3614⟩,⟨Z595,(R (R Z1763 u66 66) u97 97),Z2773,Z3878⟩,⟨Z780,(R u121 Z2093 121),(R u121 Z2942 121),Z4160⟩,⟨Z1182,Z2336,Z3304,Z1182⟩⟩,⟨⟨(R u71 Z368 71),Z1568,(R (R Z2537 u81 81) u97 97),Z3670⟩,⟨(R Z649 u69 69),(R Z1840 u44 44),Z2799,Z3961⟩,⟨Z807,(R Z2167 u122 122),(R u57 Z3123 57),Z807⟩,⟨(R u90 Z1328 90),Z2359,Z3333,(R u90 Z1328 90)⟩⟩,⟨⟨(R u73 Z470 73),(R u91 Z1598 91),(R (R Z2641 u116 116) u123 123),Z3746⟩,⟨Z704,(R u37 Z1907 37),Z2839,(R (R Z3993 u20 20) u84 84)⟩,⟨Z1064,Z2250,(R Z3183 u58 58),Z1064⟩,⟨(R (R (R Z1415 u20 20) u26 26) u27 27),Z2380,Z3417,(R (R (R Z1415 u20 20) u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z1510,(R Z2434 u103 103),Z3550⟩,⟨Z552,Z1658,(R u101 Z2742 101),Z3858⟩,⟨Z758,Z2029,(R Z2911 u116 116),Z4106⟩,⟨(R u7 Z1145 7),(R u101 Z2307 101),Z3257,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u90 Z1539 90),Z2482,Z3619⟩,⟨Z599,Z1799,Z2784,Z3882⟩,⟨Z790,(R u121 (R u73 Z2106 73) 121),(R u60 (R u57 Z3002 57) 60),Z790⟩,⟨Z1197,Z2342,(R Z3313 u124 124),Z1197⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1581,(R Z2566 u58 58),Z3696⟩,⟨Z677,Z1859,Z2808,Z3973⟩,⟨Z864,(R Z2191 u44 44),(R u121 Z3137 121),Z864⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2366,Z3353,(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u90 Z482 90),Z1608,(R u52 Z2648 52),Z3756⟩,⟨(R u7 Z719 7),(R u37 Z1912 37),(R Z2855 u103 103),(R (R Z3998 u20 20) u84 84)⟩,⟨Z1076,Z2256,Z3200,Z1076⟩,⟨(R u90 Z1432 90),Z2388,Z3427,(R u90 Z1432 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
