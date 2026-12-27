import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1856964 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033663516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 99135754491495030974873608) (lf 3162371)) (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (lf 103915728511141) (lf 120960574849172) (lf 3440941)) (node (node (lf 30238247673875) (lf 15435874383) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 69825364418591) (lf 3539287)) (node (lf 2080595991) (lf 35738356244511) (lf 16712016101) (lf 11543085063))) (node (node (node (lf 78582687194285503361908741) (lf 117659019165736) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239724216359) (lf 5436448837) (lf 3482023)) (node (node (lf 11879587985) (lf 12885450816) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 122060220711062) (lf 3424567)) (node (node (lf 18143619768341) (lf 14362329174) (lf 18143619768341) (lf 18143619768341)) (lf 12282306713) (lf 6913024035) (lf 3375461)) (node (lf 35736342749209) (lf 1581121) (lf 15906676941) (lf 1105999))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 663631) (lf 3227927)) (node (node (lf 29139004497941) (lf 1597519) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605713) (lf 136904298930391) (lf 3522881)) (node (lf 32437539397651) (lf 1116998272919339160) (lf 1062977070777794724) (lf 3260783)) (node (lf 8265006124671624741008) (lf 581699) (lf 131407076245678) (lf 85772107743256))) (node (node (node (lf 42334217805837) (lf 15033860148) (lf 42334217805837) (lf 42334217805837)) (lf 32438613270563) (lf 5704933395) (lf 3178785)) (node (node (lf 99516339658901) (lf 1695816) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 1810525) (lf 3293515)) (node (lf 85837127663781805736280084) (lf 33538661785629) (lf 66527500755045) (lf 3539321)) (node (lf 24741763391493) (lf 125908377247941) (lf 1693423836756508760) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 10470015004) (lf 1597573) (lf 1597573)) (lf 125906229502117) (lf 647245) (lf 3227907)) (node (node (lf 1695903) (lf 548922) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 52232641470487) (lf 3178801)) (node (node (lf 47832447000599) (lf 1032271) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036711974) (lf 123160269275294) (lf 3178845)) (node (lf 10805829787) (lf 69823350956079) (lf 1117020816129425576) (lf 12214255623))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 7315628109) (lf 3383707)) (node (node (lf 1812127763) (lf 13893107776) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 48934106603545) (lf 3359035)) (node (node (lf 10330573015638421454856) (lf 1835134) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12953493657) (lf 55531981545509) (lf 3506533)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 15906480301) (lf 14362001415))) (node (node (node (lf 22541666164741) (lf 136350985551916) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 1712335) (lf 3408153)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 123709622493337) (lf 3211591)) (node (lf 10604478619) (lf 11584825526706189451290) (lf 13208364209916567371814) (lf 3482023)) (node (lf 6644129827) (lf 1630403) (lf 130857723101360) (lf 100065759117336))) (node (node (node (lf 918820095555379332) (lf 12080627764) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 51132995625029) (lf 3309863)) (node (node (lf 117110136316053) (lf 15301640264) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 123709890928845) (lf 3244369)) (node (lf 103914654638221) (lf 12953559221) (lf 66527500754985) (lf 3359103)) (node (lf 55528088969221) (lf 954875284410613892) (lf 1810621) (lf 94568469331996)))) (node (node (node (node (lf 1597587) (lf 11274764328) (lf 1597587) (lf 1597587)) (lf 8412526040113757855906) (lf 745539) (lf 3293443)) (node (node (lf 2214731785) (lf 1695802) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488437388) (lf 12617969311018801217558) (lf 3375413)) (node (node (lf 84023517438318590189256710) (lf 125358553464916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 1013431976714764448) (lf 3211615)) (node (lf 10671579287) (lf 69823216705591) (lf 7449960491) (lf 12885426183))) (node (node (node (lf 73735) (lf 11543199788) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 14832738501) (lf 3162383)) (node (node (lf 84672462880915) (lf 125357211287616) (lf 84672462880915) (lf 84672462880915)) (lf 16040452263) (lf 66526426865737) (lf 3522875)) (node (node (lf 10805780631) (lf 136354877866086) (lf 10805780631) (lf 10805780631)) (lf 16711590041) (lf 13134568224772871192612) (lf 3457383)) (node (lf 123705863954585) (lf 11806492703664705503264) (lf 15906480301) (lf 15301640199))) (node (node (node (lf 40133852274697) (lf 105565196386356) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 1712209) (lf 3522841)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 11879686289) (lf 1117012018962530456) (lf 3408201)) (node (lf 18143888236557) (lf 35738222026797) (lf 131407277777063) (lf 3539315)) (node (lf 1351717) (lf 55531042054213) (lf 811059) (lf 13087473688))) (node (node (node (lf 647185) (lf 13087719478) (lf 647185) (lf 647185)) (lf 26941055131685) (lf 12544182333624451366932) (lf 3424553)) (node (node (lf 117110136283269) (lf 14227767375) (lf 117110136283269) (lf 117110136283269)) (lf 11363464594523139899412) (lf 15101304989) (lf 3424597)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 57731139051561) (lf 3539327)) (node (lf 55528894275589) (lf 98530627489893313900199942) (lf 70927023595583) (lf 105563585773596)))) (node (node (node (node (lf 1409359877) (lf 11274879016) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855876) (lf 1695949) (lf 3416479)) (node (node (lf 5436088337) (lf 15301640250) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 122060287959238) (lf 3506485)) (node (node (lf 118209782145171) (lf 15034138710) (lf 118209782145171) (lf 118209782145171)) (lf 16711606453) (lf 6913040483) (lf 3342687)) (node (lf 14966841503) (lf 69823216672799) (lf 59930162339885) (lf 589831))) (node (node (node (lf 1122439) (lf 11543314476) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 14832738445) (lf 3293455)) (node (node (lf 29139004465171) (lf 589891) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622125) (lf 12691900403601495359512) (lf 3375425)) (node (lf 14563942553) (lf 16711491737) (lf 129757943210180) (lf 3309933)) (node (lf 123708011454621) (lf 12953559201) (lf 69826438291503) (lf 16643981319))) (node (node (node (lf 79791760605864921497911300) (lf 12080242740) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15637815465) (lf 14027432081) (lf 3326235)) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 6241869851) (lf 3162443)) (node (lf 33537319477269) (lf 33539064438813) (lf 1071984270166769830) (lf 3424633)) (node (lf 29140078338083) (lf 46734412128261) (lf 1693423836756508760) (lf 116558433779736))) (node (node (node (lf 9961593105864873607174) (lf 116560447045686) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416805) (lf 119311307415701) (lf 3195179)) (node (node (lf 7822230218758660702340) (lf 1835087) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11363464594523139899412) (lf 1008927826794610844) (lf 3359063)) (node (lf 2214846491) (lf 864795044384964764) (lf 128108608659625) (lf 10469212167)) (node (lf 99517413499043) (lf 1035941177349128326) (lf 14093889002892771967038) (lf 10469629980))))) (node (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 99135754527523827993837576) (lf 3187075)) (node (node (lf 1302663) (lf 136351656640566) (lf 1302663) (lf 1302663)) (lf 103915728511117) (lf 990910679573102740) (lf 3457325)) (node (node (lf 47830433718291) (lf 15436734566) (lf 47830433718291) (lf 47830433718291)) (lf 103366241058964) (lf 12913148743045081579550) (lf 3227993)) (node (lf 4228112407) (lf 69823350956091) (lf 15638241449) (lf 11543830572))) (node (node (node (lf 10000375941) (lf 15033761832) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 6241787981) (lf 3514795)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 1777753) (lf 3473719)) (node (node (lf 13745439023113) (lf 15302656100) (lf 13745439023113) (lf 13745439023113)) (lf 16711606441) (lf 106993846205060452603936802) (lf 3391845)) (node (lf 18143888220177) (lf 70922862583857) (lf 15906676909) (lf 1695879))) (node (node (node (lf 13745036271621) (lf 15033794604) (lf 13745036271621) (lf 13745036271621)) (lf 10920688686960707141640) (lf 647239) (lf 3277079)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 123709622509721) (lf 3547567)) (node (lf 50031738724379) (lf 1116998272785121432) (lf 1892455) (lf 3285391)) (node (lf 2617548835) (lf 680003) (lf 16040927409) (lf 92369177608216))) (node (node (node (lf 112710479093893) (lf 125356405981236) (lf 112710479093893) (lf 112710479093893)) (lf 58827831877675) (lf 6107619411) (lf 3277089)) (node (node (lf 117108525703317) (lf 14227767368) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 51133398294557) (lf 3342667)) (node (lf 85837127663780156267462668) (lf 11658617006051033448476) (lf 57731273498697) (lf 3187075)) (node (lf 55528357437477) (lf 117111747289221) (lf 16712016089) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 94569274638376) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 630851) (lf 3252619)) (node (node (lf 1695919) (lf 1597498) (lf 1695919) (lf 1695919)) (lf 8707655931444491223180) (lf 52232641372183) (lf 3244337)) (node (node (lf 47832446984211) (lf 1695870) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036711958) (lf 122609909481630) (lf 3195229)) (node (lf 10805829783) (lf 69823350956063) (lf 7449976939) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 11275321384) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 14027432133) (lf 3178761)) (node (node (lf 5570256915) (lf 116561118134336) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 66526426882121) (lf 3391803)) (node (node (lf 10330573015638421438472) (lf 126459138850916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16711688373) (lf 13134568226422340206660) (lf 3539301)) (node (lf 10625473221738958618640) (lf 11806492703664705601584) (lf 15906676941) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 11543756844) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331913224) (lf 1695943) (lf 3424537)) (node (node (lf 29139004465157) (lf 1835075) (lf 29139004465157) (lf 29139004465157)) (lf 12953460911) (lf 136903762026649) (lf 3227975)) (node (lf 10604470418) (lf 11584834533905444192282) (lf 13208337187768711561254) (lf 3359091)) (node (lf 11208532131) (lf 1613893) (lf 130857454665904) (lf 10201022488))) (node (node (node (lf 918828891648401540) (lf 12214288438) (lf 918828891648401540) (lf 918828891648401540)) (lf 11678351531) (lf 46734814781461) (lf 3326247)) (node (node (lf 99516339626117) (lf 15435874376) (lf 99516339626117) (lf 99516339626117)) (lf 3959840787) (lf 15101305045) (lf 3342673)) (node (lf 103914386137229) (lf 106115557073053) (lf 57731273269289) (lf 3383707)) (node (lf 29140078338053) (lf 1026932878448541828) (lf 15906611389) (lf 98966515908636)))) (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 876611) (lf 3326211)) (node (node (lf 3288473609) (lf 14227767354) (lf 3288473609) (lf 3288473609)) (lf 1433647) (lf 12617996333166656798742) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 126458065109076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953510069) (lf 1013431976714698912) (lf 3244383)) (node (lf 12819095707) (lf 69823216705583) (lf 7181459499) (lf 12886007872))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (lf 127005875314855) (lf 15906480325) (lf 3211535)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 48933972287513) (lf 3195197)) (node (node (lf 14563877015) (lf 15436071014) (lf 14563877015) (lf 14563877015)) (lf 12953395353) (lf 13134568226422339960868) (lf 3539303)) (node (lf 106113677893785) (lf 11806492703664571285536) (lf 1957999) (lf 15301927012))) (node (node (node (lf 40134926016521) (lf 12080144436) (lf 40134926016521) (lf 40134926016521)) (lf 15637749927) (lf 1513254010252525640) (lf 3195163)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 12953460905) (lf 1117015867454570648) (lf 3457353)) (node (lf 51129505521691) (lf 35738222026781) (lf 128108608413863) (lf 3252619)) (node (lf 24741763391523) (lf 46734143692805) (lf 679987) (lf 10201137176))) (node (node (node (lf 385055) (lf 12214403126) (lf 385055) (lf 385055)) (lf 59926672416811) (lf 12544200348022960848916) (lf 3457321)) (node (node (lf 6641530511650192507012) (lf 14228774996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136125476) (lf 14832804045) (lf 3473749)) (node (lf 8117414155484147122316) (lf 12685058221) (lf 66527500509225) (lf 3277185)) (node (lf 95119098552483) (lf 98531217785703672605851654) (lf 1720445434923434078) (lf 10469531676)))) (node (node (node (node (lf 2483101701) (lf 11274936360) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 1679555) (lf 3424517)) (node (node (lf 5436219409) (lf 15435874362) (lf 5436219409) (lf 5436219409)) (lf 3154468903) (lf 999917878962077846) (lf 3522869)) (node (node (lf 6715326495144419672198) (lf 125358687682646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953510057) (lf 7181475939) (lf 3514795)) (node (lf 1318945) (lf 106115691372719) (lf 1639370194860933196) (lf 1105992))) (node (node (node (lf 1237127) (lf 11543371820) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 15906480269) (lf 3326223)) (node (node (lf 46731190509587) (lf 1597512) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622121) (lf 123709622509781) (lf 3408193)) (node (lf 7969714099905612644488) (lf 864791196094234776) (lf 129757943210148) (lf 3342701)) (node (lf 123705863905425) (lf 106115557105825) (lf 13503516619794991923246) (lf 16644104312))) (node (node (node (lf 1155085) (lf 13893009460) (lf 1155085) (lf 1155085)) (lf 8560081976655523119240) (lf 15101206673) (lf 3391773)) (node (node (lf 117108525670547) (lf 1032259) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 6376087579) (lf 3195211)) (node (lf 51129505521685) (lf 35738221977645) (lf 127558852591782) (lf 3449251)) (node (lf 55528357404707) (lf 55531042021381) (lf 206716776947816) (lf 117657945423896))) (node (node (node (lf 1187975) (lf 117659958689846) (lf 1187975) (lf 1187975)) (lf 59927477755949) (lf 120960776315076) (lf 3244331)) (node (node (lf 7822230220957683957892) (lf 1835215) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136010772) (lf 1826911) (lf 3408215)) (node (lf 2214846487) (lf 1564735) (lf 16712016103) (lf 10470088732)) (node (lf 125905692565667) (lf 40136939708425) (lf 1720444884026638398) (lf 13892812828))))) (node (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 99135754527527676485877768) (lf 3195139)) (node (node (lf 1433735) (lf 12214845494) (lf 1433735) (lf 1433735)) (lf 103915460010125) (lf 1761367) (lf 3522861)) (node (node (lf 30238650343447) (lf 16643981391) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 105785658223678075989245982) (lf 3359067)) (node (lf 6375596055) (lf 35738356211759) (lf 136904835899561) (lf 12080021511))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 7315529805) (lf 3522821)) (node (node (lf 1543675923) (lf 12885491776) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122169894) (lf 48934106603593) (lf 3506487)) (node (node (lf 10330573015638421454868) (lf 15436873830) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 16711606425) (lf 1876069) (lf 3424613)) (node (lf 35736342732825) (lf 35738221944865) (lf 1941709) (lf 14227767303))) (node (node (node (lf 22541129293829) (lf 125355869110316) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331929636) (lf 778319) (lf 3326231)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 11215841098488869093392) (lf 136903762043033) (lf 3178821)) (node (lf 10404368998033204142098) (lf 11584834534455804051498) (lf 61029942616103) (lf 3309935)) (node (lf 2885984291) (lf 811075) (lf 130857723298000) (lf 94568200896536))) (node (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 58827831861283) (lf 5839151123) (lf 3211559)) (node (node (lf 99516071190661) (lf 14362001480) (lf 99516071190661) (lf 99516071190661)) (lf 3691405347) (lf 51132995575837) (lf 3178833)) (node (lf 85837127663781805736230924) (lf 106115557138605) (lf 57731273498665) (lf 3219847)) (node (lf 29139809902597) (lf 125907840311429) (lf 16712007896) (lf 10201579544)))) (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 745551) (lf 3260675)) (node (node (lf 927837191354318982) (lf 589882) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486540) (lf 12617996333166656897094) (lf 3260721)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 123710025179297) (lf 3277149)) (node (lf 12819112095) (lf 34638576148527) (lf 7315742763) (lf 475143))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 14832771277) (lf 3211529)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 48934106505241) (lf 3440955)) (node (node (lf 88520954929301) (lf 136354743648356) (lf 88520954929301) (lf 88520954929301)) (lf 12148088985) (lf 13134568226422340206628) (lf 3359079)) (node (lf 10625612834976808796176) (lf 11806492703664705601568) (lf 15906676909) (lf 1835015))) (node (node (node (lf 40134925950981) (lf 100067638165556) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 1827023) (lf 3473689)) (node (node (lf 46731190509573) (lf 1835203) (lf 46731190509573) (lf 46731190509573)) (lf 11879686313) (lf 136904298930329) (lf 3342663)) (node (lf 1286173) (lf 1548349) (lf 13208364209366475784230) (lf 3391859)) (node (lf 11476967587) (lf 46734412161093) (lf 129757943038128) (lf 105563317338136))) (node (node (node (lf 253969) (lf 105565330604086) (lf 253969) (lf 253969)) (lf 11678343330) (lf 12544200349672429731908) (lf 3375401)) (node (node (lf 117108525670533) (lf 16643981384) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 123709890928797) (lf 3375445)) (node (lf 8117288054694580748428) (lf 12953559213) (lf 66527500738633) (lf 3408255)) (node (lf 55528894341157) (lf 1630279) (lf 15839494332) (lf 100066027552796)))) (node (node (node (node (lf 873787397950718084) (lf 11274838056) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 876635) (lf 3350935)) (node (node (lf 5435957257) (lf 14362001466) (lf 5435957257) (lf 5435957257)) (lf 3288719403) (lf 122610110881991) (lf 3424565)) (node (node (lf 118208171548823) (lf 136353669906516) (lf 118208171548823) (lf 118208171548823)) (lf 12282405033) (lf 1013431976446263456) (lf 3277151)) (node (lf 14966579355) (lf 69823216705567) (lf 1941613) (lf 1105987))) (node (node (node (lf 319495) (lf 11543273516) (lf 319495) (lf 319495)) (lf 127005875298467) (lf 13758931085) (lf 3244303)) (node (node (lf 29138736029715) (lf 136352327729216) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 66526426865689) (lf 3309885)) (node (node (lf 10805780629) (lf 16644030584) (lf 10805780629) (lf 10805780629)) (lf 16711688361) (lf 130307766132901) (lf 3178861)) (node (lf 123705863938201) (lf 12953575613) (lf 69826438324327) (lf 15435874311))) (node (node (node (lf 40134926082057) (lf 13087703092) (lf 40134926082057) (lf 40134926082057)) (lf 11879653541) (lf 1513254010252525584) (lf 3244315)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 11879653521) (lf 1117015867454554264) (lf 3490121)) (node (lf 51129237069845) (lf 33539064504365) (lf 130857454854342) (lf 3375481)) (node (lf 29139809902627) (lf 55530236715013) (lf 203416228479026) (lf 10201194520))) (node (node (node (lf 647199) (lf 12214460470) (lf 647199) (lf 647199)) (lf 59926403964965) (lf 12544200349672429617172) (lf 3506473)) (node (node (lf 7822122132367603810436) (lf 14362001487) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136125460) (lf 14832803997) (lf 3490133)) (node (lf 8117414157133615890572) (lf 12685058205) (lf 15638257893) (lf 10200743943)) (node (lf 99517145063587) (lf 98531217821735768159698950) (lf 1720445434923434046) (lf 13087506460)))) (node (node (node (node (lf 2483200005) (lf 13892911144) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 13826097346) (lf 3449251)) (node (node (lf 82209907429036952849055752) (lf 16643981370) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468971) (lf 122060287959190) (lf 3359031)) (node (node (lf 7896026205551489900678) (lf 126458199326806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953510041) (lf 6778806307) (lf 3195235)) (node (lf 18144022470681) (lf 106115691372703) (lf 1639370194860736556) (lf 647175))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 8707854109071898083468) (lf 3457297)) (node (node (lf 46732801122323) (lf 647235) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605737) (lf 136903762043093) (lf 3440961)) (node (lf 1269787) (lf 1116998272919437480) (lf 127558718357668) (lf 3211631)) (node (lf 123708011454617) (lf 869299194305052832) (lf 13503584176538449985582) (lf 1032199))) (node (node (node (lf 24740957921293) (lf 116560312827956) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 5839167571) (lf 3490077)) (node (node (lf 117110136283283) (lf 1597566) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 6107586587) (lf 3244363)) (node (lf 51131384602653) (lf 35738221977629) (lf 130857387475110) (lf 3473785)) (node (lf 55528894275619) (lf 97926681079912863791333380) (lf 206716776947800) (lf 15033630744))) (node (node (node (lf 1302673) (lf 15033876534) (lf 1302673) (lf 1302673)) (lf 90673421238057828838834188) (lf 120960776315028) (lf 3309867)) (node (node (lf 7822230220957885309060) (lf 15301640271) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12685058213) (lf 69825364451415) (lf 3473751)) (node (lf 4228128799) (lf 35738356244535) (lf 15638257833) (lf 11274616839)) (node (lf 125906229436579) (lf 99135754527527676485877828) (lf 70927023808577) (lf 116558702215196))))) (node (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 99135754527527676485861384) (lf 3219847)) (node (node (lf 1433759) (lf 12885426234) (lf 1433759) (lf 1433759)) (lf 130304812884133) (lf 52232775720983) (lf 3440943)) (node (node (lf 47830836387863) (lf 16644694136) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 123710025162911) (lf 3490139)) (node (lf 6375858207) (lf 69823350956087) (lf 16712016041) (lf 12080701492))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 6241755205) (lf 3547567)) (node (node (lf 1812111379) (lf 12885549120) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 66526426882133) (lf 3522871)) (node (node (lf 10330573011789929414664) (lf 16644833400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953493673) (lf 57731139264581) (lf 3457381)) (node (lf 35736342732817) (lf 70922862469153) (lf 1941677) (lf 14228185172))) (node (node (node (lf 40133315338245) (lf 126455380754476) (lf 40133315338245) (lf 40133315338245)) (lf 10920940888539839889416) (lf 909391) (lf 3375385)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 136904298930389) (lf 3342661)) (node (lf 10404369013426501148690) (lf 11584834534455804051482) (lf 13208364209916567371846) (lf 3342703)) (node (lf 2886000675) (lf 1614019) (lf 130857723297968) (lf 98966247473176))) (node (node (node (lf 774704907479523460) (lf 136351522422836) (lf 774704907479523460) (lf 774704907479523460)) (lf 10994736874783114616866) (lf 1744981) (lf 3227943)) (node (node (lf 117108257235077) (lf 1835080) (lf 117108257235077) (lf 117108257235077)) (lf 3691405331) (lf 1567303803656044572) (lf 3211601)) (node (lf 103914654638229) (lf 106115557138589) (lf 66527500755017) (lf 3416479)) (node (lf 55528894308389) (lf 125908377182341) (lf 1941693) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 876623) (lf 3285391)) (node (node (lf 3288473613) (lf 647226) (lf 3288473613) (lf 3288473613)) (lf 8707709974640019669132) (lf 12617996333166656897046) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 15034122324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973036613654) (lf 1013431976714764496) (lf 3342685)) (node (lf 14966595743) (lf 34638576148511) (lf 7449960547) (lf 1105978))) (node (node (node (lf 1105927) (lf 100067101294636) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 15906513101) (lf 3227913)) (node (node (lf 10403111059) (lf 15033958464) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 66526426882073) (lf 3506491)) (node (node (lf 10268893333) (lf 15301853284) (lf 10268893333) (lf 10268893333)) (lf 16711590057) (lf 13134550210374361710628) (lf 3408231)) (node (lf 123705863954589) (lf 96718788228421268288176160) (lf 130307497500845) (lf 1835143))) (node (node (node (lf 22541666230281) (lf 12080070708) (lf 22541666230281) (lf 22541666230281)) (lf 11342766245) (lf 1958095) (lf 3490073)) (node (node (lf 46732801187861) (lf 15301640259) (lf 46732801187861) (lf 46732801187861)) (lf 12953460909) (lf 1117015867454570708) (lf 3375433)) (node (lf 18143888236565) (lf 35738222026805) (lf 131407277777095) (lf 3424627)) (node (lf 93469629776035) (lf 55530505183301) (lf 811091) (lf 10201096216))) (node (node (node (lf 385041) (lf 12214362166) (lf 385041) (lf 385041)) (lf 1417261) (lf 12544200349672429731860) (lf 3408169)) (node (node (lf 117110136348821) (lf 1032264) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 15101305037) (lf 3391829)) (node (lf 8117414157133615939732) (lf 12953559197) (lf 66527500738601) (lf 3441023)) (node (lf 55528357404677) (lf 56630687899719) (lf 70927023726655) (lf 10469457948)))) (node (node (node (node (lf 1089541) (lf 13087604776) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 3391749)) (node (node (lf 3288604689) (lf 1835066) (lf 3288604689) (lf 3288604689)) (lf 3288719399) (lf 122610110881943) (lf 3473717)) (node (node (lf 118209782161559) (lf 14228111444) (lf 118209782161559) (lf 118209782161559)) (lf 12282405017) (lf 1013430876934635680) (lf 3318163)) (node (lf 14966579351) (lf 69823216672815) (lf 59930565189677) (lf 1597575))) (node (node (node (lf 581639) (lf 13087637548) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 15906611405) (lf 3260687)) (node (node (lf 46730922074131) (lf 12885934144) (lf 46730922074131) (lf 46730922074131)) (lf 26941189365801) (lf 66526426767385) (lf 3350935)) (node (lf 14563877013) (lf 16711688345) (lf 128108474179749) (lf 3244397)) (node (lf 123705863938193) (lf 12953559217) (lf 69826438324271) (lf 15436144742))) (node (node (node (lf 79790579942186610048679940) (lf 12080185396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15637749925) (lf 15101206733) (lf 3277083)) (node (node (lf 117108257235091) (lf 16643981379) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 6376104027) (lf 3539273)) (node (lf 51129237069837) (lf 33539064504349) (lf 130857454854310) (lf 3408249)) (node (lf 55528088969251) (lf 55531042086981) (lf 2039929) (lf 13892780056))) (node (node (node (lf 647215) (lf 13893025846) (lf 647215) (lf 647215)) (lf 33538393350181) (lf 121510599237829) (lf 3522857)) (node (node (lf 7822230220957885309074) (lf 14362992726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387137825643986964) (lf 14832738461) (lf 3539285)) (node (lf 1302559) (lf 12684992669) (lf 136904835916005) (lf 10201653272)) (node (lf 125905424130211) (lf 963883583311200390) (lf 1720445434923302974) (lf 10469572636)))) (node (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 1679437) (lf 3457285)) (node (node (lf 11879456909) (lf 1032250) (lf 11879456909) (lf 11879456909)) (lf 4228243495) (lf 118761685827734) (lf 3408183)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 16711688375) (lf 7181492323) (lf 3228003)) (node (lf 35736342749213) (lf 105565935485086) (lf 1941733) (lf 1695751))) (node (node (node (lf 1630343) (lf 116559775957036) (lf 1630343) (lf 1630343)) (lf 26940786663433) (lf 1695823) (lf 3211543)) (node (node (lf 15944596496389) (lf 1695811) (lf 15944596496389) (lf 15944596496389)) (lf 26941055115281) (lf 119311441764505) (lf 3473729)) (node (lf 32437673631771) (lf 1116992775226982552) (lf 129757741613220) (lf 3244399)) (node (lf 7084274890716363292816) (lf 565315) (lf 16040911023) (lf 1106046))) (node (node (node (lf 24740957888517) (lf 117659824472116) (lf 24740957888517) (lf 24740957888517)) (lf 32438747504683) (lf 6107603027) (lf 3522845)) (node (node (lf 86321931657349) (lf 647240) (lf 86321931657349) (lf 86321931657349)) (lf 3557187619) (lf 12765570287955625000986) (lf 3260747)) (node (lf 85835946946058649289785356) (lf 35738221912093) (lf 1908841) (lf 3506553)) (node (lf 29140078370853) (lf 97926681115943859833552900) (lf 206716307046488) (lf 125354526933016))) (node (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (lf 90673421238059478307602444) (lf 118761551593620) (lf 3391789)) (node (node (lf 1237015) (lf 15302516836) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 69825364451359) (lf 3490135)) (node (lf 6375612447) (lf 35738356244527) (lf 136904835915945) (lf 11275395112)) (node (lf 99517413531813) (lf 99135164195684672269221896) (lf 211114890559552) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p1856964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc497882b0b56299c29d8539040210ac5448378952712c4548c5670bbd2a3e2d5853894bb29742ee4a8d80ca05cc147813d04ba0d22293c4a7090a227c16e88dd121610745428527019e202449c8a3b0bda0ddc425890b0f7e23744ca86930c321d5c2ef855f1252115c47783f70b9a15cc2b68567105624bc499853b049a156a4cac97d05e620ac0e881ed132a24ba51dc8dd121628ea0d9c36f036617b4545c43b02e9149e46e890b083a16942934a8985a61732293c89f05ba2374485841d150a117425382f50d221a4c34c86290c32188c3a587570dea17542ef89dd0a4e157c1e58a878a7224ba542c90b11ba0d341ab83551012212c49c8a838b6217b2540ca5d0bc129fe1f0853e94fb078412546df86a20eaa307c4170c1e1b7a53dc0650521181e1718101020a000430286070c6601e453cc221071a0c2253bc055096e2984539812694eb17840928a738ebe29c638d864e94df15bc2ef875d0c4219cc537824b00aa23ba537c2bd06e6212a49dc7590c3a1af43aa86290d3a0da445b837310960af444f837510120bfc1a688db0f7a24243f28317110a0df44fb82e306160c240cd819f034e03fc1108079027624ec261810b124129b61d48a6b92ba192a534c35505ba25f24c1c1b11305299e2d58a6592162374531c9491251298625b85e0929325242f64a5f844a0c2252ec94105e9296e0198035061929662b282250489295e112856b048d295651e84310839294e4a082f294a313ac26384828df3032417d42198ed61be2108c211000e0862527c0a10119292e10581fb0029291e23d83e108390b5e3fa87fb10020b5c22b841c85af0b5c3fb856d100615cc3f388010abe292c3f88a47101229362fe85dc948f1fec3fa877b094612ac25b87ff0f82291c16a82c9011a141c08a849c948f291c2e64a4b85ae1fdc2b688030ae61f9c2af82d30b3e1732524c19b0759291e2d0841c948b06ec4f485cc84ab09542e642d78bb6177c40485fd0fe220043fb84a30ff61fd425884b70ffa1f0427581bd08f6145c215841c85970b5c165808c8db3116c28a46038c061b6420b44698baa11a42954a4385ba0d3c1794a418a3214b251fc7650c0928f62f68a3b8b4a107251cc09301220ec251bc58b0b1e14aa51ac1950a1128ce22e848e812b100c04a83fc946303242598a2f85ea28b62e984709417255417946f190ce079c49640458eb61bc2021c391061500660228a0b0086006402387d294571b6c20b4a1b81de286a514c09307651976311865c80330cb400c49cf93ea177200cc0930122011c00d801910ae273c190887313e21a4c30c86bb111a289e1a789f6944b21ac1aa882e94470b7444b4a218b3e22c250fc391116d28760718a1b89ea11f250cc34f0fdd1a0613f86810de1285e1a787ca942b0d6c1a788309427261c2384a1193a20eca507c9410bb5283629787270c421a5c17d4a0b808e2062504c373140f07e4181465b8ece196a502c3b31407274417d4a0186e627fe2d385ec93b70b344ed49fd8a1e145c0c781be93f716b43e249f98c421d724fbc37d075127d64af83b293e71a6c17b49f185b60bda4f7c5190ac214ba4f6c9550a5d27ae39387490de50aa6154818d011927a6164808c93cf188434b465f8c4e197a341c7490d05250e4a1872293cb1d9c39149e38b3e14ea4f0c94d0bd9277e0de813a93bb129c4e0c45d08e125e64e0880c8d831b044bc85da93b7169c2e64971840225c2329c7650ca519fe3b3867e93b3037405846818eb61a024ebc4751392177a4eac6190eae177a4e9c36d0bd927361ae89cd05e2274649f86ba939f0ccc45249cd86ba0ea233cc7650cf1272e23889c992961d5a462c8c50029271e19c8333116927163d388f301191c9613f85310d021d6c392488b91161e3c00a49c388ba11ca4e0c329065a204a4dfc331065a20a24dec2d30b9526ee3b483aa937315dc2f249b786fa259a4dac53f086217b24d9c30d1363258c33649af857a20e24d6c3910bed26ae18589a9824a269e34e876b0c8d269603c84170c661d9436d49a391d626862bd85e4933f13b423e499d8b0217924cdc4c7132313ac23e47698bea26443b446a78c4e1a9a4ccc0b1027a0d1a4cbc76b0ed126562c1853a83231d6c3ac40af832202bc08d4993857a06941d946a18eb61a824c8c76b0d71263e25788e48d37189c34d498d824e262e34989898ece19224c3c96d0d31261606b847c930706ec04649818e961752315c1d10a75016603c80590c621d8c315497f81de0c0a31dc6cd0c2b01e430a863a92fb077c179497b8d36177c4bcc6270ec125de2c0897092eb0f2c23845a38b46082429d4973856a17324b8c5a30a7525be0f382f292db188c37a496b89461304237845d11c90736148828d039a09b24b4c9630ea91cb63b5872c92cf0af411283a90612259635c89638ed61a724b0c3ad12bf1d644aec75b0d7905860b2816100be050409f895b800201e430287650c65256600089578c1618224aac69712a71d24393495185b60bd24a7c6270d812536279841c92971d9c377494989de10724a3c0b30605251600084170c121d4c36e46958c3a1a524a1c7670ead25063ab893f8ece1a4a49ec079058a18c43b18688836f06dc0d7808c927718cc31a86070c1618143208001043a043a49cc4f7083924de24785d30615) (ReplayFast.packedGroup 6 0x6dc48b894d083a227c23d8481156a128c05987e511de2a7c55c886905ba2a14565c97b05e92ae607783271012069445b4a9f91ba242c20e855f0ada2a3c4974a658336242c46e81b7122e253420e889f14ca221455b87e515720c4c18f8869126a0b745428a9f08f6120405982f50d2618643ab84a311de2b1e2b985de953f227c16e890b11ba06dc48b841d08660f844778a9f125e15cc25b880903ce03044bd82f695732374485841d036e245c4a6819b156e1f9411c88b7034a20244948aab098e0d0c0778375090210cc4f04a658472066c48588dd036e245c4a6841d060a29943f28ab7952e24a255ac47b026e120254bc4c9155529960cd890b11ba06dc48b894d083a047c53285e7152e20240d288b712520da419f8ab1898e2aae28b842b08f52a5e1ba8a9f067506560ca814a94c7019414749f993f219ca4aec6210ce524e64b485de91b71d542ef47bd854e09aa0dbc1b711dd1d2e4fa85e08c0f04ac092804f0c0d19c622e85df139211ba311c75b0ce1182e104830288d310d429f41b791ba242c20e8469125e16ac0db889f152e24d4305836906ea22dc31188088c9f15d429d462385fa14ec31185831055188e258874b0fca069406180550256193c31185750ebe2a4c499474b8abe0c5c196888510560b8c1be85df0eaa18a434e857514be24ca305c8dd12161074234892f0b56298a293c2e306fa089452f89b1049111a60db84690ada15c4555893488d3149c23489350e96182c25185e48e9711a449a81b711ba242c20e83310fca030c2d28ab68ddf2574338460b88d224d40db8aab0c1611a449a81b711ba242c20e889f03c6212c2d8831906620cac44287e5116e0df4558460b88d224d41e881b7157218643378a6506d20dcc45b832f10960cc441582bd0fca0154125460993aa2ae2234c3d1096211a430585df0eae1864377882b036e2374485841d0b4a18240f1884b06e60c0c2f680b309c211d2305c1d10c1312c42ef87570c321c8c1e885330b2a237448589090f7a236c20e841f0c12202449c8ab3036d11a625883d1036e2374485841d083e236c3de890908d2074430587570c321c8c30485331012165455a460b8962177a234c4b107a206dc46e890b083a107c44f88db0f7a242418a832d110a1f9417185df0eaa1d5c31486190e9611a4181837506e6202442580c30c1511a639186ef036e02cc17f847108ea173c2708469158316542f6493b86a62b1a305c7550eae18a430c874b0dde1c8c304847108ea07bc0ed85cf0ba6117c2308ac108d1149e1e88a97126a12c4532860b0c321d5c293460b836e157c44f893b0bbd182639186ef157214bc06680bb0b9e146c28e800108da1824271860b0dbb1b7420b493b8eb2187435e872306e6212c1ba880906d222dc1a6855f125224ec564882a92771d74310867306e6212c1ba880906d222dc0f182bd1572092c06680c3008224ea564c55f062a0cb42be88850fca24cc0d2851913de27dc13c852a958f06941d64a6591ba242c20e85a514c92b1655d846c958701fc1cf4ac18b2e251255fc3730bd92af623a8abb89c217b255cc6ef0e462a1a54bca97116e06dc46e890b083a227c18c8331065e22143f2882b06fa169455880c3156f202455ac93915670dd42f64ab180aa12cc532834d06ea0dcc404884b034a0af4536812a931326243774aaf8a662ab64f2866e95570cbc4154aa38a3214aa54bc1b711ba242c20e83690b4a298a546c117093d06de46e890b083a16940db46f590962a3440441b7913e2374485841d10d206dc49a8a85152e24bc16e86f5019e032440487e5127217b41bb884b03da0bcc34b86210e4e23bc1e88aab15461792555c84b03da157c5554a878a5e173c23846f5913e2374485841d10d206dc49a8a85152e24bc16e82f50d32188c37a8929150e179447782dd05ea1a5c3108727155a161c4154aad87a2157c0f38aab8a5e1464554c57b12652a9e22b8516950f178c54388ee954b0f444e04aa3899a24a2550c3d108e92a7e49c8a9986de17b254bca97036e24d4434889f05ba2374485841d05e61a44314869d153e202449c8a99016603243f281b3116e24a4266832513722214499833906fa297c4154a99925221a444f82dd152e0bcc0db8a9912692a7e434889f05ba2a5c17981b7126a033c4948a998d32188c37a88ef0b022a1e2f28a8709461304238845d12412a5e0db893503a22a562c0853a94cf12cc51ec0550255265646e890b1479149e2af85de836f23744858a67127221a444f82dd083a23bc0db89331526159c3aa87570c52186435486930a4e2a6445b834f14860bd40e880b3151a2654425452791ba242c20e85ab152a146449741b791de12c446e890b14ce24e44348527124206dc54b88b6950f0f2c1e88a86836f23744858939083a1efc54f85df0abe15cc494882b0b4a115c2e285cd0b7e0b540db808d0a0e144a54fc89f069e2374485893905ba10743aa87570c521864354869314860bd40e880b314762a34425897d03da20ac49785790a752a361bb8a8c953b03242384a9b86ee17b254cc8dd121624e454bc36f14792a5644f82dd11ba242c20e85950b5616c4542892f10960f440f68a0b0a55299e434889f05ba20241ab80cf05ea1a4c30c875711de12c453385de951315d429c4a6791ba242c20e855f0ada)) (q (ReplayFast.packedGroup 6 0x1d8c31240218d86008233bc6c30ced1a1636186848c7b1d6c31e461b8eb6186a31cc7670c7118463b386108d571d9c35546318e3618c2370c71b0dfd1b5638d86d4813b1d2404e46178e92185a369c7490e611a1e3a486d289bf1dac26f45d58ea2175231ec74f0ba918e63a685d48a471c7c29146358e3a148a26fc70509bd18c638384de882f1b8420b42a58d0e0a9204ec63d013901e631c80788c4b18c403c461f8c6a01e2010c6250041186e30d80208c2f187c01046118c2e0082000c6110001183630680008c27184c000416186b2058237ac0330de91b6e22386da8a3f0f1428f4671894e19c252ac3c714a926de1a889b680b300c402c4aef89522bba555c4e9155506ce27b81b294831584520404385c6010a117c035045d08ae01a822a821f00cc087422d806a08b2291c3c50a4516f622385bc87bb0efc1ee45bb888e16ea282c4450a09140e222850287bf0efc1ef40578062015a1fac03707e90fce01b83f287e300dc1f8445588821152229c44108a5044e0198112822300cc08843e9878e0fa208dc03b0235047601d811c846f00f411b4ab7956e243a284c44d0a110fae1e383ea8a17113428543f787920fda2e0c44f0b810fe61e483f8946b113451a40af807602ba578c5190a912bbe22e8109091d18de31b8078947f000451f863e8c8b191435b874695db042444a46058c0a0002575c225048d2ba62d9854895cf1d744a985328d631b0c3584ae58d221aa63b586a8855302841544ae38a5a174417b49818ed626024abc1450002255c32a46db882e16ec36d87650e792b864cb87548d1b1a343a1866295bf10dc21c828c95bb045c24d4a3b912228ea56dc7c303ce1f7a56cc42d086e172256bc56d0bbd2b5628084fd13492b3e567807895a712c44734ad18ada2062567c6310ec6198208ac1150a0e126a566c44d08921452565c21b061118de3a186368917122c2a54ac9896a1f72561c1e710892ae616d8a5e956f129c48c45a98b521722558c2db0ade079c54f49c988ba129c4e485dc95530bdc310824488d7173c235852e95471174237439d8b6617d21cdc39d0736023254bc1ed03be2092542c2cb0b9129be53785730ace209a537c8190ad223aa525c77f0ae61e6a523c44f0892172a522c45d092128ee3c7808c93ef03fc27d849c93d7081429d46018ec61804000462f8ea618ba4e4c9c908d9279e17a898708dd01a621c80688dc71b8c20b49e18a32159452c8aad0a592756095898b05e9259616e834f05e9258616d830c929b0d5c17a494992c217723acc37b0621148622e84a507a211c44f5852a8a3f147c29089448e470df417183a912ca187237ac1050202256a349c1e713e119ce1e88aa28c970bdc2e9846e8c43279c339461d82120c2a30cc3ef0a95154e3ad864a84d7242c46e81b7122e253420e889f125209ac49785ab07c2291c29c853f13c2120425184c70abe07441a68301126a21a416e8a9e84d724a431087e5121623740db8917129a107444f826b10d22a1451d855308fa266c251893511de2754349455391ba242c0db89171476278413589290c42253420e87bf0166187423d8aab07c610ac0b380f30a1e02b40c7850b093e0fe430c89350bca0ee42bf855313fa0cec56183108c3302cc48588dd0c42107413588ef10d2227c54282dd0fca12dc30c46518afa276a30ec26b10d2227c46e890b083a2a1416e8929036e245c25184c7126a23bc30cc9d5159509ae48588dd036e245c4a6841d113e09ac1a689e10b6210cc425848106b203bc404426b9252188448588dd036e245c4a6841d0f7e169422b894906d20dd41b9861908f611f455589fd07c60374180807f0142005413585cd0b92073c2a885c08c3306dc48b892911ba242c20e85a51292265449a86210fca0da445b837310960dd440484570dea253444f84a311de27542ef87570eb2186430e87230d7a0bfc24083cb0ca220ac0f18a6e8ca32b2418a85cd110a0ad44fb46278c4e19424cac2ff133518ce31980788e4f262c095462988561732310c90b11ba06dc48b894d083a188445b862912511a761f785190a8d18a60de8a968c43227c558886905ba06dc48b83a1148a20ac393892f03ce188452189350d22132c19286290bca221434e837d14be2aa2393cab1121623740db8917129a10743df85ab07c22784240853f01c6035c52583788c432ac44348a4510560e8448588dd036e245c4a6841d113e1efc0f38a430d2e188439389950bce24a422b84c9152e143c23d847d02ce04b44c181b107960de4163850b13de17342e4849f0a9e24ca522c8dd121606dc48b894d148a179c4ca4a45921623740db8917129a10743df892908ae132454b850f08fa04b40d88a450a1615f41fc849e9563242c46e81b7122e2534074847d099224a254fca530bbd29961e5840293ab06dc48b88dd121610742b68a9f07c224ba37ac19b121623740db8917129a107437a8935156224a237aca65105606dc48b88dd1216107455c843313c21bd4434836906ea0cb445b8809034a1f9237ac8dd121610740db891715720f8449788ef0ada10cc4f0834d129a227c566847d09462adc3f2869393aa0b7434986ab05ea0bcc06081d103da1bd255bc90b11ba06dc48b894d083a066c55b4acd91ba242c215819b129a11e428b892895732994415890b11ba) (ReplayFast.packedGroup 6 0x27dc486477b860a23443bd8af9102a1f5c588883c8ef72bcc3c1878f0ef61ddc58989a3934626da598c5ed0b622c5258fc39105c62c7c0214b2b8d7a154c53388ec964b2cc45998b2516552c861be82e3034a24ec35c86bd12c6154c5904b25964a0df406181a512761af42a98a67166a0dcc42b4b358186299c2f685b1002600443834b3390ba0dcc57e4b318f8e0dcc597c5ed0b622cb600980110ea12cae4278373165317b42d88b27802600444454b258fd60dcc2f685b11647004c008871e9643030c09581250092013c46588f9163f2c0c1844b1d9342244a57ec5ed0b621dae009876a95f32bf457c880d1022203c3f3882916360cac4094b1b8f860b8c1be893b0d72258c30e8b0d904213044114af995fa234457c8849105a1f144178b0d15ff1fa42518af3136d2be657e88d115fe213444187c910d61fb458283590186128c15e81a507661af42a98af895ff2bf44688aff0f961f1c3e087e316320cac3e64b1986fa0b8c1ac82bd07561ae44b18a5f0fc21f7426083f70612086c58b81b68c23033402f83d3009a07843084b17932e2c1e2fa85b30ab92bfe4688b13118a22d4433836915fd2c0e1108b0695ff17b42d28b14918b2bd458180c30946231458b84c115fd2c5e456832b10bd2c4e2518af3162226dc4034b11857a2bcc25189b70fde0b8c1be83ab0d72258c30e87ff09822002587c2e3068a0d1c2fb826109b6255a57ec8d1102a2c3c5888b1315fa21344418b05865621b257ecb0509662bf44764b15802600443a74b13901a204c1958828962321244168b0d865620ca582cb0d16092c3e3e387cd06561f8a586cb0d113a0d644034b0d95ea0d645814b0b84be256a583c21d0de92c16582889d100e030c4768055120a235c1358b0902122c1c48f4b09824e269c0214b078722030c171805501fe127427d85f70ee21db435386b10c4e252c18488c9068e04ac10e815303461bd41e98474960b2bd404e8b038fd60cac3f84af5910e0cac427409d81860274462c109118a191c093805515f923160848af4813b030c2f28afd00aa02740ce81a315fe145c46281270c8e2bd64b18af4918b11442af8b03118a0e440db4b0380aa19b43678307080a101c1e0844307a62c0637a8221056e0922462c03300aa0b8c06189630d52232452f863b080a1b5c33b8307118a017c1e981e100412316580832b10a621644624b019142229c462409d95fa179404e8afe860f08740e98246813b030c02a812b0c9a1a1c32386a912c6157c28b8451080e0f4c57a868700aa101422183c112ba00cc082809d071a0c1c1248247057e074c37a409d85c6232452f809c95ff218419588ae813b1a1c202863b057e017404e4afd914a0cac42b463b888618ec1fa481591a22bcc40a882f101e1f2457dc7ed15f612cc4394afb857a06941d986bd0aa6030c57cc12b00aa21ca40acaf3102a2be43e084b30fed2be657b87c30966206257bcaf70f8a12cc41c4af7857a2bdc3e588dd0fc52bde259888d13470694259875b13452bd602181b69347268c4764af394561fa41a887ee902b20543f487ef100e1f9c15e82e306a20df41d586b912c6297c4d0880494ef15dc29e853b08660fa240ac81514570d4c1af8830902b28ac40588111036205440c87c305c60df449d80c3034a1ae435e86a90aa60494095804b00a22314535c2610689231617188c50de928ae4db89670fc526de06181a5131f263c1be8831111a0af402a83b314d604aa4c7c3ad0d721af44b186a90aa60494095804900aa013c45c88df1072223446482e30dea087418449678f8a1f2c15e88dd85c60df41d586b912c6297c46ac9a10fc12346449885d0fb2207c48a88790ffa20fc46888d511b30d640d282bd0e462434260890e91a320fc3fe881f0fb2234446ac32b115523461ac82e306fa24ec0d282bd0d7a259c311891311c601542f289b90abe2444466c1e30495232617188c584be0d12460c9230ade208a45dc81b102a256a451c8cb11f21eb44ad487185b61e8c17a8855927e1a7a41bc837131e1f4a41bc4ab096e1f6a40bc7dd096e239a3fac2df05c2256221bc437086612023e8c51d13011e9e3f381e710051e8e16d830a8f2f0b6c184476b80221d4a3b3c3c709011d9600887488ec715cc53b475b85c626da00ac7af00291d463bb87508e9f1eec3a7474d8f161d323a4c7930e911d0e3c387428ea71e9c46247418f561d02398c7b70e611c7e3bd871e8e3b1ecc38e471b8f7e1c6a38bc77f0e2d1c2e3c1870a8e0f1e6c383441d8f46107235bc7a10d6d0f2601f83c887ef112c1fb43f988960fe21fac44307e90fce22183f287e3110c1f843f587820fd21f9c3c107e50fc61e083f0883b1e5c20e401380261072004c00908390046008841c802b233400a47518fa200523a7c8d900291d3643880148e93228c00a474390aa00523a0c8c900291cc646a80148e3f1fd400a471d91a2005238dc8dd00291c5e40b80148e1720dc00a47079176005235bc8c100290f261e480148837106c00a43c7878e0052309c6b70c2519ae35b866a8cb31adc32c44178e2e105a03cc71700f1000638b80008c1b1d0c30647058e861d02291c7530a451c0e3a987028ccf1d4c33346418ea61902365c7530d9518d63b286348dff1d9451546058eca1812361c7650e151ace3b286b28c4b))) (q (q (ReplayFast.packedGroup 6 0x1afc238846d0a5e101c1d980b7018e108c28e809908aa184c37540af96320d341bb87eb04d606940618383015e0eb24ddcb19069a167c1358539162e0e0c21585c50b9a16cc15a89ba960b2c5c430845716652bee57d831916092d2e201852f13ca1b425a4c4c1115d2bee4db831915f52d1e395852e968b169c5974b438b4a2c9a57dcb41069a0dcc1ba8afb105d2d062f68b3f8b4a2cc2582cb0510992cf62d58b1790b62c5a59dc1e30a592cde0d288009667130428b4b3190ee004c00480110e9927ee10c8646936f1f2c3e48b3316621f6c4fd87df15b62cdc22e82dd14861a4449f89970d7626dc3f08519130126de1a782dd0af62cec4db83ab0b4e0ad42e3839d04d52cee1c187e493f71f6c22e82dd0b02167c2f285ed09460c7c13587cd13f614e41c18a43079626dc34c837712da1f04067847093f707440ef89fb0a752cc65988b37863e1f32598cb370fbe2b6c521869712a62cc44d085e50fc2157c28c87d316730f442974b3785ba167c2c085ed04d614ec29c8383005a26dc1f48b35850218a2599c7c906321f1a598c4c10fb90fce30f86cb07e52bd6112856515e92bde1128af58a32152a04ec57107a22a1a00bc017013a221c44e88930f961c1457a883105b603240ef82f70d2208644488897164e115c289851709f6130457b4b2780122c9a382c36d11b1027600b809d0e0a0e4449a4705916a24d43f18b2510922c541b4886714d21a444b186a9132e17dc38285f4962b241c2f68b138b4a23160048b14902b215417b42f1920e016c598409d802e205404e88c516260bc413549ff857e017413f42f185c627fc599883f03be0bc434f876d0c3a17dc48684fb121e130428842f1966620fc1aa88f305da24fc35582f102de03043fe4b3391e60db457ec05b15f927fe1718b2516521a444b186a9132e187452f85f70bea27fc382c7970442010c08282e314be18741aa8345068e098c2dd870509b61c542814b2f907a169446e4b298192263c53482f7069a20f40f385ed108a16ac46ec00911b92c962d389d29643004438e4b1385da0c1419d4aff88c211ba04ec09d118b0e44135409d95fe2c4c195882d10ba2c641a6836f0fd6231442b84b301392c6642d85ed0b4a2c5e009801100121d0a589caff116e22bc45582e31626187452f88ad12ce22ca589c85110661a7c35089e50ede17dc27d8511118a0dd445285ed0b2a167c45881e307a215c42994b11802600440048748961f19dc36b4aff95fe214442d836d13a6016c2d8801300221d0a57fc37306561d962f685b11152016c0098764902b1f34195881507221f9240ac7c7102a1f141aa82e312fa1a444b18a5f0fc21ddc3ee89a109820fdc3cb821b162e1f920b7c36f0bda0d1c09e816f02e2008c21d801101f120563eb836d1029005e00b830507420d024d1c0eb01b21d3a00bc9a3002d2be61c3889e95ef2bbc44a48d9912223624ffc841108e259c42149b7869e1f1436f86bb127e25f24d1c30507420bb419d498f81920bd24b3c4c113410d2e2fa834b053a164403c87450b75009627d8510802f005c3bd802491b3016c594481580b62cba3bdc37713fd19fe07f8042804b005c01288910cfe213a012c017004a1f1c3eb867f86e6016c592467d8b2201ae000867d04cd00961be8017004a128c0358b2500b60dcc42e87eb0186069449d80af8d7a154c533885680d7113422488f30ff6144c5904025802e0e841828025164a016c1b9833a80b717b42d88008804b2b3447d401780d6005c02d8025109d016e02d80af105a00961ba80eb02ea009418140af86fa1b7c35c89970d52258c33f826a802f2bcc00b87ef1062224c3e581a5162602ba044c2631289005e579806b002e000c04487c50fb21f0458c896681132bcc04487e9107e069457f80af81862bdc4c7408984d60df436f86b9132e1aa44b182e315e6010c52d85f70202041427d80af01122c4446c40898a220222057c7f3161d0226579890f13462002035c77b015e1064040808910b601ac1ba817502e203640a540af815e213c1ba85ed0b4a2c9a057c0af00b71f143e387cf0eea0dd41be86df0d72265c354896306a20b8c0a685ed04d616543b4804300b602a40c081e1161d02be1be82e3015e20541ba882d0dbe1ae44b1861d1193217c26088608cff0df41a888c905c6297c02185f50bee0404082867e902b0df42f6826b102a258c35c86df0b4a237600880130e1520561be82e30c3a297c02183090202041411088151082130442148158dbe1ae435489970bea19fc2fb40af902a02bc3c1878f057a0d44171837d07561ae44b18a5f13421eda40ac7c50f960af41a888dc8cff05341a88769068a136c13181450cae1c142dd405b857a0d443b483ab027a1aec0b8867f00b609fa3b4c2bd06a20eac1a386ab0d7502be1d08305102a0cec182837504d617941c3855f0ed220c444682bd00aa12cc0578895021226dc35186a512ba29c4125812703a2251a4dbc109061e08944d0889a815f0dd44db8af9015e065c0b780d902351da61c3876912c61a8435c876f0bee13ec28888430dbf0af436f4af991a212623b4c2e3070e187452f8043061203fc10d89b710820fdc48e82bd06a215741d585b30ed126de24f88d193420fe240ac893107e0b8c1a8837d057a0eac13586b912c6265c30e80430bee) (ReplayFast.packedGroup 6 0xdd43f446b580021ad21eec6e30c06184c36282e90fa20f725b7c46f084e11c25b6c60f0e1a139a384cb530c4a18dc38487150a0611744ee846f084e139a5b5c6050cc92da62cb86fe89bf117c0a184e316a6137a5b3cb530a052d961e183bf08e12d8e0d0838107592d7e15d837f07552d7657e80f902492d6e0d0818502492d4e22f84d708dd2c6e0648964947f11742308a3f022503e60c280f895fb05f40bf85f6835b2b3c0d64ae5888e11142f9476987860f144c0416f85d2075c28e846b1301005e00b881110522bf40b7882b101e0df43e18ae5169e2c6c49d86b9132e17dc27d8768969f1f9c5a0c375165717b42d289b7903a26da572c3a1067505be4088afd101e204c195882b0722207c17187c3101a03240b787e706ae0bd44388691132e17dc27d8b2b0ed31444411416f8f86207c40680c9103a0dbc2f6816f06aa202c02d85b10ed105be17a8ae502dd2cae411810909822082588c34f169d2bf64088afd06322032586c4a308e211745864afd903e1f0c3bf80c9063e204c4b286910d32265c4b6881909662bf44d085e507f2160441283d1153a1174410849904d613ec1c185f695fb207c3e180c9103212cc4b2869912da208c260882108ba11c41e583d1104a1604512c59f0a7126de00487698026004438b40af8cce08ba00bc017113a02bc49a886705ba1f8c48a80c9136e0ad458a834d05ea24fc35d8769116a0e0c15e893b10920ddc403476981920b741a682f50d22265c4838b251092077c4938769125a167c46284570a26172427d85b30be526de43382dd0fc624540648b15069a0bd449f86bb136e22d41c183aa936f1f8c48a80c905ba0d3417a869712ba1eec4838b251092077c4938769125a167c46284570a26145c47684d100aa141c12582cb0abe17323b4c69712a61a644b680c915f623b20a5c0ff024903e61ca85f6815f1f8c48a8b15069a0da41b98375116a212440382bd034a030c59583b2802f005c0578879063203e418f88aa81f3224c42e82dd0fb20d3c07c89110296079c4e882f282971da441f814b0dbd1dae004876a8ed323cc57e83770ffa1d9613583a5870624ea07cc3a11126217416e88f30b02167c2f6826b0a7614e41c1802d074a20fc1bc820f0ed2003c009813d01f210d40b643a5805a23cc14081fb0b9a1d4c215801082970e0c13540af802e26dc05783a50eca052c5128b110b022b0a588cb11063e21aa594c52f0e561ca434d896d05ee174c54e4b1185ba2ca434c86970b02254c4b680c916a62bec18f887e944b0324443883314d2077c2c086990d2e22945af88b082971d9406482ed16ba28940ef86f90d321a5c4b6895302962d0418f8b1110fd2d060ef86f90d2e254c34c896d019222c4588cafb16b5052e0a5831f1682167c29c8b1116c30edc314414b8b3e17b41bc853b0a722c4401684350856083c2e285cd001e0aac16c80f900fa052c0b6476581921d942c08b25110e22c416e81e705ee229434c869716bf12cc4b68953013928965ae8355144a0c7c4434b5d90660c7c4174b5b914a2d4e18f887296232cc418f8a0591522c423b2c0c9140a1d941a6836d110e22c416e81e70bca263c25186990d2e25b44a9809d11491d962f687650b620c7c5984a058b5a17b44e9834d110e14e42f282dd0796128c4c7869912da2a7422e862b915e130445643a5819218ac1d28a150b022b0c37c86990d2e25b44a98a05057a211441c8afb89660272502ca150b022b0c37c893f0d761a5c4ae855f04960eac02a81b7070622321d2c0c9140a16041d28afa96a31be44c58a66969f25941c18b4e874b157c06481a5074a169c2f6837710061e9c37c87f70d321a5c25983d112da254c5434a058192160450281a50b4e17b41a6837704d61e9c3f783830df227441d5462b819218ac5a882b5057a2d4c4188ac3108a259434c86970bca25b44a984a3013a20e25a9c62b01922d4c57dcb5b06ba2bec44c81e70df21a645388a6711192bee1ae80c912ca24fc35d8afb07592d6e2d385ed069a0ddc13587a70fde0e0c5a786f896a706942d385ed06ee2cdc3fd85cd08ae2c8e0048b2296a318ac0648a05034a2d4c44c87ef03ce2d4450a86f9111a1a5c02a857116b325741254ac383be2b0a315c62b056a0af45ad85ad0bda0d3429d853903a21be449f86bb16b222443148b2696b720f42cf85cd0a7210ac46e4b598b5a17b41bb826b0a760e0c10581fb075a24ec38f8b370ff600445abc4570b9918ae064862b034a2d4c44b87ef0b3e2d442f28a151062128c260853903be22541e586f908ba2d5634c896d15392d4e0648965069e24fc35d83ab15f70e0c0db4a11806600c40934a0594222bec44c88d903ce0d3450246218c42092a5a8c37711b118ae5088afb11b216b41a6862b140928464b2834f14212d3e4e883ac969b0fb42d9855496671b2c3fa83f105ee151c582c6d30d2d2bee50a88311377077c50246bf87120e2c30f40af802e26dc57d884f109a02bc18f8850815f2c641a68b0510be12a422e80af0abe16042bd885710c6219402a83d10a320fbc20186cf0dae1b4410c872d129e252c4f284910a9611c4297812104760eca057cb19069a26ec43180af105a0af40f186be8dd714642b2852c8d7f217c22e84a910a61e1442b80550ae20f44125866f0cea25744a589e50daa)) (q (ReplayFast.packedGroup 6 0x2f6c46c4bef891e27ec0924bdf91222f7c53f8b2697b722445ed4bed8406278a5f5c59f14aa14e25f4cbe506ea1fbc1b9883106d2221c1a681b7111a0cc43e58be9065e20425f4c2bd17d20e1c18c886a97d32ed40d28a6c97cf1af41d44be591222f7c5f1cb2717c313bc2f64bdf912216ac5934bdd8bfa09aa5edc4f3164d278e2c189e297b3261c17a4bd7897a12625eac1f105ed2ece30e8bb315dd27a60678bce85ab0b544f44bd38096256a5e8c4b3018606941ae8125179219225e7c35d179b0e1c4384bcb85b60e1c1854bc9927e252c5184b2983ce2ca42e885cf14260bda594c1e716512f1e0c5811a978b17f4507ca0f05e92f0e36986a2978311ec23e802b07d5012602480bf02552efe060894c8703165c1c0446588c611944a24103820e040c4ad4b4d85ca0b9c30245a983c6278222cc109095e24e418742d185a211642d442498432265c2468b4d0be5078602a856b044a295c183830d0492078415f86f4977b156c2aa8237856208da5ddc4c10bc92ee62388989024d2ede2e7846c8cb30d1c0548345068e16340a286590dc52ed606181a514cd2ece37086a486d71fac1b5882c938312a44e04aa389522a8a5d8c5b30b892b8657085dc975f118423843818a362cea0bccae10bed03ae1c081790759036607580d90ea52eb6174851d0c712eae17584610c712ea61508299048905e60bc8346974f0a6436d4ba58a3614aa53cc2e314f10e3e1718105071d2e8e36e851d12b12e8615d8389075519e633c86328e7327944a583db03d22a1a20bc4170e712e7e16181a907652e76400837110850d9e25b88e286cb0d9c1b287e8973706041a34b998086212a5cbc3c3077e11b252dca5b0f112e1e28e8b86972728445b289a4969f23f446787b11349005e00b81571022207c3e184b5169e203406482dd1726204c592880b06aa29725c9c2dd019212d41a78a5c969f12d45958813105629343b0894f0d362d3c4098b2510162cac406835507312cae1b48b2a969f2c6c406882b074a2d3a53ec04914f9074e0e9821d04892c0e1848b0306152e460d4861e971f01240f4824a92bf257c5264b8b87ae16724c9c29f06190e3e1c7830a82af005c0ab8893132615cc47149938fb22d741a68b8b0ec2253c34d899310ba0b7453482f5107e03041bb87fc93270d341b4837306ea22ac41f89930ff92e2e53088e296f3265c2888b6989f617da5aec5ed165b16943b5c8f30ed5055e00b8157165a2cbe2b987d2965b1f2c3f28a85069a176c3b0894f0d362cb43e382dd14d20bd43e280cf06ee1f02596c36906e61f34590cb770f892a162f685a515031f5c0048b2c82af005c25a815711222c9c2ee87610eae1a6c4a58a8b0bce2a042b9888c95030d3425a8a85109e032454086f90ba607440f38a9d11320f2c29f4a8b8b4a17b2542c34d06d20dcc1ba888710621fbc3a5c2bd034a1d2a0abc4b5036e17743b0894f0d36055c2b78573150a0d341cc885716f20da41d288a4950b17b41eec59f1641055e25a85dd0eae27943b08677129e1d540ab80c901860f745bc8b8b0fd50f7606380c30192265c57289630bda0f743b1c5a5162d0f762f685950166169c181859f165e07445908b770a660efc13e83131516010c58f812306970afc125427d8b4a28120abc4b50bba1d8434d894f0eaa265c2eb815717220d341cc878710b62e2c3f583a510a20db4416834b171e2c5c43084570a26145c27d84d10be6141c2d98a8482af12d42ee875712962d943b0862714221d544cb8b5d15ca19dc4a78b91069a0da41b98b7909be0e9441983dd172a0d2c4588763172618cc502841f0dfe055c2c585f3115e13ec22b851282af12d42ee87610c4e28443aa899715ca2d745ca8677172618cc4a783a511621d5c4a584df069a2d9434286a90dfe098c13e8b6908e211d42e9815706912da61e582fd0a7d1d8e25a85dd0eae252c5b287610c4e28443aa899716ba2b944b181d103c2074c29f8b1f079611c44528a3f0ec50d2e25a85dd0ec2189c5ca87550eae252c26f8b651422265c5ae8ae513ca19dc34281e315f62a1c5c983d707b618cc5b4834a972b013c0d1812a97270e4c15b85f5054209121a5c1e3132e2b943548a410a5a27fc1a543dd896a17743b0894f074a1d543ab894b09be2d943138a11132e2d7457289e50d0a1aa42ca8a2103c60f725c8c4b50bba1d5c4a58b650ec2189c5088755132e2d7457289e50d0a1aa42f685950b3e2c845c884df0b4e2cbc0f1835907bb2bec5438a410a5a27fc1eb83db069717442e7851b0dfe0f74319814107260d2a5c8c5ed0b3e2c842ca85a717222cba590c8ff0b4a004c0048b20972312d42ee875712962d943b0862714221d544cb8b5d15ca279433b81e3148214b42e7851d0a362dfc2f985f707220e4c2dd873f0e8e199c30a822f057e09125c7c59f10c52e362cf884497170dbc1bb885116ee20b2545cb3115161fb21ccc2dd131d0e5e1cc83970c652b8e2ca85ad1132079c5714b89869a0db437c81df10612e1e0eb852c970b0b7c17081e512b21afa5c1c04f035204aa596c7d716592e0616e834f068d2dfe5a9846f16de2db25bec245003609225bdc8430412248a5bcc6c50fa22dde1c186de96eb0a642fa4b738ed20b8c4374b71806600c409447d186d20dd43f844218846108423a46c586e6) (ReplayFast.packedGroup 6 0x2f6c4184385928614b2151c6bd03221772047c321102101b6229835d04ae2274446856d00da023c25184b11126225c05cc4eb013711f423d80b307962832047c06d04ae2274446856d08a60d7461987610eae1a6c4f282fb0a5e02cc06780c10796224c3e58897099213ac241406d84ae2274446856d08a60d743c781e703ba07c4294854307f228bc449806d178a023c2ed84a3095612dc3b088950f96253c5468af90755023e1ae8257113a225c3c68889111e177c3aa87610e5a253c34d89cf0756067c0d281a70f961324047886b151a22541f785470a960a8c11586670c3d023e1ae82db011e0bd405c8958811f273c1d5819f034e0e1430f406d84ae22740f881dd0ada114c04785df00da1d5a047c257113a1e34444888f094612ac25b88950f962a34435889f0bfa0e1c516406d84ae2274517889303e207742b684530f1a22242ef87550ebe1cb436a806d016602e406080010f961a3c047809b0126101c20283cb07de225425f847e811f114c12b889d0ada177c3aa872d145230e2036ca29127e196c0f8835d05ea0b843fa86550d1630e403681a7011e057c0b284d9028d28be1ae8a93019e0f4425887610eae1a6c4a58a2e945b0d742ed87550ec21cb44a7869b075a067c0d38a290c3e25643fa8c4094530a6414b85488a53079c40881f103ba095c44e888d0ada0d743c68889111e226c5e2852914521d543b08963129e29d405c80c10c0a1f2c60283ad033e069c31982970f2e28b2602c8110f960c8457ccaf910d529d612b889d14521d8434d894f06ba0bd416d886b046630243e581a5096e29d41d680ff0eb128a612b85db113914a61ae8257113a15b444b81e710222f140f88529034a069c3e585db0ec21d5c4a7869b12960eac5148895186e224c26484eb180a302616d8a2d864221aa514c257113a15b42ed87610d360d743c68889111e130c51484b1112613ac23e80b3113e302417a4a2984ae22741ae878d1112223c514889309d611f4059889f18122972514c56d0bb61d5c4a5835d019e0f44364ca2d14b914a612b889d0d820eca229c35d04ae22743c688890ba2146428e8453111a15b45e286e90bb61d843af894f0d361b5417a82f30172030406585290c0a1b243168c3f00ae069c5144c3f880e100425583f4978b095c5ee889c8dd317442b781e714a6176a229c257113a114c2fe889e88a7095c44e84530ca315b4446445386ba095c44e878d1112176c3b0869b187e1ba4328889108a6107c593465188a217441ae8257113a15b432884a30962224c44b84eb08fa02cc5e2889e8ca3095c44e856d0a32226c2e8835d153e079c0f688110ca220c2620c0b905e930fe2e8851d05ea02e40658958987b0bcc2e8852e9873079c61c4c3b83ba256261cc1ed058930de06783d113b930d60f385328b4715d42d14c3384ae2274526889e986329341354c2f91222c9a616c5690bb530ae52f82250ba21522614ca41184f250c2ef4c2585b60bca611cbe307d1308625e847c931b12a408482db019226344c74c1f844208744ad4c1d847a049a5e1c109095a0fbc60e84910ba6173c1868bc30a95307638086fd0d4e1b4c18685d10a95142625e8bd7093e065c2844c1b82120fbc5224c19816e031c3024c1781de267a60ac0e30905304e0f688309823089452b83fb0a95303e06081a50e4f1c9c17d4c0d8c66187c30287f5016a0bd2594c3d11651302e50982fa98131fd435f4c07814a043a602c2f5180702cc23e4c0183a20c0a5ffc89109d6145c23d842b164d095e12b8896935326a43d14bfd893e12640cb80ad02352a9e553853897ef11742464be987fa151c39686ce97cb1cb42a34b5181922d425f1c5810a7210ac155c5cd0b8a0aac2e046eb83ce1baa5c4c5d316052a9e01683e88d8f184c363496f85b625ba07ec8d9106103de07b800501f9269e18689a7024d1bce2bb8bba84af224459384ef1516224459386f31126095c1b4884f06de1fbc06784ef066e0cd418f83b90f9620444358b890d3229c455384a309822254446810900aa049a379c2571122131c27586f3164e2f8c1dc8aaa97bf131c2f24b55819221c212bc257168722445a14a3191222f92379c89108f610cc593425791222f7c5f186f31126131c275847d08f6179459382ff07c610d42158aab026a059c4fe80f306f201fc050800f04da0a2c12b82148de72f8c5ef8899110e2d54518884f065e0dcc1ba83310632204441887ef0f9621ac0f182bd018615ec44d86f314b219bc4f28afb111928c65f18a3117d12ca60648b2894632fdc28c855f069a079c44683d10a5e1cac394869b12da28c417987cb05b60c944354bfb8a1e2fe60c7850a97ef161c4084b5591322f8c5aa888c931326240924b55977622545aa8bf30f952fd64c0869096ab12941e8845d16aa1fbc06181a513821bdc3138bb5024a2044084832310d52d561a6837506ee213c41881ed16a92fa62bd889a8de71bcc4a9855f0a3214bc1e8888c97c722445f14be589de2c9a5efc88717ca0d345ef889317d220442c2853b1776080c44a884f036e179426683230f9621ac5e6c10901922f325efc4c709d62f7c23d85370bc92fa65f2834d0b0214ec29c8bbb03a20f2c44a845d17d2213c5fa83250bca1f2c2518b5596aa1be25fac23906762fce26685e497e30374078888a97b7)))) (q (q (q (ReplayFast.packedGroup 6 0x9443eb82530c9623ea4f0c2fb09c21a3e1a685ec84a7112c22684a3095e094a325c4490102113c2e482cf107a09443eb855f089a10642ef87610eae1a6c4a58c790ff6156427084eb11e6030c189885b03be192a2acc449089a17b41dd851284a3157c47d808b0946177c3b0869b0892020422785c9059e20f420c831310b629a461740818b3e1564040825111fe278445485a7107a078c48388ff11f60af42af85950892113434787d711c2172c47984eb0992143a347c55f0d1e23cc2e588e08d1f112422684eb0a1e128c47080550d1e23324f0c8ff0ab2157c040890704a2165445f843f0892113420c8b4503c623842e588f311f631e455d84eb0ff623dc2878513095613240cd85df0fae1d843ab80550c4e19dc4f288cd025201245c382b7057e040a2e5c4b107a22b9c2ef45598102241c128859f13c223fc2b785950892113c2e582b5059e20f40f18559120629044f287570bbe291c47d455991fe15bc2ac821b11f61e3c523c449089a128c63f84eb0a1d278612885a70472320a2d4c7d7011706f4566408187ba09442ca85a7107a02042bd808b0632240c2eb885b0dd61cac34d8a691139022e2bd8903107a21dc44882e30116216c1aa8c7a811720f404582bd065622a2045c8770b5220f2040c83d03c608e42ca808b0102112422785cb056a0b6418f8877137a278448149bd8896113c2aa448983ce091a128c5a704a1094e24c88f684a32074244825304a2291a2a2c2db070e0c22244c83d1902240c1ee89bd18b621dc454889106fa0b8c1a885951216122442d832f190e241a244c519089611340f68c250d221a5c4b189971302254c3cb830b0a5a151407f85fb0942122447b4c5b912226f445483511902240c2ca8c89062a216c16e832305e6241c62d8696991307b418a885a990f158444888a906a20b8c1be890b0bfa176c3aa87610eae1aa44a789e5068a0eac1388a40990b06943914a0b8d36290a4decc8112061654224844f137a157c4488519064e216c16e81ed06aa282c2964c8381160204224844f05b2172a640c57d0ab131fe47984b111c131f60f386eb12aa290a63dc1e714161baa63cc1b909e2144a63bc4c107ed31d60c1812498e726c452c4c719256079c432498b93160492637c5d106112cce28c824b171e013c59986be98d70e1c6354c6d88e2261c3494c6b94b226c455c40af815e1afa529c5db05b6294a53fc94313dd16be0fd85af14fd31a616d861c98cf16c40094c65898a0fda631c3910611318606587f498bf0e1417b4c5d818e1ce257fc0b715fd00962ee85f70946009262dc953148107ae0f587f498b30f44258865a93e727cc3b04c578abe171a62ac94b0c95314e278887c98a318dc3218112989f24bc1c3887e83ab07940ea8958983f14646138b3a959f2b3c0d54be78c462f9a466c5711199046e24c8bfd032e11fc002811a982330442974b058aca2c125f1c2c10de92c1628c82250d262c142a54b7f96ca2dfa2d0c5a117c528fe1e18a3e8ab3112c22785588e1311143844b7f888a2dfa608c56b18212f6e1df8bda983700d460f4b8987862e22081c03302052b562228ad48dc312b43704c0f86ba303a232c3c308c928fe0198a3e82af08e40ab48bb8efa22ea5dfc4a51835234601f88d095130b745df46738ac619ca31dc0370c750dae2cf8a8886cb0d941b540d981de03625c6c5a71719237641e88dc918b241c46243f9807e0fe244ec257113931361b48bea902b0b6c06488150619312e30e86a70ba92c3e58784049847083461185389893310c4774c4786fa0eb2621c225188531161ea81f10a5d310e2b58bc2987f14642b1852c98730f442384c3781da036c3a14c338af2156a136c26d05150fde01f83f6983b0dbc609c4f70bd9302610d855a980b08c42ab4bff87d6120230cc5630a3218625e2cbc50fb12f6e1e783d512891b8628c856307a2306c370852e978b131c3ee47298b82172a370c6e10e5111fe23f847d08620faa5d1c3890b7217d25a1c47d08f603741e34b2986d222741c188b4964f167c52a853e96470314025812a962712ec4c84af9896615c45944215800a003c10a4ae3819e03043ec47fb8ff62c8a0bcca4d070e05e255dc4bb09d62f0253ac9070b562312527c189149d28c64838b1288d310ec2344a2f86b20d1a516c011001203ca506c2db153d227e60e830c8e0b079c17080b505ed196e23885cf0a550e162e883850bbd01b603688968ca3146c5d14453822e12fc24f406d8cb601b444382d300da221c32d8a0d1136146422983330f95114e0368887113e095c44e86510bbe128c25a889309d6114c3828c13017128365a188910afa173422b8b268ca3095c328889c913f095c44e865100da221c3b0869b04ae227450687cb0182227c25a889309d6114c3828c1305f5283603688870666196a4fcc4c91321227e060889f03da20c4518806d164a221a44fc75713ca252c3b0869b05f60bdc1a684530ba2174c449852d08de22562ca8aba8cb7095c44e88110ade079c32d87cb018222542ef87610eae1a6c4a589e505f60bdc1a6836108a6174c418889315c62aec237489584ae227432d87cb096e223232dc65b10211e3e122868f93f2177a32dc257113a223432d889300da221c44b81bd09922ffa32dc1e70ade033c294c3d109621822229c34d06c2) (ReplayFast.packedGroup 6 0x248a36fccb7108504ce08f8137199a21f419e81330dbd3006600848a99730f5c4e48b9d885214ca245c5fd0bba1d544cb83870bee17f42ee875713ca1d8433b8755132e258c1c3830918de09141c2852f05860aec2fa858b07ae2b5211bcc0904a5072e2ad8555039608da0e9c72d12c608942b48cdd03a631bc24546df899e208c45784a3029a0e1c65c83ed11ce22bc1c389270bfa243c2ee8761129e2e7466989230c16210c36f889699a715cc1c385fd0bba1d844a7875f0daa1d544b187ad11f20f442018095112e29e4021825319a605e265cc8af124e17f42ee8755132e32e25cec34d19562e72669c185047e2b3c1d84c2b8e5a258c1c3822514be33740e98c2b05ca0b9c0c285b9022218fc3218cd30c092ef600880090e0d29de5de855b000e072c53b4ce386120c2c0858c1a99c30f6c2974cdf908a0f4441c4cdd932e17da66dc20d0e9933661b9860a99af0e1c1c1886a94ff2a4c1e88a7e99ab0f444f74cd38c6e0b0c5be4ccd999a24a23aec6870eb933361908ccc99a3039c3a74ccf80120fa25fac2dd17e933361928317124e218445785fd10462d7c665c5db0ae6239a5afc8af124e17f441187ad119623e408f87550ec21aa44a7869b03aa2d7a664c25d039d331e4a7869b03a931063b085da83ab0d7464f81d505c2310264fcba1193a0eb464f83b2995f0d4c6574cc5857a20c2661c6070ff90a261bb8288998318f435649d193a2126265fc353069e1faa65ec3ad0756025c15c8ace9977070c451476f8ace1dba65ccb69094109ce139852c8edf1dbc0c885d897eb2fd45214cb786ee169c2f68cb589ee2faa659c3ab075a0b0c5674b5f96be225a658c091159d2d7e16e834f09322d7c0758acf0706025c1d54caf98c6213a656c35b19570af41d54ca9840e0052653c2bd076532965bb8896994722941fb856d186622c2650c06d1131037e06f87428cf319e41334c9f85861afa64ec19f034e187a0eac1d5087d326e1c1889699330d3c44b4c978016000c00a43f388860fca3d4c033006e29143d4443f887e0bca031c4f501c605d40318ab507c210d41f54a15942a213c1a8882c98d731ac3a14063801213dc0318174992b0dac2cf83e9005a193a649c2330afa156a605c1e707a2302a377c6db17421bbc5d44c918ee21db434d89e5187927464e88a4293770af44dd4c8f83be290c4e88b76991b167c3274b9b86ba0bea32ccb9b0cb1238608c88e10161015e201809500ad322e2798a8098771e6445c88df11d230ec30f4c8980120044009871c982b13d460a4235846a156a643c3210fc5320e2bf83f899031aa41a24c7f89d631e61f0847a86cf12d41b34c6398c60d7450c4c6b869e222a633c8ab069e224a631c88706ae1fc2630c4f71189316e2798bea989b12ec5554c2180120044009874097d70044004801300292f5e2b9856f11d12e26004820e87c30f9c1f0841d0022004c1e34b878022004c0048730964f250c2974aff815a03ca573c0130e0d2b3631d8402907b1a6c41e4ac1807600fc24f4aad921e16a44914a7d921e13c43fe4a5588f60f2c20345a9896616a2527c4f31409291e457831f10f928d647584ad123928b64de88190ac6209a4dec5710aca23aa4c1c05513a9046e08d849e92b72a5c561880a81030204626490b8102319a483c081149d240e0408b2691ff020451648fb81022faa16ac08105a90026040800880230204008405b8102016a009c08100250e6e040839a8553020415442cb81020b2a47bc08114a923ce0408982811b020404648e1946a127245fc5d70b7922a623d802b08f9224625988e690ef0d34560485b89d6249a41ec34d05e52076472890d15f2246a3ebc31f11011e7e27788c48e0b16045dd46eb955a14ba325c91d1842244a303c4f509e61fea24cc383093116f61a7889c8b530f4454e45598b0e24c224cc34f0759113e1be83aa889b04245aa444b87de1232224c1c312b510fe63082fa8117066c00b40818892113c040808b0ab223fc2d488a9087e1f5c19c8331064a207442d88770c0e079c48185c9056a31ac485443f8ab223fc0458081117e1e7c21f8449089e17142e4855f0b0e15ec15a881d1206238428c8055089623dc62183ef095a21dc18c885b03ce092c336866f0cea0864396893f13ca1b542a585470e0a1bac2978c45080a088c10f89590b1610942328bdb0e7e123427e85bc8897022c2f1844b089a12622d4c55911fe022c225844d063e0cd419b832b10ee181c40e87d710b6240c4708c4315f216a2303c08b0af626f22d4c8f717ae23ca2acc08b089e112404085810b89106660c8632872f077c17d408b81160204224844f0b89022e483808b11f61124040844f0b920ad42af8419121617f42ed8761129e30bc224844d08320e0c1d883ab03360d4c28984f10ff5094606082fa83a70894187408b8102112422788a90116207416985c8811722a42af8907010211242268419089e094443b88fb0b920ad4167883d18f215643fd890b09c213ac47985a90bbe1d543b0875712c6189c33b894b03a6022c1cb87d7098623dc33880cf0652216a1cbc1d3117e1e7c21f8a7d01862bfc5ca846f0c0a0e5c5c4408b8ab213ac47985a9083211342248c790ff622fc3cf843f0a2a022c0cd87d70092030c30388908b53128c25a85a884a70b8c63142519152)) (q (ReplayFast.packedGroup 6 0x1af41a28347075204fc0a18141056a289c41185870646171c43e85b3089a0c242fd81c70a061c4c2f288e712b2128c5914a278fba2c6c34c8a710192280e53388e688df0bb4421846f06f1196615e81df14060ea2237c34d0fba03243d688cb11f2053432c889716360e0c16e86910d321a544b186a914e225b435e8345068e098412f846f10fa2d541c7899d11ce128c51381a90dea18dc1e98657028a2a72513ca2716462f8a237c7ad11f20c8c4ce882309460af45c183a90342185431b870f0cae0514600846e828b117c2308144912b032c3ee8b9d193222544218cb70b4e2cdc2f6889717d62c6c1c182dd0d221a5435486bd068a0ea412e82b515bd225639c87dd0cb22cdc44a8aad8706095a44acc990192248c0f682fb0d2a1af434b89530d3225b41d482bd1046161c2f288e709462ab41e885cf08ea22542984659829a225c1c187dd1932032449181ed05f61a5c4a9869912da1a44354865918ab3154411465985ba248c0f688cb11f20c8c43e8b5511ce2ab41e885cf08be14c42cc865898ab2be44734c0196de136427346df8dbe20020f5c98f03d61be25ecc93f18a92e765ce89268b170b842c54b9d819617f43ee890f159217743b0869b1636225a583c09300363032213c4271739043600e87a3014a0432065c0cb12512ade05e8bd90915294e4f68c248893014c60d429798e6297a086c3ab075a1e5c04b82970891032e0998b0702660ce44938ccd10fa22bc1768ab70266239c44b834f021a294c40080cb0abe15b4491897106f223ea529ca1d156d032e2fe82db070e176c52987550ec2258c4a7869b0f4615141d583ad05ea02940e18297033e025c06588a297ab16945f5410d8bfa0b6c1c384a3097e177448c87550ec2258c4a7869b0f461514085810d14ba0eac1d68c25003a0a5c04b8cba956f04cc19c8133160e2adc4934baf875a05ec65e4ab7999a21f416d890f115e17f41c387ad11f2047c56985dd0eaa258c55b423792c608da5afc9eb07d103ae34886950d521af40758cbc960f0cb44304ab78f46151464c85dd0ec2253c1d583ad14ba0a5c04b817b019e2b3a509c56d146d27de0e1822c926f03441ed8a13099d162e05e858a899f03445ea448b817a2eba0bcc447088a17e2099c17909162184074813318b611f2245cccd10fa22bc41183870266122c4d0892515721a7c351893f12ba133c4218cb710020d744b7899d1245133e11282bd03be09142b588e6891722bc411892716be17f4665433d86b625f20bcc179121e22bc4118ccd10fa0e1c09983310bca2674430855f1342248c0f388e7124a0f4455c85190d3e27942974179823e23e446587ad199a21f441188af124e243c615892502660cf44308ca5124623040bc8919156e122c07084cf1001122e0998ccd10fa208c45789271232122c42183730bfa176c3aa8997023e23e446587ad185624941c38c01043624da267c4cf0a0208fa49bc8af124e17f41fb8b06891717f42ed875713ca1d8433b894f0eaa08644b183870f5a232c15e81e3070233ac1d8848b1972092c400819b0442010451c80e102762b5449b4179915e249c2fe85db0eaa258c56988970bfa010c4fb8178994b243c65285a310850cf666682ed0679329649388af12bf208c6528ad312bd329645789270bfa3292615c5fd070e15a461687550ec2074c33b8c2a99bb27dc2fb41d584760752636c425026d31960cd83ae96331174230811095e303441ed8c6c92932524566ccdd1631279e4d0886492930dd41bb882c8ddf0fdc53b458b88c2279a265c22515e111de112825283d307a4670441783fa08343a741d58bb61d5c4f28755132e174417282e7070a17d4297858b17b504de20b859c826733342518133026e132c25f88f911961eb443e8823115e2004493891911ce0e1c2fe85730bc21d543b081d3129e1a6c0ea886101d2252427e88af119623e43d689270bfa128c2f08761129e1a6c0ea8861070e33ac421875713ca1d544cb837308ee248c62d8303090217d444b8beb03a20f2c1a9841f146e1bba23bcce70b5a082423b853e929308fc43e460b844a1862262c35d129104de09984a3199a21f4457890f10020e1c09b84c518ca246422e860b066221820aac15508d91ce62c088fa8c17239c411887d121e0d74067895118161a44491896314ee2ae44924137904604cc09b8800899f22bc1c389270bfa17743b0894f089e33ac42188f911961eb4663886106e61d544b18757099e1ce467182e3112d133e1c385fd0bba1d844a7844f0166033405d8c1b1801113e16181a7076108fe2fe8178826f133c08f88af199a21f43d689270bfa128c48785dd0eaa1d8433b88cb11f21214473857318560e1c4a78ceb1086331c430875f0daa1aa44b1813712460f4444b82e306a6094c53c80eb089e0b0c11f8acc826f0dcc09b860a99d70af41af83aa99d3033c4a84ce5806600d41874cab869a32ac3624133999a33940994cdb83fa336a673c3e1090133962658139067a0dd40314027804e0faa26bc42909ae194253bc57714ed24de07f893699bb13dc58b4cd394de24c42b588ec82670534666811f11f21eb443e8823115e0e1c09984c518ca0cc42f1891911ce218465b8843057a0d6c0ef8c250d221a5c34a896312ba1af43d18ab90f2e0ea4086892504422b3c53b8053119a) (ReplayFast.packedGroup 6 0x200c42281a5176a0af4536472b90aa1cac18c8c528e570f4425980c3176a1cac32485a712962af242ac37506e61cac18c87ec8e570f442b884b301862ed4324894b13ca2a1c0f18319105d1c861a68af30aab1fec19ec4ef1505099e2ca8b45057a078c55788cc84930e1c0d280c3176a191c324855312c6252c4f286bd04a62bec11d83a8846f0a3c233823705da22fc1d18249099a0c944d0826710e623a44758387157221544b74267917e0bb419e87b51202234c4958c71110215c41e8896f070e0b6c52986910d321a5c34a85cf0a3a146c4b186a912da25744a986bd1796151461a822104ce0f4415e88cd0b320ea4029817b159e26940678b5a867b22fc2aa838705b62ae434f893f12de30944a8833d12b6033c5c6867b100515562b5887f03ce0f4428c852f0e561a6c1e1424988ce0a3c11b82ed074609243e943a38e7216042cf870507ee14ec29c802d07d2115c2d085cd0dde0a0411a820e84931f543e78775051e22fc3ef8adb0ae20f4464883c30d221a6434b896d12ba254c61a852f0ba2173c28c87e1134215ec2518c7709822adc23689370ab615543ed84d7043616cc1248245074617ea1e1ca4304ad08de1478237099a267414784cd13420f0c198886487871c841e1833110ad18e61b9883887870a3c2b5863907a20f0c52c834d1412169c2f684ef06622c5a31cc33110c50f0e2b58225070e0f4428c8a5904ae0b8c129869f0d461aac4f2863917561b4c1a286730a5e07a41e18af709960a742c681d7006e01aa504c33110591c861928331109908de14784670f8e08dc342c5810b3e1c1418c86ef184614ea11bc28f0f8e1f2c60087c116f61f141af82bd173a1f4c3ea87cf07421f7c2b883d115be1f240f18a590fc226842bd8c7709821f6c17182370752066c0d3819f1412165429987210e56258c3428ce300be09fa504caf11502155422b85bf1412173403e82d8846f08dc35c4b7b86e6169c5b7c5ed15e313bc5404a598a320af40f186eb14b119ee2788a9a84cf095c1a2834704ce0604054867b0c82256408884a515e12d6e27184728de71bcc3774b5980aa1be45a88697074e2d625a3cc4310bd2cee621887e960705fc5674adf86320c943e34add83422e423fac7010dee1174254848d16de13f43fa4aad929e2ab256cc345038e08b23fac4e71546140a00fc01f0fe92ab634d8b9f131e2e1437c4a3982f60432512cba1075a05fc659402180be07bc0258021168d09d61e885190d5609d2504c50b0a25280e3cf8b1482ab14ac32d85d10b9e05541a349a387a214643b8876d0d6209d64f283450ce609d429748a39262157c2b1892d0b3e037c4f583e908ae0aaa06fc5831449034e06980de80df01bc0d544f991721e6447488e50fee20e42b0845d094e17643aa87610eae265c4a7894b0bea2e8c2fb85b5075e2b5427283d708d90ebe1af81a705820eba26ac4c315b910e622e84a508950b9628c856516750a3e1d0846705ca0e84233846f10c20a3c1978822851f0e8406587dd08ce11bc4308c9b051e0dcc42182bd069a0dd44008b3707521af42a98bb511cd0a5e0d48632851f0e84147846705c90a3e14b828f03c61352147c3a108ce11bc430829703a20c6443e8c9b01961f744218cb70b4e200459b88a30bda095c27c82e306a610e41d4828f0d72097464042978742119c14b495f9346201a019c03318a1238608c849c8b6f01542b9824a852f31cc65282e5052e2ab41978823018606942db884306be0af41d486bd0aa6280a2dbc823034a05341b988a3112e0d4c2db48a3856a169c2f682af89f2073656f843915b20abc0e6429785ca3294556832f10463294400837505ca31cc36f82bd063221f439c889712460d441718297124a26842db81a90342238425187ad119623e44738571119a19b4451896314f218ca2dbc3a90d7a188c2db88e180aa239a451c66d0cde258c62e8b028b6f092c473857109ab1ce449142e5994a31cc06589270bfa2b245268761129e0b941ba84d510010b964938c7301962b245268761129e17f417284d5874a225a172c92718e6032c5648a4d0eae252c3aa899712c617f43d68ca509aa238443e838712be06a40d082e50bea17dc38482a10b6e0c242e98b7e85cb031c05b812106160c3c17285f50542228a4afc87d070e29343b0894f0bfa0eb41a8889691c30c544af892689ab249c63980cb159229343ab894b0ec2189c4a78755132e258c2fe87ad194a210c26a887d070e225c1c7804304a617d42fb82a1068207fc47081a902421c22470c92715921eb418180b3025628e438444d5912e0e0c6528897062a208c400892718e6032c5648a4d0ec2253c2fe84d50762066c65a815689ab249c5648a4d0eaa265c2fe85f7062a208c3ab894b0ec2189c3d682c3057613540598b5b0e11135642183151046249c5648303141233645bd82071182005462e80a309aa246422e8501175a228a26ac4d511c1314e59f8c5298c31f9c40585a70bda13dc4db4c538fda314c2f64b03969a2c0a178cc6105e12dd65ba893c994b11bc4304c7381961f72600c37517c72a0427b8a8a973b0e0c3e5446f88de22ba513c34d18c6225613e8c1314091186230898088df243c5ce80cb0fba232c3d68895069a11bc65b85a710022cdc44b8b1b07060b7434886990d2a258c354899714e2))) (q (q (ReplayFast.packedGroup 6 0xeb41d58097160502fe177810c804302fc01043c5888a0f12217c56d0b9510b6255876e87ab0e8434243bf885a10bc2f642758ac609d200fc3bf003d00861ea8020878b0f1426b46fb8aca307a37ac44118d919461e2865085e30ddc17842e185c22ada265c56509951b461a98c848d0b0534657411589860452069c0e101a5196611c8cd28caf13ac62d443598ee2342013c435004d17c605e85ef85c20bd20b1ccc718810186272806102c5007e21f801f05e913160d284c48aff2d341854521834a030c092448f8eaa1d844b1894f0d362f2c1d68951147230921e1c1a9139d09563b085dc848712d42ee42298eaa1d844cb894f040b28942fb4031806232c2024c28f08ce0124114858513c6167c06f820507d2115c12a422980920a3c114824312560ce42c383230fbe2eec43f891b021217bc474424384520a3c024857f065e2eec43183390646246c45f87df10fe313c2264229851e012424788bf0b0e0c8c5dd82290cb20f441fb83c301922f2434f8243070e0b6c1f9830918122472121c0c9096621ec55286f70d36090a1e1c28f0092161c5dd83230cb20fdc19c88bf0be21f8432b838705b60fcc06787c117c60ddc3e281ed07861a444b18acb0ab50fce2528951130e2a92114c28f0092161c5dd83230672123c45f822907e61f4a114c5190ac60f4434284b301922f2434f872f0df61b443d48521070e0b6c5df8b5514a60c2455b88f5118e07c40ee822912b21bd456e870f80a22752290c7a907a2158c28c886f10f60fbc29084390a8e02541fe85b50b72109456a468587a2158c28c87c90fb6294c1f784a503da1f142d382cd13b6171c22885b317d1196602483390fa622fc1f945f18f9217c44404657923a1f6c2f8c57f17e5123e14780490be20ce42c3832317760cbc3e388530f0a213442f84b3070e042422e86490fd62b341a6825705c6010c2478bb30d3e147427e85010d56252c1a38aa5014e031c4ab4649896606940618989154917c619788568bdf2efc38086a70086095a247c2e318950fce4398bcd11c90a5e0d0829687470b6c4c7438f894a2a92024c28f08ce0124124c6850745089e19883a2843f0dcc124404980920a3c412821f044e203406482430d321a5c4b68953103212cc1e88aa508ea208427084c1177623442af849f0cb62a1c07f859512b62f442f683770fcd090e58d8256844f087c0248825051e206412b83f30fce090c18c89a1101e209c516838f06a6089c405438f86e60cf44db42278a320b8c06181a507060f4401082750d761a7c1d4838f04a6010c16082b9044e040445d424380920a3c1f987e7043e206441284c1048620821f9c4f11681090e1e884b3034a030c58686f70c4e04940848319101d08de278808a843f01243e1821f117e0cc4406421f80920a3c3e18325101e133441289a111a2209c28c8819145a0f44198880d14a62a5c4ad8257043e1f9c1bb8c60843f01241478325101e0b6c26689e9019e03fc4b286911302117424f882082ab2c5c2d88a1480930a3c233815505da0e8c121828f02aa08dc12b80490fee087c132c83906ee1b9a10fc28f117e23a40f386f90d221aa41c182dd068a0d1c34d879911be0324233865904be06840d486150c6e1c643878657028a2fd428c88eb07e626843fa84c1103901261478155117e08dc12188e903ce1be434886a904ae0e0c16e8345068e1a5c4a9869912da29c43cc88b911be03240d28141028604fc10f89cd05760b0c30a86330e76123c4d084a312d60124272860504ca2e4a247c1e711d628b428c8c7d0a5e16345c5421f84860a3c11b815511d2079c45f86f90d2e257434c8a710d2208643cc80c908ce0af432c89bb07120e2c2f885ef043e150c4d084a309822e0c40e83f317ed087e1c481e70f3222e446f80c911d628b45c7824b048a2ccc027821f08ba12a4081848e84870a3c0aa88bf046e0324176846709662be402a83a304ae0b744ea81a5100613c43bd8237051e055445f80c900aa12cc57c846705da0e8c12b82dd13aa066c08f81a5100613c400b83a707060e6434886a9068a0d1c34b895d0352068447e87b112b621145ac824304be0984131855f0ad62b7431b8bbb0cce148c32b881d045e05146254155851e119c0aa83a308ce1a12124c5ad04120cf4667853e82ab08dc147815510ae095c1c18249069a0d44373424984ae192412487f709e217b42d2864c84931b9c12b8249063221ca373c839067a1936008800915cd09260d282bd0eb63214124464986ea0dcc3fb8839034a0af41d486b912c60c6443982e3190a297c124c8e512ce23aa0aac28f0492218c12b8155197e0d345664155851e095c1c188590f0a214c0b78949105a1fac0aa833d162d05be1c183d10ae2015425982bd03c62334336866f0cea188c4a589e50daa1af457d8533080e0ea40b78c190b3206a4373845482ab0f442b8805509660e840a680c3176a0de432386490c9a09bc354894b13ca1a1c23884df02aa101c2e98c6d0b1a0d12124c25704920d4c1a8834d0e4213c4133cb450bd9092612b83830e56092442a83dd17c23222124c2e3070601542b883d10492296450484f104ce17b2504ca090aaa1fa2504c57100aa282252cc57100aa0dd43628a09857a296446688050cda26844b184c10c3a1ffa395c72b063221fa42ac37506e6) (ReplayFast.packedGroup 6 0x115c5d84041808a0f5c43383a10fc6032c08a8931008220a42be892d025e07b442486a313b504be02287e307ae219c1d080cb022a0104414832111060e1c498857d01721a444b18797043604bc2ab86a300a502be022891508ba02ba097c3d7008a219c3f183a10196045402088290642220c1c380b90d22258c3cb821b126215f426183f70ab502be02283d7025e219a020c045008223b2029c7bb0b7e23cc3cf8516808301141eb8867122a24b40f385bd01721a5c4ae86910d52258c48287b911ae15c41e884490ba2146c28e804111060e1c3cb8bcb044222741a38345015206043054041808a24b41eb88670fc60e8406589150ae2079c2de83d10892147428d85cf0ba202e434b89530a66165434a86bd12ba1a644b686d50d22265c10c86a9022a1eec48287b911ae0c141138177022e0104424889d07060d1c54683ed0cf6146c2e783d103ce15c429980cf0286050423986f5084e1004026865080830f442b882bd119a09140208053015e0ea40cd813b016611cc27085170a22116c27d8507011a17ec14985bb03d608ba057c389015d05de28e85cf0ba20f4429987b90fc6235c48f84a5071e0b842368937019e183427083c5100e190c51981b5180e14440bb850a844f1f8c2b881e70b7a0f44224851d0a36173c2e880b90d2e254c29986950d7a1a644b6869104321ee446b84a309860b84238846d126e247c4ac860d084e0f1439b86431466167460382bd030605ec1d44115808a24b42c78883008a0f5c43387e3122a150c28c82270d020e8406585bd0f7623b41fc88a307a219e4529891f03da045442482d50b4e1abc3488951019e19ee33d88068d5f01142d383d710ce0e843f180cb070e258c4cb8bcb01fe126c27d85fb0b661724351c45711891a061d080cb0b7a245426188ed123e228c33cc3d114a60fcc0f680cf1092201c335c5a70cf5163e02287e3125a0c8411344498a5e255405c4227808a0f5c43389151052079c2b2851901721a5c4a9852f07a223b2097cbf5113902e6521889c808b163c02283a10c622672022c58f008a02e41d080cb09d618c423e8227191102e62c7833907ae163c022812f074218c405c8325089226844134665870e30944e8869103362de2224c3a10c6222fc0f383a10196227466b82dd14861a444b186a914b60d1c1a289a1110213ac3cb87a3015206044de821d03ce290c348896314f22684480869712ba0b743b4809b0a36112412583d911d5182e1ec824b08930af4161867887b3013422440b987ae163c022812f0742032c31880b909d611f44db8227826a2aaa05cc3a1019618c445f856503ce146405c416d804e05b2097c86306720e84318812f13cd05561a681550bd904be1d080cb064a20344268631044a10d4097885f109e094c35186d30c16215a097cb13025e127a022c3a10b1e011406583d90672089a1ecc049074218c41928879122222fc1ec8387009225bc348896315722c72022c3d7008a2172318c4cd0195163e1eb86310f86163c32ec5870bc918f65898bbb19062ff2318c7c70b1e1f742f2855f133a01243ec84eb117e23543ef823915b6186e28c809a8b1f01245e243d787420bb4022858f122a1f8c074832d07ae2644065458f86621f643ee8331098e13ac4ca854b8bda2a04219847a87b30ce440f43d7899204ca13fc0f101ba1d420a8c5670ac223a2085c031049500d601b80350a9501160b2828f0092219c3f18a03069a0dd41b98807113a1afc49889bf062e0bf44418c8d008901861718345068e097c1308263028204fc0a180610752069c64e8151134a199c4ac85990c6207bc13f86830d450186171834504c2097c35c86bd12c618c433286690c0a01e4066805f03de0f6c00c861a808b0b8c0248849057a241446b87b9125a0f6435686af0d521aac35080450cba1ae43b6804304a629e41d4819f034e327431b80790c821c543a28b190c7a146c2dd85fb0b1e050405d810b00c20f5c27185028b1f2c6460d8111019a0f6c243847087b30124424892d03c60b8c15e890511ae1ee41a2834704be09841318141027e050c2c785cf0cd6069c64e814f02a605444d2895907b2166434084728cd7212415e890511ae0ea435c86bb0d7a258c311825311da233430884488b1f0b8c1a3813f02820d141308049125a078c15e890511ae1ee433583a9034e163a335c2e311ae1ee435c86bb12c626040218b190c7e19ac30246bf80921f8c14789bf062e220c501889d05c60dcc4248375100e0d3448288d70f72297c3ad869f0d560d141a3825f04c2050464e89590cd71844476458f868a0d1c12f826104c605040a181510c6618144d283d90b321c921d7c6550d720ebc1d683ab033e0ae430a80790e321d1c334858f0ee21a9c35886308b1f17d42fb85bb082a16442c78503068a1174660465585c6258c354899704a60d142fa82a10b2218c42dd81eb8cd61d1a0b2c3831139057e1198310828f0e2c1ae85f1018606940f586550d7e01740af816509c6051a39dcb7311111cbe18a8cd682af066c0ab472b865a2132381cc630fd51a161a983d50f960cb4408463185c62b6412944b987b211d21ebc19f193a1c0c1eb89a508be18c21ebc4b90c2a1c641eb89a48973117c27e8b5308e60f4425c43d78a060f5c4e144d782f21de426b45cb82f21e0426bc5f7021b)) (q (ReplayFast.packedGroup 6 0x20a449688ed0f72235c0208915051e2be44338a03069a0dcc44e816f10910116020811f0156012402284bd02ee12f4191863c808b012402282c3008a055c0244045822e02ac0b28041026e2274191804510c20d3c16e81551232248c43e8cb70c3a210c34f81ed127e30920aac91910fa04241178800826f012405584c70cb9012605583a1022e04dc0248155046b161c5dd4137822e02ac0b283f7026e037c4f1802d049e0fa461985a0845f069406089a8826f012442e88bf00822434488822f0ffa227416e81370c3a1a7c49f86ab14860d140e881ed04ba20fc16685a7051108be060813702122f3a08bc32f015702ac08b822f097a2672117c0ab022e1c1411a40ab8156010408b8823023e0e84260822f009209b440f422f8982089c024881e815702ac08b822f097a05de4d08176845f02ac11a41c786a20722055c1170082047c1d084c1177626842af828b009209b40208165074208bc02a889d122221743d288f11226079c1e68c6705ba146463e8bf50d221a5c354895d12a60d141a382470a5e163405584dd038e2f6a145c1171776157c26089a10082089c18c804903d6238c4898879107e015444e82bd0a4d09b65898abb09d622a423d8aab0866009c21585ed02ce03cc4fe8379001e085403f80a104d9089e5898abb09d611ec17f84330bd9045e0208117113a089c024881f02ae208a113c3a105160124113815505870b0c1d3c3e106d50b0e2d08bea8517089c39c831906e60dd448c8801108621f415e86d0844f09240abc4c71339045e0b28041113a089c02481171032215c47488e3069e079c47384c709d6042c4758a2d0c35045e0248117103e208c26384eb051626da08bc22700aa045c02288611246079c2008c0f057a1b7a0aac46f10b9045e02a82270092045c0aa84c709d6042c0ab84ad0586066c0d283a71556145c22883e70802266c40180ed07d611ea200c1e70ae218841e643e790c6279c134857107de2c3c46642c38092055426384eb0216055c256805505860d3c16e899b01662752161c4eb162e0a2e22b8bfb1555055602a83a110ba244448688f11186319c16e81e70ae20f3425686910d321a5c3548a7112ba0d141258247052a0b0c1d381c71646040c094411780aa089c0248117098e13ac0858157095a05540cd81a50a2213ec2fb8771129e1a6c5bb826905160f344228b8d15350f360f38a4285171e9c521426992921faa0aac4eb051612640aa83ac82af246c42f891d03ce15c41a7861a822f047c42e8911022e079c53e815713a1089e11383cd1032239447384eb04d228044d74269863209a443986d10fed0f3611383cd104601541f38b37124620041a981c91086195c50043e789ea0dd41ebcbd50bd90f361138319098e13ac134810b14020f3423e89b705fe2a2a1e6c055078a06941a983cd07ae310c39182bd108d0f5e43f81c9105d0f3648d81c910810f163ff87ed18862012145c4eb098e1af42a98c03025509a62638c16844f08bc11382358092243a117c04911c5089e024881f122201540f5883f06a207240d287fd14fa0dd45ae41eb86e6079619e876a83930af45f388cc82ef0fe42844137864621e2097c6250dca115208dc0f101ba0052022c04511cd045e0d280c1162104564cb896319ba010a087c8a91685042e26389a081cf12f408d4045895a2462020c3a107ae01143f180cb0082042c08a84c91322043c07384eb03a21eec433892d0de207b4414884908f623141668aab022e09a44794117804e0fac219828a821f035c668410b822e043c02287e300820e8406584eb099226140854117808a043c1eb8867022e220c16d83870fc601041d080cb09d613244c289910b7a280c07180e7184a179c3a7869108f622741bc81f30d52009c166834504ba0a2a085c10b0e9e07dc4f14117821e0114643411589d613244c28114821f01143f1804107ae0e8406584eb09922614087811582161d3c4c88a0301c60de42d788c482170f9c085410f808a23b41eb88290082219c1d087e3019613ac264890511ae24b42b88165113a0d3c16e8a4301361a4434b851b1322280c354895301c60de41a3880704de11ec46281430796107c09b85328217039c24140b98aea193c29c8235015f00b41e3405387120e2c4a78677198e042c1d9404187ae011443383a10fc6032c48287b9122a01042cf85bd00a607444f1853f0c9e20a41e5893103be079442482f1113a201c1c182dd019e259434886990d36258c354899712da2ae41a388830286050405785d508e6139428f40af922a117408b4053808a01041d087e30196167c057858313c6037c4f583e908ae17342e282ab049a014c0878c32815f01141eb88670fc60e8406580b90d22258c020859f105205940578883157224c42ba8c950c9e115c2e281cb00a6043e26183f6815f059402288ed07ae219c3f183a1019624542de80b90d22265c10c86a90082149448288d7060a02bc2e8812f022a231444e891f083e0d1c1a284a509b2164c0e486dd0c1e1904291870d08720fbc2738501148a0504087412f91da1a444cb8915022e173c34c896d0d22086448287b9094a162c23683cb079a0f4c1b58931087213f428f40af82ca01141eb88670fc60e8406580b90d22265c02080af022f247c08ac4c3022e167c546849d07f213ec2ba8c950bf6) (ReplayFast.packedGroup 6 0x2ac2fe856f0bb61d844a781c70f8e2dec59087ca809702ac0b5804b028a045c1908824822f00b42fe815d0ec2253c08b8803062e13c4431877b195a21120aecbd70bb5045e47e88cf0f6200b42fe8cc7062e218a025c16b005a051405585fd03c21d543b08757132e253c34d894b13ca0574025811700e607c41ad809c83e3027401685fd07560eb404b85f103da0ae417d82f301a20b7c57e8321117501ce01685fd0ada12c41e8848b00e60d340f885950bda138423a846d05de11aa0f8c3d1096215b421782ef0cb501ce0f8866b0fe61de403941f1987a07b43c0883500e5045e01685fd019e0d7411383ab075a17c408b81f1034e067c2fa82991875012e01685fd079a012c446409d84ca1fda025c1e70ade12c41e8842f013a012c2ca846b069a2b12113c0cf173505760ae8317064220320bbc19f034e0f44258856d02ee0ae464e863b0c5e0ff402b812f019a10820aec761129e00b42fe815d062e1fac278877b105a2ddc42741ff8fd206ae5bb87ee82bb0c5c3b0894f005a17f43c28755132e05e43af86d50eae27944a5872d10ae12c41e8815902ba0f5415d83d1005a12c42fe844f0ade0eb464f819f0d96056c1fa83fd080604bc1208425085d056e1e8838f02b627220aec2390bae150c2c481aa82b31d5c4a58761129e0eac1d8815902ba11d20eec6390dcd06ae15a85190ade19cc66a859504762ba42e3407387560eb461e809703ba07c40f686010cc21a240d58073058907862ed856f0ada0c8440c416b805a051405585fd0eea1f543ef816b0f8e05bc3aa8761132e253c09b87c109e21dec3e2835b039332f457e83ac826f2b8c09b41c7929e1f543e78775005a17f46638cad0f8219ac3e2416f8bb615b43e9416b805a17f45bd87cb0f8a05bc2ed8761129e2ddc0b541778ce609e466a416f8ade05ae18a87c282cb17d41d583ad0532025c57e82c50d1a06aa0b1c02d0bfa15bc0b141618016000c3a841458706224c0a28cd682ab00b42fe80cf06ba045c4394145805a0e0c05585fd00922264427806d0fde13c43bd8831142a22340f6856d09620f4454f85db0ba22c9a09bc02d0bfa0d743e981178ada12c41e885db0eae252c36440ab8742032c14787d880a700b42fe80531881012e0f386e90a5d012618b87ca808b2f943aa404183fe0d02016c045124e01145018045124e012401684eb097631e40168049162602cc27584bb08f601140258867113a0b741c1834d0082047c1d08abb08560bd42878aab0d2213ec2838167037e265c2fd83790b660b42016c34d00820114025886711da24143dc83a1122a12cc06480ab105222741c182dd16361a4434c86970d2a1aa44b689530d7a0d1c1a2802d10920ddc40381a5027e27541d48051052a24f2016c89d10ce245406488ed0966241446b826f04c60de40a68117125a037c4f183cb005a2a7423a83e908be107c5b64117819212cc0f683d10b5211d42e7845f0a6216645b640ab808a012c4338041122a032447684b3069a012424289050f72235c02a8af9113a0e0c16e8b1b13aa1a4434c8697034a06840d489630d5229c44ae8807068a0d1c093837701522124131825f04c20a5c01981e10ca618d40a289808097011449380451406012402288ed00820d34594837306ea212440381a500962fb441482bd07521af42a98bb5122a13ac25d8c788097012402584bb044d012e022804111da2ca444e837310920dd440381a5125a02ac414834d120a1ee446b811f0742245425983d10186012c15c82c1022e138423a86ed0dee1aa432f816100c30ba4535404b81860f4425981a501560ea435c86bb0d7a1aa44a5855308e2148409585d300960d1c13a8345027e01841308a3e822f24b448a82b5113a0dcc424837516520d342f388c508ae17342e4855f0afa16cc49885c100fe021c0df851309f617ec18a89a305c6220a055c055038d012602289271406011405588670092010409b88490b5a0ddc40381a50182045c27588c507c2115c29f82850879045e44e80450156219c16e834f11da010448f84ad022e275402a8828826f02ac02480450082047c1d0826f06f213c42cf88c508ae04dc268850f17f2145a09bc3e1087a05ac2404117808a02ac433889d009223b4020891f095a245422e8b1b01921a6406f896d12e902ae0228927008a280c44e8383009201144768041123e12b41a6837306ea212440381a517da20a402a82bd07521af42a98bb50256245405984eb19cd01260228927008a280c022804111da247c49680ab10ce22741c18049022e0b342d38377100e0304462896508ae1a444ed85c90e5a157c2be85590b661a7208bc8ed123e24b4433889d05ba0d3c1fb89050f7221240f68a430d22258c354861d068a220c1318261022e324c498411783da290c34b89530a32158c61f8bf5188a166423240ab808a249c024804511da010448f84ad120a1ee446b889d070602ac2758a0314020d341ba8849100e069418a888305c60424391861d05720b0435086a50d5a29c41a2834702520494130813f014e2f4a055c049008a24b44768041123e24545018375100e19240848315110501260228927008a0124476804110520154496891f095a13ac44e8383140602ac43386f10802303c15e880705e22122055c34d00aa28041ba8849100e06940e44049808a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e01685fd09e21dec41883830b950096039802d0bfa009416b8761129e06aa012c073057a02ac018859f009600b42fe81b509e217b41ba805307561ae435e899703220092029c2bd005a0e0c446888f0f1a2224427857303be014a039c04b005a00c405585fd00e6128c25888190fee2fb44f184f1111a215c0e883210cca21ca039c04b005a17f42ee808f00e6056a047c02d0bfa177402580730ec2253c01685fd07560ad43aa899702f20eb4018859f15fa17d465e85b30efa160c2e340738706023c66b406f81be160c5af401f819e007c364404b806202ac025834d0b3e2dba025c02d015617f45ce806f0f86012c3b0894f038e0eac3e382bd16f61f12037cb9d00620e845f680df0b0623dc4b8806f029a0de2037c0310b0625c43e289e303a22fb43e387d50eea00b42fe87cb05ba03ac521404b965e176a018c3a100021f64018881f065a2174633800100961ff405584f100de1dec41f406f805a000402589110f4a23c40a285fd11c615b407c85da80630004018883f00de0d340f280aa806300b42fe8001122215bc2ed87610cee253c3aa899700961f640a28cad0062217418b887880df00b42fe8001122215bc2ed804b0f4a23c40a28228809700043ec814500961a14016891100de03f447887a5005a17f42ed87550ec2265c4a7807280df244401688c30f4a23c42fe806f10ba07b405e87610bb603f62b688e2817b253c34d83ab075a10fc15c8c9c80df0cb440f404b805a000448888c30f4a23c40a280ab0bfa15bc0b185db10ba1d844a78ceb03d620fa000c145015600b42fe804b00021f7c43f806f100602f4278877b11d221142588165026e177205ec00100de200c025887f005a051405585fd09e21dec5eb88450bb604dc1a8889880df0004025887f028a02ac037884501fa02f4431835d02a903f647e88cf0f6202f4431835d005a17f4247815c817b0dcc19e8c8880df0004025887f005a17f41af806f10c60b6c0678a5d096223a2037c0010fbe01bc196882480df00b40a285fd19d61af40c8815c8003012c0a280ab022e000405e806f069a05940ac832d02de0d3c0bb84f101f905de03780ab017a012c0a28117000205940ac832d143205be3f5866b10590596137835110220cb450a406f817a05140258001005a02ac2fe806f02b6176c2b6809c82b700b42fe87550ec2265c4a7816482b3202c33587e680df02f403781450096000408b802d015617f40ac81370bb6177416b855f0ac215b425184a7036a13c447585110a2e23943cd850708b6115c04685bf180a2ef209bc02d0bfa1d544b1899719ca05e409b4159805a17f440d877d026e2b442ed4137805a17f407cc7550ec2265c4a781c8817b051402580010d0a01bc0a2804b000200b405585fd01f202f42ed856d026e33a40ee40bd8eaa1d844b18997129e02f207cc06f028a012c0008117015603e40ac88df0f32223401685fd05c60eba0acc14d005a17f42b085db0eaa265c4b1854304de0fe42fb84f909f6130c24d867f111903e601685fd0ada12c41e885db02b21d543b087570ebe258c4cb894f1296279436a8ce502f203e20aac0cf12a204de348869512c6265c35e80bc81f30eb40ad8176817b00b42fe817919ca01ce1d583ad034e067c5ba406f828a012c0008117005a02ac2fe880f00de02f43b08757129e1a6c4a589e510e601cc39540bd8bb615b4439406f82aa1caa000c02d0bfa15bc2ed8755132e17d401685fd0ade176c3aa873b005a17f42b785db0eaa1cb44cb8179015604dc0b7896319ca07843ab89e50ec219dc34d806f05b6079c2a28693099e2ea410e80bd08d600044c087450a3616ea037c02d0bfa15bc2ed8755132e02ac3b0894f0cee04dc0b7803103ba00b42b785fd0bb61d544b187610cee265c4a781d50062075c396817919ca07843af86d50eae279425883d100de28dc07c41d799ca088453c82bb17520c245be836303ae0b9c35a40f98b761cfc39e87470d961acc1fa8363012a010c07c8614806300b42fe81790ade078c15e82450762092c1108afd006105be01685fd0ade176c3b0894f0fda13c43bd882f16ee21aa09bc0ab005a17f42b785db0eaa265c0bc8761129e1cb44b18ceb03e233940f085f5005a17f42b785db0eaa265c2fb816f06ba04da0b7c02d0bfa15bc2ed875512c633940b78761129e33ac0eec1dd10ad04de01685fd0ade176c3aa896319ca1d844a7844f132e05e43ab89e517420eb40cf863700f218cc38a87450b76104c20a851b0a0607a409b41f182aa20bc4268373067a2cc2037c02d0bfa15bc2ed875713ca0f443aa89970bea28dc2fb84b10e5a05e44b18ce503c21d7c36a806f139232e421484230a56101c11e8c6e80df00b42fe8755132e05e43b0894f09fa14043078ba70db6198c03783b083c300b461583c115e90756672802d0bfa05e4102416f805a17f42b785db0ec2253c22784b107a2056415d856f0bb61d544cb81790eae27944b185f50bee28dc2dd87470c2a061427f830b03aa0c3a09bcb4d19c5045e01680ab0bfa1dd43ea87c9022e04dc3e084f10ef61f140b587c706b607b461286910d2a258c35e8baf0f4505ae1ba8a84826f02ac0b581370f8d05ae01685fd02de1d5c4f28761129e1d543548b7b0f9628ac3e282e30caa0d1428c8561075609c41394117805a) (ReplayFast.packedGroup 6 0x22c451085810a81089e40987cd1342229462188b28443310c4864183805a012c3ee85fd0faa1f3c3ba82270bb61d840c187c304421f0466387c7045213ac25182ff0a9508a6275822e844300b402587dd044e08845898836844300b42fe85db0ec21a6c02580b301de08820c1c02d00961f742fe82270bb61d8434d8837162602cc1148183044108a6251804b0fba13ac0168837115208a458982330bfa089c2ed8755132e08dc007831501e508de01685fd0ea202b4470831109f60dec2fb422184421f1a114c02d04521f241c385fd0faa1f3c3ba82370f8e285c247423780961f741148761094613ac11b827f045d08de02587dd129e1f241c3802d0bfa175c11b823b182e1f043e58685042108ee1d08239068108de0fc81f50f8a1f0c6758a1b0f8108be251847c845300b42fe85db044f1f74025802d0fa615b43ef84eb03e508864b287ca842b26e418f84c70de5084617186b10d4e0c241a2821b199108163e1834d06da0da43e287c705ba077c54f41f3894612c463c87d883cb0b740f6835505e50776237826a81af281452785ab0902035c29f41d588ce22dc124846e838f00b448b801f0fc9035e0e8802903ba075406b81e503e622c4108821505020a1c4098851116a02cc1a682fb127e1d5c2b785df09461e4c45781c709d6026c50285191556115c45988f30b7e17220f9c0b303aa0d340ee885103a2035c40981e5116a0bec49f875703e615cc45241f3916a177c2518c7f115d07960f288b1074e168450241e581ae0774014852503aa084410a81c70196131c09a8aab1409071e1bb80f281af07541a681dd10a202cc0e880d703ee22c40f288af038e161c45a41c785f624fc3ab82050d2e254c0e3857d116507960f288b503ba035c0fb81f303aa074411080e306f1088642888b1069a02cc3e682fb127e1d5c452821f896e2b5a102c4a303e3177c2b688a483d3131c45740d781ae07a445a40d783aa0774014874901b60de40ee885103aa0d340e880d70f9a0804458888705ba069c45241eb87260d1414e85f483d3161c0f2cbdf115d078648585ec83bb0c040eac1d5115d075e25d847a83ab13ac0e4c27d0bd9071e4f783cb0355070626381ab89d611ea0d3c56d034312dc54f419f916220cc0f18812830f1cc42b0871c830712ec60b417d85c60df430e417787c22a3a0b7c4bd133a26841fc80e682cb243c25e891882c71c0437e86a70da60c342e8854c82bb0f8429c4093812625420adc5df12d218720acc4b50ada0f442ef8bc90ead05561fc84a0828f3154491414585b60b7443541218d221a6410c86d512da066c22e83ef0872124420284fb0242114455184e10a25007e00f81b6826f15b42ef894318b1045e27b85b100ca05d41468173031202840e0404180820c0a07ec4a9090a1ea44fd8a108157061c05540eb82fa31d2055c17d03062fba04bc8d70f722414462841f1349024e084898a811720744104073818e12e200fc073005a17f425a85dd0eae252c3b0869b129e1d544cb86a9051e022c075801f01260e0c58d8b6302f20eac1d685f50f0a214c0b78097053202ac030841881271fbc427866b0df220c40e881ed13c6226200fc0eb011608e401685fd096a17743b0894f074a007c049884e81d7022c01685fd096a17743aa89630e5e03ac67283150f1103ae039802d0bfa12d42ee8761129e022c075872f07560a3c3aa899704720eb404b81a101fa0ae40bc875712961aa44b182970d8602ac0908117081610442738b96822f031c60c857f00c20c5443540fd82f21b1407c878116e903e6335855481d7022c039802d0bfa12d42ee8761129e069439783ac812700b42fe84b50bba1d5c4a580c316ca1d8431381a516e201cc4a783ad0cbe1a6c3aa899715ca051a00fc073005a17f425a85dd0eae252c3b086270d36253c0d280c3075a0ecc5b8812b07160e2404982c5127a1a2c00f885881571c242fb408b80e600b42fe84b50bba1d8434d894f051e119c045826f015603ac0b78b1b0cd61fba075c073005a17f425a85dd0eae252c3b08627129e069406183a5075a2dc45b2884f111e2ab4408408b805a17f408f80eb01161f9c40884f10706292400b408b805a17f4045838316ee0eb411b87e881171fbc41884f10116329a075c02d0bfa06941d283b3198a2042055c02d0bfa047c1b980ab07060e941d6819b002e13c427787fa80e70a3c03980bd86a60d3451580ab867a30ba039c28f0e420a3c024c4f1069a17b42d28b4506a230ba012c031005a17f42cf80bd004a176c2af88fb05fa14ea012c0ab006202f410f80490b3e01cc012802d0bfa1d543b08997129e0eac67582b50bea16cc2e4845711b902765ab809c817b0124016802500e600c42cf80ab017a17f442b84b10bba1d543b08997129e17d41d585b3056a172422b8b168093009403980310b3e02f41c18cd70092213a05ec02d0bfa033c05e838312ca1a4434a893f132e1af43ab85f50756176c2d982b518ad02f601685fd111a223c3c688890962331c12a409d954e14ea039c025029a00b401880ab0bfa0e842cf806f102220641c184b10bba1d543b08997129e17d41d585b3056a172422b89b680df2fb406f858312e20de447b40538b3e01ba012c073005a02ac2fe8025013a12c42ee87550ec2265c4a78ba100a6135c047c3830fdd)) (q (ReplayFast.packedGroup 6 0x8ec498827d0bb9038600088650fc224945448a43100a074433589e301c109f63f0823b01ee24c204ec59f013909d61cc889a8477175c11d8933124a09f44898335104e1f844758055063e13ac13a8485146a2204084889b161202cc4cd4275924a244c263891d04ea192a13ec7d7124a23ac00088650fc20cd44138af91256095402a84b307f2032413e891d0982254434c8a710503089c093425584aa249213ec7e10002219406489010f6a006c4c68aa309c209e20d9c1b3170d09e60008865069a17b45c3889b0b620d54423427587f22ff2139c36f09ea0902138c3910ca909b616e81ed034d098625f847c849313d42cf8a98834b0db448140e1908e07b44954001849222cc0d282491166226c49280e11226007c1308001126509962b688ea84c3226c49280e1126609244598913003e07e412ac34d0479052e27584c918f1038612488b301c22204275837d05c6095407487e104c21d544b1861d123a12ec0a54261849222cc13580f71499095612488b301c222041be82e3162624744fc87e10c3a12bc4b18755186109261b48248808f011c30b423d8b3e08f42f64249924a08f4120c5ed0b4a2e1a11ec4ef170d038618988b304aa007c48980e101ba08f418a8827063224c449985fd19b2211c4758a6f0492298211ec319126222cc492893301c2001412a801f1226037411e8315104d08f6495801f122617f42b785db0ec2253c11e880509da12041f58433156507e6012891281c322cc0708913003e0952070c31511660c6449881f901d21f840708805126617f412086bd032229bc07b85e083f307e412ac3170fc109263b0894f04a907e618c8931116624cc2fe89251626247425782490ec2253c120880503f20c54423882704ab2ddc44d4249863224c452688b284830c64498823d8bfa0e9444d423b926600b44594237896223aa0fcc37103f20c0a070c0ef01c2244c00f87e083f3081c0fc87308297052c63c892a82972c4c07487e10a4a052c3b08235843e23aa0a5cb1301d21f84059862707f223ac55d8c4d096e127c0cd814a834b00b44994125860e2c02075c0f71202234c3da80eb126503de25b88ea81d717f40d280c1149a131452e89cf0ec20e2c1c482df0d36189c17d8b070255024605a85ee80f315b402cc02b1169006e08480c905b61bb437b896304321a6c3138c69061a291417b8127024a03ac14f889f0036024402c807907de19a407b422f86de240a0e1c85b1629060e1a38345027e050458540a783061f82035c1eb003a0d141a385f50b220714053806a814b07ac00e83910086094c1a285f5014a070c33e40ad825a02b45e341d5883a004c0048011078e11ea090c481086e00241f540f7847a27da055c01d05de303204cc391022900ae11a88130132214419883190f9a21b445281d5005622ac02888ad188622cc08588ae805722bc0ea88b10132214418c823510260cc43e688a509660154436802b086a03dc45980ab044a310c2f188ad03d207440cf8121110e1fc417180c30453269c113c0ff093d07a628c83d10ae21bac52b40f78132214418c83310f9a22940ea88b10af62eec456822f018603da0eac09910a20c6411a88130b02179405588b303d21bcc4574099813222c42c085e504520264458823503a9026611a8813046e0c943e6809911562be44524099846a204c04c888705ba289c179869712a622942b888af0056042c4598519044e14ba11bca2705da08d4409886d067608dc31885e4846f157c2c0857b116222cc45281e712de146434886970e5a25744a98c10846b175c4e3832310da08d42c385e5065e214451388b7045222b43e6844d0722221a11ac58716921792114c1e91155089e1e58a50838312541fb41ad8ade25ec34941578ade177a090c371060502ae2f280ab10a20cc418c87cd10da2294621862a81ef1fc43e88894815702ac04cc1e7013222c2055c5e5114a289c31588af099a131c3e688ab0192048204cc1d103be25dc419402b80562292049c39110e100ae01588ae80a3039c25e88d0805702cc02888b100560cc419c84cd10a2204c192886d0126268445940938d261a5c4a9895d0ae2079c28c8b0514ae0fec297402b812610d401588ad09820c645fe402b805622ac02888b101660c64117409390a2289c01588ab0f9a0144458885115f2204c0598235115a0fcc191886c80571f3402888b1005602cc3c888a7098e042c21a88b30a32158c04983190646214440981e7144e0264456849f0136046427680f281330fbc256805503ce158c28c872705f61a4434c86970e5a29c436a895d0a8e049c2018405020e0f3c04c8ba9025d024e02884c7086a21b407388ad0cba089a028c05102ae22aa028c705115a02cc3c888a708ce117425281c1065e0ce419188510f9a03dc4368109029a0b6c513898d12a2024c22680510d2202ac4b18993035907062338248824315ac02a84a505f604845a8402b915e00ac01480b3045208dc4288a27047621b416d81c1115609044d088b30a32095445283d10ac6093a12ac85103da079c41988130cd60ce407b424f93da0be2120c4c1114a0fcc456423b864a0c8c3e68813114a2be40e088aa846f00a40158229115e03c445583190662229421a80b3045e22b42608bfc845f0cc43e6886d09660f4422e81091772015419788128453) (ReplayFast.packedGroup 6 0x205ec5430b8102962a183f8809315d4000403d8af6000201dc00d0016000c3a9801f0f2600bc3dd833506561dfc3c380eb005e1eec07b8305007e08e46218a770f6d00e6017800d0006002c01c8749005a1efa01cc02f066a1eea017c00d0006002c017801509de1072017c00300160034052871f005e03dc3df85fd0f261ebc592878300921e1c01d8361007a254449f8757017a177c2af80390f6602fe2cf815c817b128c56087ab09561e6a01ec00300160034052871f164a1e0c3c38361007603dc3a9803d01f6254434d87610bbe129c25a87ab017a1dda024c369009100f6592803f007a0034001800b0abe038404080be81c3157c006800300721ecc2cf809d0a760b4c10740398abe00f401c800d000614942b78217046e1dfa05fc55b030d029600680030016005427880a5009301242f640a5801a000c005802f06de1d24029c5fd0e3501262d2841c807702cc042808300f600e401d80cf018227143bb84c913bd00be07b81f900921e1c2ee87610d360034001800b111603843a9802f0f26014c38f835719d100be00680030016222c07b81f900921e1c2ee87610d36253c3aa89630f2a1e840178c6b06fa290c4b280bf0f4605ec1d6405380921e1c0298111001a002c00180e10ea6222c07b81f900921e1c2ee87610d361d544cb86a912c60b6c3ca802f07462974179877706661dfc53480a50e35044600680030016222c1aa866b0e15038600680030016222c07b81f900921e1c2ee87610d36038438f8111027602cc4a8834d06aa06cc38541118006002c00680f703f217743aa896300a6132425d816102221eaa09dc0530006002c006888b01c2267c38f41118212010c38d40e181ee07e402487870bba1d8434d894f05b6014c01c800d000600ec0058a8906ae1ddc52e84c9016604ec0cd81bd188e1d22024c05303f203dc042808300f600e400680030076002c02489c501c217743b0894f02221ddc26480e90276066c0da871f11160df41a983ac822303dc0fc80e10bba1d544b181110f5601ec042808302fa28ea070c1110f5603dc006800300161e4c070875512c60ca40b08109047a09aa088c07b010a020c02489c500a612ec560404980921eac0708755132e044407b800d0006002c44589ad09f600fc01d84a0817b00e401d84c313bd01262338053001a000c00582410e9206dc01280bd00921c7a120c24106521dda120c0f7001a000c005824302121d544b181b7047b010c445423b80aa2baa11bc2d304b507e6070826b0eaa265c4b184a301ee0034001800b15821eac44589ad090e010a070c5db007e00f4070879b0ace15b43db8c330f6506ce27a85ed0b621072088c00d0016000c38d40f7801a000c00580150f160214041803d00760c4420e839f076a13bc54540eb95f21eca012c01f0049038652585da80a7003464b400181d622cc11d800110ca014c07b8913019e201405980e101d606cc459405381c203ac459823d00a6247407b81f9122503de49280e1099203ac45981bd04e5014e02980f71226038449284c301d622cc0de84eb0a2e075c2158aba81ef038449284c300022194029892b03da03ac45981bd01ee044428884f1100a0fe4475836109aa099425882408223249407080eb116606f400088650f6e141c16583bd063a0ccc1a68881104e08dc55840f780a624ac49980e1124a130c24285d701d622cc3db80f709f6141c165811100fe116c39483330b1104461bd800110ca014c49581ed01d622cc070811f0f6e0e6c0468881028a226c14989f106aa1a4443886a9132e0d1c1a285fb0152060413185bb0c8a044207bc00110ca07b449280e101d622cc0de87b70a2203dc278839b100a2204475836104ca12c4506405384f2247413a8913124a038407588b3066e24c412a8001098621943db889b05ba0bd449f875700a6141c165809d0abe08dc2ef405381d622cc489892501c206f428884ef00a623ac413827d89622b1a13cc1f9122609d6070814b124909065068880847b0cdc49841f991d603ac45980e1066e24c40fc84a5000221944138a6f03be2b1c338876109c21a6c13c82fa847709f442341f981c203ac19988b281ef06ec36c40eb913624cc0008865069e038408f8925005a17f40fc84c909d62e1c23e8aab0166066c58840e1800208ec07588b301c20d0a075c23d01d60ee412040eb926603dc489823b12621f8447584b704ea2474075831b1102042414287610bbe087c2af892b02ee2e1a142c6a70086226a075c0f701d6244a13ac92501ee244c25d827395562e1a0ccc1990a15094615985c0847b249407b84eb122503de07b87e10002219411e825504e908f611e80f70fc2007c459823b126212d40008865019224ac592884703da27c437c8881069a0c6c2f688270b2a15bc62f423d924a1f8407b800110ca13c44028a89113503de11d89310fc212d449f87570bbe157c00f88b308ce03dc492823d076e027211ac56f0bbe1d843ab869b17b2317c37c84e110ed03de11a892a81d7209c075893f0eae08ec49887e101ee29bc2ef40eb924a13ac13c87e10002219407588b304fa09cc423880503be0942075c92509d609e40008865047624c43f08285108e19ac0758804850b00044328a69113509f6492836d067a2e1a070c27d0ec21a6c070889a84fb08ec498826b0bfa))) (q (q (ReplayFast.packedGroup 6 0xf2c01389230ada29841c381750ec21d5c0cd894f13ca0eb41d8801510c20dd445787dd003e243c4bf804103a2210c13d853280e7006445787dd003e243c00a886103ea01cc1ba897e80e7005443087dd062a21f444b8801002a21845f68923003222bc11c835300e502a64918073925217f41d286b90d7a09c40c885610bb5006600a832710c1005600a8073028e08b44218019015222bc43e82db124e1f7408289270fba2fac44b85a5183a2004544893f0eae205c2ef41058abe2fac44b817706aa248c0f681a711cd02a642188af01520c6c41140a9924e08e4154893f0eae205c0544019828e22bc18e8018815304144114019845a210c0a382a7104621f41548147054e208c5ea8015124e1a444b18147115e225c53c822d10860d5434b868312ba1aa416d81df0f5a232c47c892904a6010c1c8821d068a0d1c13180a903022fac20f8c1d1002050c4a28603134a1cd44ff8019057e166c2b7824a8557094c44b42a994d2225a153c333115d060e0308182845b051c457829f00e504061298043045a04045b5429f8cae2c9214ec2dd06ae0bca0eec0c1130505962518a9e828f32641d08015028e24a44938165149a1d8434d8755132e1aa42fe826f0f5a232c44b82dd14860e0c035896482cb032c40b8926828f0e8449381470196205a0a3c84307421eb446588f91252032c3ee85fd00a6225a039c1dd00e60054493814702c90a663b0869b0eae27845ec41479046243c064814705321d8434d829c8533208c48784b5020b2b1c4734073802a249c0b2890f00e60c6c43e407397aa032425a829901ee157c49482db05a61eb446588f90b8e16cc14f892311f60d341b6836f112e0e8c421880107221a4434c844d10e21aa44cb896d020a040403083450bf6137c1318b670e261c444ac86ff09ca01ca14fc0c9096a0a6410f88e685331d843ab869b129627c44a881d1069a240c49181ed10862c94270847507a2239a147c2a7051d05963ee81650666208a0b2c015124e051c11c890f02ca248c4608298853b288c17b429991ce2b4c1e8842f0bbe18242ca8757019e252c4f2880108d60dbc5624165828e243c44b82dd02ca0bcc49f875711ce2b4c563414783a2079c0ef8923034a210a02dc3ed14c9005602d80150742077200ac05b1252243c00a88af066e1f744578335028d05861ab82f8802b175c44e890f002a22bc39c836d06de17ac0b0416586aa0d5c42188010b5a30745f54015915e095c5f580150b5630740b0c843100222bc0b083370fb9058647382dd06aa22bc19a882303be033c17c869914e21a444b18697119623e4448805505322e540b08a470a722c7c1e5805f0c2d016e2eb8929005a22bc32b80151086016c19b87dd11ce2fac1f085ab183a14e4400829d02c1016e491805b1046175c0168335115d016e2eb802d115e195c12b801510860d5416e805b18f616542f6836f10020cdc473829d0fb9016e2eb802d115e195c00a884304ae119c19b81650fb900561b681e100b6274c00a85b1002105962eb802d03ca1a444b1823702ca291c0848042853b175c0168299818222bc19a882303be036402a869712ba295c523429781d20982057c2250a320b6c064881513e22c145548109020a1a4434b83f10e5a25743668a290912013c30a4003800602ba05cc0030171043e001810e8527000c3b3428f8006241a146c00316850a2e00182d48513000c1e3426d8006106a128c0030551076600182ca811b000c04641d789562a420c1c3590305061e0f1842e824b13ac0eb40f7896a177a06cc361072d02ae33b8627172a0154092812680a70d5402982c1078502161aa826c81070d5416e81df00f715cc0d0405385ba0d542ee87610d360bcc0ec894f14ba2d8c055837f05720eaa01fc03b0e920c4c3a6832706521c5c3a8800b001a236a01dc00300721d441d0841b019600fc01d875318d6009201dc003074200e43a880cb08360f1c01f87530062009429283dd069a14fc2f6820909e22bca01cc0030836047c01d88c500161c6c01c8a4c8077175c144403980060e8400f8753007217f43b0803b0006253c00f841b01b21c7c1d28c2e807f132432b81d480731d0c08f800b0e92007c3a9803918d6222c16e805314b900ee32b87668073000c05980c10c0e1d9a017c15d030e0382006c39105c60f244b1899704a6010c52f861d043603fc07d8741094216cc27d85fa8017000c3a883c7094612d400a81ab0ea5000e0058003001a005401c80f7060a0944042808300f600fc006800300161c5c01783370ea21c1c145871d00761d0407389c506562be43a1403b801a000c005802f04a21c1c19b87510e2e03dc621810b00750a2e00680030016094438383370ea21c5c07b87050002310c3a0402f801a002c001802f0e920a26016871a84a300bc3dd42158a860942000c215000105562a18154850f150c1e2410b821600020afc15f000102e605c8000850b301400042798a86196213acca30001072e0e5800084e71bbc000426594ee000212dc5a3000109562a182aa8487193c000424186d6000211ec5430b4108de4d080008467150c53742319372000210bc231000107e62df8000836715440004187846600020bec54f000105862bb800082bb15f4000413b8af20002088c5430b1103ee2ae800081d7155c00040e18ab6) (ReplayFast.packedGroup 6 0x2a442c847b054e0f2c3ea88df0ace110c2208a61096e0412037c0d7114e01dc0c981a500dd02760b1809c81af000405482708197058c2f6407780ea242447a8077114e17f400088df085a032a03bc075000223d4054885906520c9c18987d5103621d4257822501f101d603b890880e31d540eb40019212237c00088590886110403880770ada01d446f807100ee15b406b407791be000442c8905005a0cac45340758bfa229c1b480750bbe1d7c36a83fd07a223c432b80d90bd901d60008859094612dc25887d511e206ac32b823a80e3103c03880770812103403a8b4f11be000442c825b0266229a12dc8df00022164120825b10760f84154c8f1004a0d4444742a781d2195c13042a38cae11f2138c85906d20274121c163151508ee1b481b9077e0272116c1ab0371060e1ac8182815f159405742278ad608ea10ec65714f9005628a801483c3144c00a41bd8a2200520ddc50f002906e628b8014836b06ec00a41af835e00520d8c1b1002906ae0de8014834f143400a41a5897600520c9c4c30029060622d801482f7141c00a417988ae00520bbc4e90029058e2778014829713b400a4149836a00520a3c4f10029049626480148247133400a411b89820052085c4c7002903ce0dc801481b3169404e40d781ae176a065c445088e032a04ec0130022002435b400180022422037c0f30fa9000605480d91036057400a8001120a042c25184b7095612c43ea88f511e201bc0de8aab013a2aea037c001120a229c2fe80d91036005450e8b130ff202cc1ae888f00de0b7447e81178ada283a085c0d91036005400089050152045c3aa89970216229c2fe8ae48217000448280a901b2206c00a81170eaa1d7c36a87610d3608640ae84450886110404e88fd0ada10141fe83cb07a223c40858125053e1f5447a883b091a124c0f685d302460bda06fc3e101bd045e0ae85df149a15b445388fd013b0b4c06f83e1013904163ae83fc81b300044828443088215cc06287d501b204141fe83cb022e23c41e888fd0152090208bc3cb0217005426481aa820b11042218001120a03143ea8573094612ac258801511ea23c408287610d36287458987f90166223c16e894c820b23d42ed89090bfa229c0de84eb155631e455d40d98882110c0008905018a1f542b986cf0dae1b544cb869b0ebe2b1c2ed84a3095612c447a88f1020a21d44848015000224140a388a7143a2c4c14f87f90166036441d4105921217f418e88a6818b15cc25b8055080a1d742ef4001815204143ea8001114e007c47880b582160052000c117103604143ea80a911be02d44788af911fa000400a40b5863e02d447a80a9097a08da05ac1050faa045c40d88df00aa21d416d88bd08121e742228443088212b408484930e021bf431386a70d0e049c18683ff080a032405a80c5043a15c436383de820b175c19b8104822f175c19a8105914e00b448440f9888a111c221810902c6124a054c0a9120a11142238909005a229c18f888f10ea0e442fd87710d4e2ae419a881a81e7007c47840a98152146447e85d1020a206c07988a7111e03e400a8149069a0db441d897d0d22258c08b811b0fa905262cf85ed09d613bc46f8a930ed503e63b0869b14d220ec00a836d034a03e40e8829c820b02a428c88fd0ba205244f185830ec2074441e88fa8153052c47e856101521cb43aa85db02ee04144534177829623f42b080a90e5a1d54399869b0bbe00540bb883b053e19ac47887f9096a033c3ea8333063a206c349887482ef052c47e856101521ccc34d81e5111d052e0a487550e5a02a42b388de8293005408d87d511be2a4c0a588f0828f17f41c381788237237c08cc4b71521045e2b485df0946045c478811911ea12ac46f4119814a114c43a82db044a089c18641179526237a079c0f3020b17f448440f3985a035e2238755088a265c065c5f3121102a622184470a8d00ce1f080d6803304ac093817b0065001e007800701e5005600c8015115e00b449440158032249c00a832b10c1006608c8cb5023202a445780cb002a2184082884300320c4c43e410586d2169c16782ae803300644118929023615a411281050bbe045c3aa411b8032208c08c84e10196243c00a8861015222bc09989231182239c56985df0eae252c4f2811a82670124040411b87a2078c5db852e823302a4457801510c20da41eb4105815222bc065890f020a2b2208bc9630555041600a832910c1032e00a8861015222bc1b48beb0cae2a2a054c0a901961f7400f890f0236032c3ee801f121e006441188e700aa15cc00a88610152210c1b983a10bae0c0c082834103a20824103847f09a604644ec81330ec219dc123821b0622064c0088149073e0ab408b41338196205c61840cb8742032a08dc01510c2210c1b9811b0cae0782082c01510c202a44218373140e32a418140a98032208c1d089290bfa04cc3ee889716ee1af40c888e70ae62982020c59f0485009e4e585de80330054430832d002a218418a887d0fba00644578239004e2004020834d112e2fb40544073854624ea020c7dd004e200400c88af166e0054430801f121e01cc08d831510fa175c020884306be09ac2fe8387075a1af40c888171499009e00a8861003222bc3ee801f121e01cc08d831510fa175c27a837517ba12045f688e71252)) (q (ReplayFast.packedGroup 6 0x1d61b78007003207441a68075127e1d5c16b85e900f6033c34c896d01122b1c06f82dd1119037e00385e901120d342cf801903a22a7c2af853902f20f2c2e689dd07760764472809782f60782044c4a306ce12c407c87d280f7224c47182dd00f62b1c3ec84a301f102060bc81b880eb0bcc17d805d85ba037a007c04d00ea017c02e8829101a167c007855f16c214e2007c007103e2064258881105ba0d3400c81d1153d0016002800f041d01760408074808f00043dc88d7068e0d14030813f0286097c1318097128a01741e980468103167c2c182d30c5214e203ac59f0032004400989b70006160c29c405f8b3e032a026c04d0032080c4db81631655013603a805f009a02042af801903a2022419487cb00aa03dc3b080490cee295c0824089809a017c03a808104d60224082c0190b3e04141898cda820b0da40658010811312c42af809d009101d602f804d0102006410481fd0406167c0e8826b082e20a442483290fc60c4c4418075044e012203ac3290fc622741c882e3118a19b44b186a9061603fc03a80b1027a28bc60e880680eb000433a8a710cda1aa433784b30f72235c059895f172a18440c1405f86d200640fe820d0b3e17b4383816300210136040800711c600641018007103e0ca43ec889303a209ac024831310f211dc019c9b1044d006629283dd000e006429f85ed0862333a00cc0190bce2a52014c19b037100664f18029113a00cc16e826b005a001c48a8a75118a22d4414853f079610c4476804d07260e444418b25162a08bc424834d100e077c06782f90d3229c44b68019063a1f8a00cc001019e12cc02a89c1172a0b8400c404d80ea00a44628a750a7e23b41e5841f0066001c4f1882904d6245444e8903000200b445a87b911ae0b741b7836d100e212406781df05f21a4434b86a9145e0d1403081430282098c4a2805f009a185a02cc851066a219a019c029006600a402c8369065629d44da88c480b300a4135802d00b100ce59e8a9510cd00a6000800704d600cc04480290f0a213c42e8b3d162e14fc29d841f079610c42af8857096217b460e834d06da1fac0208583105a203404e884d0bbe1d543b087570ebe1aa4313894b0daa0c743e38055018604ac203802708ea2e540ce8153025e174c12f8348813b24e423b402980ea149404e8011002600241448028813b16ac29d855f0a7e10c421583cb0112001c04e810505ea24fc3ab85df09460d9c0dc81ab03e61f4a082c5d305ba224c44684b1004d02762d58089000e027416e8c1d01bd02762d5853f07ca14ec044800704d6240c1b7810515c60b5c4a0809c820b06ac06f80b30abe10c4215831d022a04143aa85df094606e208ac7ed019e21e2082c6a912c6010c1c8825301fe0d1c1a2821b027a09740e780b104d9037e44980cf0fdd02fe129830d15da1f2a04ec7fd131e1f02044c0070066278c0448a051026214445588870b5611a416e853f086222942588ac70ec21a6c53488330d1e0bd405980cf0fe20ddc53d8a6302e60a3c0ba408993c6001c019826b0bfa010411985db0eaa1d8435489970d3601ac0128075869a240a035c5fd10ba1e944618893103e0b746338a4307062594647806a8067278c000809d006616ac29f843106060da466c83e50a76157c21583cb083e09ac00380750bfa204c3e888ab114a1e4444388330962010456387550ec21d7c0c889630c4e1b5423b886d062e1f3402a80c30256101c5ca819d025e097c15b8223072616e4152407586d20d3405f831701be01d4449881f107e22ac43c8b770d72265c0f084fb135901d60008369069a107c01285db10261f4445287911142221c419886d0eaa1d5c258839105c601d4354861104da01841a383450146050c04440df826204e406f80250bb62294443886d0eaa12c41c882e300ea1aa44cc826c81bf224c40f883f115621e45bb83830d7204540d8850b037502fe1ba8369069a005c0cd80df017e207a06fc369069a00942ed88130fa222943e68761018612c43138a3c813b00cc2d5853f0862027205fc8ab0ffa1f6441f85fd06ce1d2a04ec2ff0bd900fe28581e0806709ac0088013001230bc144853d0abe00fa003c52507c2001c014c3dd0a7d001e05f8535005213cc2f6810507c200a42798481016631e425180bf0a6a07442af826b069a0c0404e8007006617f42f087550ec2265c4a7869b05f6213c1c185f5075616cc15a81790b91001e1f0802909e6120418080df06de001a04ec26b10ce00b404e88b4820b160405f402987c200a405f853504d60044009803b0e92027458b83690cae17b2014c029001213cc24040d9940a00440098009007502761f0852507ba14e42c1852507ba0f8429c85810abe036408f82490139036617680d8800f195c08283e10cae120447f80070b5614fc2f6802906da083a04ec3e108ce0bb42cf853f03a202742408b250052001c10740f982f208b206cc3e101b2160407c81330cae02a2099c5e9020b049463c40f987c203642af87cb0fc6322c3e980a903e6081206cc5390a7a16ac2d680d780262e22054c59f0bd902766618163118a00440098009185e2a0438382dd06ae068203bc7c5003e20ca03ac5df04221d82037c17902ee06ea000c075013a035c453800101522164500883b12120aa406b88a700ee24242fe806f0002) (ReplayFast.packedGroup 6 0xda4032cb2d00c900a601483a1003209aa014c029122d028e0a081430219014e0fc839e805300b42eb8003006224442fe87a51186224c3b58b2d0bda028c3fe837706ea20fc42e81ed00a6274425181790051028e01685d70bfa224c1c1800300621dac1d280730d72128c0bc899716d206ea032c0cb0ed5016e0198915044a15a411c88e300b624440888065158e1d543b087570e5a19dc4f284cb0b66028c2e382b5059e09140f1883e814716542d382e5107d0196019891509460d9c3ec81ab00ca06e404fc1630ed501960bc876a80b7000c019c05b066a207c18f8879066e1f64019811b00c900ce02d8335103e0c7c43c83370fb2027c48b899d1222028c0f3803311c5016e11b809f066a207c19b87d9063e21e401e805b02360994057891081a7046c2f240af91c615c402a890d07ee0424070821b05b626cc24440a38722224a019c0331571027e195885c80cb0884471405b82360fda02cc007006100660b180d8800f09ac003801903a2167c00185d7005a095c02d820104060cd42c2805901b222ac45088330a720b7420f8355079610c419183390bca17b4179886d0f9a128c1bc86910d320e44064814d0d5225b41a28a9d08ea098c22f811280b7000c2eb826b005a00ac02d832b0005016e00185d704d600b4015805b00060db439c405b8032035c02d8007000608f4118831f023609ca02dc0030093175c002c26b005a00aa001c019000e09ac0018049000a07f40fb81fb00b6221c45a88ab106621444098a69127e1d5c13e88a480b700b42fe8a15004a2174449881f191e20fa024c26b000603642cf801903a2001c10583e5041a14e42af8049005a17f450a85db004a1d8442e8a0b1125012644388b5115620cc428835505ba2a7c023c4b11149001600280030b3e09ac06c8047114a22d4136809f102615cc00388ab0962221c00c85df0ec21a6c032801900b61f3400388ab0b3e09ac06c88a50ae612c42ef875f0daa1d544cb8963110e07440248241079610ac051821b12e61e3a051c8a51142028c07080eb07da16cc201831710da0e440218253020606142fd405b800e22ac45285730962177c3af86d50ec219dc00c81d100aa091c10d80490482016c070406583a20194428409f8006001c45588b50b3e09ac06c88a50962221c00c81d10402080c09d883310a214e41aa82dd086210ac54f85cd11f60a2c126837904ea06bc04b40478006001445a8007115609ac44380d90b3e00640e8804710a2019449f875715262292032c2dd053a0bcc3f8834d1825011e00c8209000609ac06c859f02c617b40bc837504aa14dc21e8067013e003e03f80bd0b910016135800301b2167c00c81d1000e00b42fe8005001e011c2b48065041202bc449883f057a2ddc35c86bd12c6188c23b824b11c621e402a8317009502be012834d18262bca032c26b0006036400280070032003c11c884f10ba083c012801f069a32fc02584f700ca034c0a48174801f02bc42e800f101902be10182091022207c40583510049011e135802d0bfa00640038047041202bc1a680251126238c41f85730d822dda057c04911f5011e135800710ba0094120834d11ed001613580d9083e167c00c800705da00140238239041e01241208b3511f5011e01682ed0bfa074402382dd07060d3c52180250d221a5446186a9132e1af41a283470bee17d41d584db0b222e9a000c001015d014e00080528037000400d411380022db2086c00112890416000812e820700041ec40f980022b7206fc001021902e6000865081570004232409d80022692044c0010dfd01ee00086e280eb000430a406b800218da02fc0010c650136000861e800b09ac01682ed0bfa036400c81d1000e0014023834f1486009449f87570bb6159c471404791262044007c02504022852002c02d05da17f40e88239185a083c3aa87610d52265c34d806b148600941a68c6309ee2362001c01903a2001c135804d001e000c002876b185e231458b82dd0ad2005c540805f008e1d5202fc00900260044003876b15261c1a023c96308ee0c745984017819227cc07b400380320014008801300060902002c05f001e08e4003804d00320744135834d06de0db406b841f00ea227448a884910ce201c16e80cf05f21a4434b86a9000a220c1c8834711da05040234005800e013403a8867113a0b7400c81d1069a0dbc4038915019e0be434c8a7106da003c11c80d7000a17a42cf801711da0c743f18a67033605e405c81e1038206e200bc31d000e013403a8867113a0b7400c81d1069a0dbc4038915019e0be434b895d0d3229c400782390bd20e843f183b9002e000406787b911da09e453380550bfe06740d182470ee6088c31b4075809a003c000801904720db406b807510ae15cc003885d09620dbc3f5882d0f0a214c427826b158e1d543ab875f0d52184436a807b0112213404e8391009209040e5818307960fb404a4089803208e41b680d700ea0744427800710ba20b41b787eb10ae12c42b98ac70ec21d5435487570c2201ec044831d0f8d022600086770c4e1e14429805501862e5409382470156060c07f821b0eb2213203dc00100320744427800710ba215c2588ac70eae18443b086770c4e1e1442982e305d20bac42686050c7e0c743e3805501862e542db812b024e0adc0ce81030225)))) (q (q (q (ReplayFast.packedGroup 6 0x34c2c3880d10d2191c4b1847704ad03be1b28acc81a7034c04c87c681a7175c434802d10a20c7c426885701a6217c62180ee81e726742eb8869005a214418f884d10ae048c08d87c710be054c077c335101903b638086a70086213a072c10b10b902ae1c8889c813321a42eb802d066e214204ac36d006101c65448ca0806b12ac01a81ef013100d62558099006a1cb4038403587de12ac2b68035012a1b543af81d6806b18641f7856d0a32151c15081db0956177c1f784ab0a3215b43aa87570ebe086439689e50daa00d42a3852b07fa284c2cc80ab020a112c0c2849081c70fbc225849308c6041c04e40db81b209aa051c0af10b9013628c856d006a013433380750e3202742cb8a4103b608ac30c85490b6a141203bc27b04ee2902032c31f101d01861ac8a2f00c2028a031c06300ca0dbc452406580ca018c03b40a980ca02a445a836f038502a6032806300560dbc03bc0a901da036c03b870680c7018c032c8ab06de019205dc0e309ea04fc0a4812501ca06540b68c1480c713d4031836f01de1f3407180ba81df00c4031836f00560dbc1ba8851110e22d40428003116102a627a80a9024217b203bc4f50bda1694009407383da14ca031c03100c613d40e4406389ea03cc054806300e630bc009801103aa0024085874f052603bc6448a81010a30da039c4f50bda0efc21b843b03c2036c0ca817080632d14018834d029500c641c80731016050409b882d006220fc03b8833000e0ccc42281590f8901ce0a08031107e12c4039882f026e20b45588176826f00c40a18141107e12d403b883306d2001c422814b0b2a20e4217821f03a21d5c4a58947026d052e06588dc828701dc41983290f8900c632b8030821f069423e407780ee058c46e407780b220fc018c0771071007e00f80308133158461389ee80ef20c40a081430f8a0534422821f0eaa258c04c882d021e21043b0807300ee20ba087c073105e04245cc407780ee069423e8bc1021e10cc13585ed07220d341808210813305040a187c5108a087c3b0869b0eaa258c54487e90132212c039882f05c605041c885fd0c3a20cc42081a5029502660a081430f8a01cc417821f05c61d544b1884b0722187442081a50131050e0a1834d04cd050e0a1882d01d202ea0a1c143028201cc41785d7000621142b685df0ec21a6c4a880b30175050e0a084a3095612dc42087c50cae2874130847b01d205345e08433085617b40dc81ab06f1045e173846080e7001c0a0811700e60c4c416831d0f8a032418d880b0286211456182348287045c03981430281045e08b882d062601ca0a6c1410bae000a08bc83f00e6050441c814d10160c743e284b7158e1d8434d800712b6045a0b0c4b703b9053618d8072822f237441882dd00e60a7417b87e9016610dc60e4077834a11ea039c83300e60bb450a8077029a20fa03bc07700e60bb43e2816110620b744198a150282195c092800708fa211441c80b3022d05860b0883280ef20cc0a08bdd00e620c44198141106a1e0403b81830706212a0c1c0910bb901de0a084b7107101ce41c8077107e20b44198141109620c446e85fd070613cc0a083170f8a12dc03987e90d8a03bc21b85ec82c305042fe884a80ef20b418b8076829b00944254143896a0c743e2414190920584085883f028220e40a1880b029a001c4228af9065620b20b0c849046e21240a08b4510620584085883f10720534003884519be237428c8563019630741a683690fd220b4060833512b60b7412741618282212418f882f0bca157c0b08177800e21120b0c84902820cd44058225029a149441c80a5178605820bac01b0b51052e079814b02e711ec5e0842b037105864208141108a053408f8849063e0cac073882d15f220fa0a9c239090a310c118810b04e5053e08585e4829b1f1442483370281050e4248335028320cc016884a827f0524092814b037904f60d2849e827722a457f847c802b078400a865709a104ce4148133063622d2099c02d126904be36083ac8257050c09f809c81bf0b741c1802d0bfa1d543b086a9132e253c2fb81eb01bd049e3b0869b129e1d5435485fd0932049c0a7896480db01b444c412787062e0208ac2dd02c1044e28c8563167101b603687ee811b06d40d8808c80b3007c2338059036d03e6137837881ab059c0df404182f206640f0403b80761f0408482d70eaa258c02187ee8077044c3f5803b065a1f9a01dc1150fe20b5c3b0894f0eaa0e1c2fe81130fd6074c0208cab01aa07fc08f8a070412081c018803b01cb049407c40d5870e32ac1814041823e039407480d50e3e00c40fe8040822b044c19487ea8227044c3f3811f06660b5c3b0894f0eaa265c35482db05da1de43f885fd070e1c0c3f781eb01be26b2089c11308ce047c2eb8115024e000c01887f0824f0b5c3b0869b000e2c9440187e903ca1fba08ac1630ff5044e3fe800705ae1d8434d88030d2602cc09282a2821b0da4443410393ea0b5a05dc12508f901ee2cc859702050076258856d07a214ac62c8533174a173c28e801d017611b430984e309ca01ea081c1db021903e632b898481d707b41ad8c3c81230d3c16e87550ec21aa44a7869b068a0eac1d68a4312ca024414a81c501f200744ac40d783da2832022c56703ae0fbc0224029805222aa057c0291156) (ReplayFast.packedGroup 6 0xb5c3f987790fde012413540339012000440387f100661fac16b87f30ef217f401b87ee809317f401bc0df07060242019c7f10002201c16b8755132e00cc01b87e7062a05743f68809070e17f41ce8284806f01240064033801a1fc401980370fcd00e601c87ee80670c543f6802b0ffa00cc01587fd0002201c303847d101200ec0d287fe80931fc401bc7ef02e600dc01cc383101100de15e8001100e0b5c3b0894f17ba0eaa019c0e901ba03c401c827e805700ac02c87f08057001c01540318b0623ea015c7ef10060e84000880705ae1d8434d801b817205dc0f287eb0fa217b42d287fa801b03b41358019001a0ca4025400d8036001c07780af04d603b40008019006223146178c890026002400884b50ade177c3aa800d06262cc200dcb45020e03bc057805904d603b400d881301b205240cc401b8062001619389b68003001c08a80430056012418f8001101e20ac002811b00a200cc0d785d7046e029424f80ff00360d340558b548037090c4db4001800a046c0d7811500860124028803301920c7c000887f11d20b6c02a84b3046e029411282288003001408d81af022a010c024805100660c7c57c8873000208da002c1af022a010c02480510066032418f802b011603f40028825101e00dc40c4005835e001408a804300920144019801b15f2068200dc1af000a04540218049063e014401980c90056022c07e84a910fe006c55184e102ed01460248005032900f6037847a800b175c002803d0656010c18f8007035e067c052806501260144474887311ca0004073803280a3024c032832b00860c7c00381af033e016c43f887b00a22be4019405b8126019401e802b000e0cac0218a97035e067c16d8225044e19b43378963127e016c05f892080b70cac02182db014a0c7c0d7819f01ce016c06482f68127019401e802b000e0cac0218a97063e06bc0cf8825101e20644108051006603240894065807a00ac003832b00862a5c18f83a1035e175c03280b5104a203c40c86e1021202a43f383610182024c44e40b5833e0c7c015803d090a001c1958043152e0e840d785d7016a0504474887306c20004054819c816b12141958043063e06bc0cf856b00aa05d425683ef0a322be45a580330796042c32b847a80cb2214624882a807b0cac021831f000e00ac0d780b50066032411b811b011600f407e814e807b0cac02180b5035e001c01583f7011600f41aa8256807b02d4019832b008606bc0158007152e1be43488963019200f418f85d70952117444e80e10436094c032887f181621ca0a7c885125e23bc01b89208057067c2eb8587066a00ac0a781c6835f067c025406f91520fac0bc806f17f206e20d0c0310c99067e19b8048828321cc47488e5021208940a0896e826b04d40dc417592362cec3ef4037895a11740ba400181922c1401b81e70001044e089895513e1031e1ed80c7150d06763fb82870f8105be0848b08822b175c18c832f0662045401681c71056042c2f288ef0fca221401e816f1886248208ac32b005500c608a803080c709bc03140a984de02a20ccc1cd0061065614f8030832309bc0cf41858ef600c20c1c26f158505de592803082e709bc579417184de1ef20b6c9db006105ae141803082b30b1c018415384de084a033c26f00cd053613782d882970a440184149859a00c20a1c6a900c1013e027834a82831a444b18960827f0b8c1c6830905360d1209bca89128203da093c86d0642204a04cc0990f8d048e1be8a1e8243023404041158b620db416781cd1649041e1b9803080971f9402587cd020e2c9401881210f8e048c1a6836f0f821f2c093831f066a0ee408a81b902f22a0208ac7c30f921f4c02587cd0236042c3ed87d915c60fcc08a82730fbd049e3f2804b0f9a041c09087c7164a00c400187df03da1f8c09187cb05ba0d343e9856d153e12c43ec83b901e5048e0838a8482430da4542411583be04543488963063e1f241c88ab8820f058c54040a78b4a0362025ca810b4a1f2c053802d000e1f7c2fe804b0fa615b42ec83830eaa265c2fa85b30bee13ec3b0894f1502195c083803106a205e42e481e1056a3192083c7750f96029c01680070fbe17f402587d30ada176406f87c70cae2afa06fc02d024e0d3c06f40a7805a175c2fe804b014e041c3e3865700061f7c07985610336176c3b0894f09321f2a083c04b0cae029c01685d70bfa012c500816b00062bcc3e587df07061584079819b025d03ce251817281df195c076ca010061039648d885f123e21ec558882081a7195c5ff40b982c6051c3fd40b785c60e441a240998086219c25b88568087026411b88c910ae03cc43180d307a2175c434802d10a2026419a880d066e1f1c02a8571063e213411b84a30f0a042422e8bb9018e02dc06187eb01ca2bbc27e82570086078c077404388ba042417183910086312c34f80b912962794213846c81cb175c434802d10a20c7c42683370f8e042407640d38132039411b409981e6215c2eb8869005a21440698587101a02643e3810710ba0c7c4268051168d041e0698587101a03cc431812103c6041a090c85701e6218c04c87c701a6161c40680550bae21a40168851063e07a4426410784d202643e380c310ae12cc0698587101a015405285d710d200b4428831f0bc62134621885f0502)) (q (ReplayFast.packedGroup 6 0x4e0008011000a20a4003892d0ae223b2008c007002200140098bd71049004e00880050ade2b42008c0050026169400883dc80270b4c002855f0b9a001c0bc8c89002315b4326400b8a322a4c53f87550eae07bc4c081171296279422f807b00390026067895112822a4a002c001000a28c44628163019630740018177069a0da400d892d113a010c0f682dd001206ac04088ed0946049448a80cf007500260008163000624b406583690086227416e817703da307400d834d083e1ee446b826b0096030417c86910d321a5c3548a7112da254c0058009122a004406384df00c202241c88393072a220c02f8b950265004600084b311d90026065889d183a006c1b4834d02c605dc000800302f2107c1d088ed0012128c040803d02760eec24f85cd0b9202940be40098086012c06082dd0012068c38740098002000c496804303da0b7406082f90d2e254c00586990daa1a444cb82190d5209ac3dc88d7004e0e441c98395110604140048133123e01540d28a548017146c2cb852c8013009c1c9806b00ea2b5407187730e8e16ec2ff85f2800b09ac0008049000a08e400580170012000c2f6834d06d20dbc1da83b707722c5c43187eb10a61e14427841f02f2020401081e303c217342e484a300960cfc27d85b30bbe1d543b08757132e19dc4a589e50bf6013c1c08393072a0274008885d034a044428581b3032e0c42008c0c309bd002600b8001028e058c32b80130012004458b836900060ca40a980f50605005e0bb8163001a2c5a005c0050092002c0bb800702c602e401a8c89019e079c019804b063a2cc402881ac80170124005834d06c202e42f6400b800a077c0248017006200cc005804a806712d407b80c9053100c61d0800100c6000c036400b863a002c0d5803102c630ba00bc00503be0b7454f84a3002e0114025401785ba00140ef83a1002e01340194045835600c40b18051006900c62518031010212c4022876a809b00140248137010600d42f683b9006100d632b809e806302043264027868a28bc12f812a804300040b1800302ee107c11c826b035602042518193024a0c74072802110c6214c3c2884f10ae028c426818707a2117417183910b2e009c2ef802b819a050c3aa40218306002e0a28a9e800b0124005836901960012005c04904d60004005841f02c605e40658c1d000605dc1a6801b0062218c427880d05a6173442b815d0a3200ac025809900420c6c3c28853109a177c1c882e30eaa1aa405b826300c100c6000800b02c6000c0248c1d0036032c1a6817702f200c44088a9705ba05940008163000620940bb80810356012c0428818806305dc000800305a617340ae8333009601c449f87570bbe0464251836711d214640f6809a801726dc58b80490c9a00440048013006a0ccc025800b02321d843ab869b129600c41b78c2f1512006a018c64d0bda00c427080b90cae027c64480c3154100d61698049002600240088289079209040ae802f191217345988181009a0ccc01a404d83a207b40bb8095028e01a40a540358012004c008800b00960b6c01a8017032a1daa024c5a5168a0f74009800900220134025800b00ae016459f8049136e0c9c3b181ed05b600d2024c26b009a012c2d2800900260044005805700b22cfc1ee8b450b3e16540f18385006a2c5c02d80491659016e00980090cae0a340d280d30c9a30840598bf100aa05ba01ac03501ad01662d28009002600441e483dd168a165401789b703c60c4c1c28763006a2a7a02bc5a50012004c008804d00160f745a2859518521bec0f689b7064e2c5a028c4b10c9901362d2804d06522c5a026c5a5008a2cb41ee8b450b2a07b4024c42f0c99011632b812503a900d600b80348087010c433402d805a22d2012c0450092204402685d7004a207c02880570006209456885df0ec2253c5ee80590eca1f0a02cc65701d211f202bc04d004a207c02885d70006209456885df0ec2253c09287c317ba1d92028c051104212ac40c4051804a207c32b82970f8612dc40c404d86ea006a012c467069a0124012826a80930da44094045800220a201dc3d105f2093c34c85cf12da30e201bc52504d6119c00f8037019e07b4452856d0a5100de135852508ce007c023852504d6119c00f8037127e1d5c0f8403784d6006c2928467003e047c0a388a50ada177c1e8856d0f2222840f687570ebe252c4f286d5091633540398a870a5e165406885d10a3a17b4302834d0c5a00dc4be805710da204c1f6802e8073195c06d847d156a10ac09a403586b600d201bc56d01ad00d61b0803380c6006a015c3a1066625e200dc7ef000e200c000880705ae1d8434d802b0742006a015c7f11012000440385fd009200e43aa89970bee00cc40480450b7201440cd87f1000e200c01b8001100e01243ab802b043a1ff43fb89e50eaa1cb43f984fb02fe06f40f081a5024a11443ff87c1007600d41f784fd03520f3c062804c808b01440cd87f1000e200c4048001100e17f40248033005608743fe87f700721d544cb85190bf2011427d87ff034a06f201cc0390fe101463f88001100e20242fe805102061fc40b9803680a31fc40038803101200dc00088070bfa01243ab89e50066158403b808f025d012600082d7100d00de5a2802b006e1b1410e85ec806f1fac00088070fe2) (ReplayFast.packedGroup 5 0x17b41a6800d06ea009400d8013033600540078017027a20dc0084017831602b4087811c801f0d3418880ff05fe043c41b800f114a01545638a73025100560c68052802709ac00280a70012195c2f683750036000c06d81790b9a0574012800d000200b42e481f90016012c0d9855f069a001c0dc81e101e60694020850b032e0c44008c00f021a22b4436812305c6056a007c5fd0e95002e0928120801309ac00280070022036400c8009015e007c005804b0bda0dd400d8887001a107c000832d10260644135802d0ade1e4445088a507a212c418b886d030e048c1718ac70c12165c015400b8bda0dd400d8005110e00341a68179000e000c1358001005a12d406188a500f20f44009815d0b9a003c14580970015004e0c88608801f0f4400280790036030c1358001005a12d408f87911142003400180a1037e021c0a68315047221b410f86090eaa07bc0ed89630d5204fc080400b800a22b41358001005a12d40bc800b03c213ec18a886d02460b8c5d9400b83360c54436810902460b8c4d54009800a00a4002826b000e0004016801f008e0014003826b003e214406c8179000200b400880030012204c0ae816d002601e44524009800a001c135801f10a200642f6834d00220004016856f02ae079c0058299153e005c02e40038002000c004400b84d6004400f801310a100261358001000a00b4052815101b200642d281790bda095408880090052003c00e803d09460494005818500c629343aa87610eae265c34d89e5002a02f412c85c8802b09ac0008005005a17f40c285a50bda05e404382c90a16172400a85b302d217d421e83830796213c075889880170294002826b01b200642d285ed00020024014800f003a05e412a811101f205242e480bd00fe021c005401d834a043c24f808102ce04b409d400f800a09ac06c85a500020024014817904aa044400c85ed06ea09642e480bd00fe021c0058297034a0082005c005007a04940df803e80130004002826b01b216940bc8255022208e400c85ed005a05440528467003e0044452800910a20dd40058485065a000426880208017169413580190bda04343e88375001a1e444508001005a05e4456801d0042003c0f0817b092e0a2c2e480bd042a0ac4188886d05c6002a007c26b003217b41ba81a702aa062c007402182f216941358019010206ec0c7800f8516003c0df401d915a064c0408131093d00261358001005a12c41e88013002e006c06780090bda13844eb4009869a00244438137024e012a00bc1470309004e01b81ed0066012a008c8b1003e2442002c001000a157c0088a3100260b4c2e681791189))) (q (q (ReplayFast.packedGroup 3 0xc008800d027200e2006c001001a0d0a008c2510516062c0af400d814200341ba814d010e06fa007c00b04d6001405380090cae036c0bc8007000600040dc81e1094604940d284fb0382142c025808700fa003c017814d01da0d0a007c26b000200b400985c501f6057410d814d001e03b4008401384d6000401685b30b86038410d800f0bfa2b842f9401199ae17f4526823f10de1e24426809110d5003e45888a5110e22b4436807902461162005c26b000a029c004865701b605e400180010b9a17240ae81f900160d0c001826b000a029c00480db02f217340ae8001005a195c2e481f90016012c0be81b30abe) (ReplayFast.packedGroup 2 0x6fc04381890026120405883e3051200540768149003221444528813028a058200cc5fd139d005607c8171029a07d410b81ce802711e421e816b0046019a008c1bb08fa063c06a4007801e002c1358005014e002432b85ed000e049405d808d08fa056407480f8801b002c007826b000a029c00486570bda)) (q (ReplayFast.packedGroup 1 0x24233865701b617b40bc834d00160ad4007819b01420034003804b002e00442518013030a00640314013894602840cd82b50bda0d34000802d0036) (ReplayFast.packedGroup 0 0x26b000200140168003014e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1856964 : (runProg 6 (evenMask 217) (s1856964,get4 s1856964 0) p1856964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h59 h92 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1856964 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3973 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1841,Z3317⟩,⟨⟨(R u71 Z322 71),Z4045,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1113,(R (R Z2168 u105 105) u122 122),Z3530⟩,⟨⟨Z496,Z4122,Z496,Z496⟩,Z1331,Z2401,Z3724⟩,⟨(R u7 Z716 7),Z1556,(R u120 Z2684 120),Z3901⟩⟩,⟨⟨⟨Z61,Z3991,Z61,Z61⟩,Z922,(R u37 Z1906 37),Z3335⟩,⟨⟨(R u71 Z368 71),Z4065,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3575⟩,⟨⟨Z547,(R Z4146 u127 127),Z547,Z547⟩,(R u92 Z1428 92),(R u57 Z2503 57),Z3775⟩,⟨Z764,Z1606,(R u120 Z2791 120),Z3919⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,Z982,(R u37 (R u7 Z1962 7) 37),Z3425⟩,⟨⟨Z452,Z4083,Z452,Z452⟩,Z1196,Z2255,Z3619⟩,⟨Z605,(R u92 Z1445 92),(R Z2593 u122 122),Z3822⟩,⟨Z809,(R u37 (R u1 Z1672 1) 37),(R (R Z2858 u117 117) u127 127),Z3939⟩⟩,⟨⟨⟨Z267,(R Z4027 u48 48),Z267,Z267⟩,Z1028,(R u57 Z2074 57),Z3469⟩,⟨⟨Z478,(R Z4104 u100 100),Z478,Z478⟩,(R u57 Z1245 57),Z2329,Z3668⟩,⟨Z675,Z1517,Z2649,Z3864⟩,⟨Z876,Z1755,(R (R Z3078 u28 28) u58 58),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3979 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,(R u37 Z1873 37),Z3321⟩,⟨⟨(R u71 Z331 71),(R Z4051 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1124,Z2183,Z3545⟩,⟨⟨Z503,(R Z4130 u127 127),Z503,Z503⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2432 u109 109) u127 127),Z3742⟩,⟨(R u71 Z733 71),Z1562,(R Z2697 u100 100),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,(R u37 Z1913 37),Z3341⟩,⟨⟨(R u1 Z398 1),Z4069,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1163 71),Z2227,Z3589⟩,⟨⟨(R Z571 u28 28),(R (R Z4152 u48 48) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1432 92),Z2551,Z3782⟩,⟨Z775,(R Z1627 u28 28),(R u120 Z2795 120),Z3923⟩⟩,⟨⟨⟨Z155,Z4014,Z155,Z155⟩,(R Z995 u28 28),(R u101 (R u71 Z1988 71) 101),Z3433⟩,⟨⟨Z456,Z4088,Z456,Z456⟩,(R u120 Z1215 120),Z2262,Z3644⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z1472 u61 61),(R Z2616 u59 59),Z3830⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2909 120) u128 128),Z3943⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4033 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,Z2122,Z3505⟩,⟨⟨Z482,(R Z4108 u100 100),Z482,Z482⟩,(R u57 Z1253 57),Z2366,Z3691⟩,⟨Z692,(R u126 Z1539 126),Z2656,Z3880⟩,⟨Z880,(R Z1760 u100 100),(R u126 (R u125 Z3194 125) 126),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3983 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,Z912,(R u37 Z1882 37),Z3325⟩,⟨⟨(R u7 Z339 7),(R Z4055 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1128,(R Z2194 u59 59),Z3563⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,(R (R Z1393 u89 89) u123 123),(R Z2484 u128 128),Z3752⟩,⟨(R u71 Z742 71),Z1566,(R u37 Z2716 37),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4001 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,(R u101 Z1936 101),Z3382⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4073,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1174 71),Z2237,Z3596⟩,⟨⟨(R u92 Z578 92),Z4159,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 Z1436 92),(R Z2566 u58 58),Z3789⟩,⟨Z791,(R Z1631 u28 28),(R u126 Z2799 126),Z3927⟩⟩,⟨⟨⟨Z159,Z4019,Z159,Z159⟩,(R u92 Z1001 92),Z2011,Z3439⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,(R u120 Z1224 120),(R Z2273 u100 100),Z3653⟩,⟨Z654,Z1502,Z2627,Z3841⟩,⟨Z864,Z1726,(R u57 Z2927 57),Z3947⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4037,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1077,(R Z2141 u58 58),Z3510⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,(R Z1309 u28 28),(R u126 Z2371 126),Z3710⟩,⟨Z702,Z1543,Z2663,Z3886⟩,⟨Z884,Z1787,Z3221,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3987 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z916,(R u101 Z1889 101),Z3331⟩,⟨⟨(R u7 Z343 7),(R Z4059 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3569⟩,⟨⟨Z535,(R Z4140 u48 48),Z535,Z535⟩,(R u92 Z1424 92),(R u57 Z2490 57),Z3757⟩,⟨(R u71 Z751 71),Z1572,Z2772,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4005 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,(R u101 Z1940 101),Z3388⟩,⟨⟨Z446,(R Z4079 u100 100),Z446,Z446⟩,Z1184,(R Z2248 u48 48),Z3614⟩,⟨(R u92 Z591 92),(R u92 Z1440 92),(R (R Z2588 u113 113) u122 122),Z3816⟩,⟨Z800,(R u92 Z1644 92),Z2824,Z3933⟩⟩,⟨⟨⟨Z164,Z4023,Z164,Z164⟩,(R u92 Z1014 92),(R u120 Z2053 120),Z3449⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,Z1229,(R u37 Z2285 37),Z3661⟩,⟨Z664,Z1508,(R Z2643 u113 113),Z3860⟩,⟨Z869,Z1730,(R (R Z3073 u58 58) u59 59),Z3951⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4041,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1089,Z2158,Z3519⟩,⟨⟨Z490,(R Z4118 u48 48),Z490,Z490⟩,(R Z1313 u58 58),(R Z2377 u109 109),Z3716⟩,⟨(R u7 Z707 7),(R Z1547 u93 93),Z2677,Z3897⟩,⟨Z895,(R Z1814 u100 100),(R Z3235 u61 61),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R u65 Z19 65),(R u65 Z19 65)⟩,Z905,Z1842,Z3318⟩,⟨⟨(R u71 Z327 71),Z4047,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1116,(R Z2169 u122 122),Z3531⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,(R (R Z1339 u89 89) u122 122),(R Z2404 u48 48),Z3727⟩,⟨(R u7 Z722 7),Z1557,(R u120 Z2686 120),Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3992 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u37 Z1907 37),Z3337⟩,⟨⟨Z387,Z4066,Z387,Z387⟩,(R u7 Z1149 7),Z2223,Z3577⟩,⟨⟨Z548,(R Z4147 u48 48),Z548,Z548⟩,(R u92 Z1429 92),Z2511,Z3776⟩,⟨Z769,Z1615,(R u120 Z2792 120),Z3920⟩⟩,⟨⟨⟨Z152,(R Z4010 u48 48),Z152,Z152⟩,(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),Z3427⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,Z1199,Z2256,Z3620⟩,⟨Z609,(R u92 Z1446 92),Z2594,Z3823⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1677 1) 37),(R u120 Z2892 120),Z3940⟩⟩,⟨⟨⟨Z291,Z4028,Z291,Z291⟩,Z1032,(R u57 Z2076 57),Z3472⟩,⟨⟨Z479,(R Z4105 u100 100),Z479,Z479⟩,(R u57 Z1248 57),Z2336,Z3670⟩,⟨Z677,(R Z1525 u62 62),Z2650,Z3866⟩,⟨Z877,Z1756,(R u92 Z3098 92),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,Z909,(R u37 Z1874 37),Z3322⟩,⟨⟨(R u71 Z332 71),(R Z4052 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1125,Z2188,Z3547⟩,⟨⟨Z509,(R Z4131 u127 127),Z509,Z509⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2434 u109 109) u127 127),Z3743⟩,⟨(R u71 Z736 71),Z1563,(R u37 Z2703 37),Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z938,(R u101 Z1932 101),Z3351⟩,⟨⟨(R u1 Z405 1),Z4070,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1165 71),Z2231,Z3591⟩,⟨⟨(R Z572 u28 28),Z4153,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1433 92),(R Z2562 u58 58),Z3783⟩,⟨(R Z780 u48 48),(R Z1628 u28 28),(R u126 Z2796 126),Z3924⟩⟩,⟨⟨⟨Z156,(R Z4016 u127 127),Z156,Z156⟩,(R Z996 u28 28),(R u101 (R u71 Z1997 71) 101),Z3434⟩,⟨⟨Z457,(R Z4089 u48 48),Z457,Z457⟩,(R u120 Z1217 120),Z2265,Z3645⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z1473 u61 61),(R Z2618 u59 59),Z3833⟩,⟨(R u65 Z840 65),Z1712,(R (R u120 Z2910 120) u128 128),(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4034 u93 93),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2126,Z3506⟩,⟨⟨Z483,(R Z4109 u100 100),Z483,Z483⟩,(R u57 Z1254 57),(R u126 Z2367 126),Z3696⟩,⟨Z695,Z1540,Z2657,Z3881⟩,⟨Z881,(R Z1761 u100 100),(R u126 Z3204 126),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,Z913,(R u37 Z1883 37),Z3327⟩,⟨⟨(R u7 Z340 7),(R Z4056 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1129,(R Z2195 u59 59),Z3564⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,(R u92 Z1421 92),(R Z2485 u128 128),Z3753⟩,⟨(R u71 Z745 71),Z1568,(R u37 Z2719 37),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z952,(R u101 Z1937 101),Z3384⟩,⟨⟨Z440,Z4074,Z440,Z440⟩,(R u71 Z1175 71),Z2238,Z3599⟩,⟨⟨(R u92 Z582 92),(R Z4161 u127 127),(R u92 Z582 92),(R u92 Z582 92)⟩,(R u92 Z1437 92),(R Z2567 u58 58),Z3792⟩,⟨Z796,(R Z1632 u28 28),Z2806,Z3928⟩⟩,⟨⟨⟨Z160,Z4020,Z160,Z160⟩,(R u92 Z1005 92),(R (R Z2032 u48 48) u56 56),Z3443⟩,⟨⟨Z467,Z4093,Z467,Z467⟩,(R u120 Z1226 120),(R Z2274 u100 100),Z3656⟩,⟨Z656,Z1503,Z2630,Z3854⟩,⟨Z865,Z1727,(R u57 Z2928 57),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4038 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1080,(R Z2142 u58 58),Z3512⟩,⟨⟨Z487,Z4115,Z487,Z487⟩,(R (R Z1310 u28 28) u58 58),(R u126 Z2372 126),Z3712⟩,⟨Z703,(R u126 Z1544 126),Z2667,Z3890⟩,⟨Z891,Z1788,(R (R Z3232 u59 59) u61 61),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u101 Z1890 101),Z3332⟩,⟨⟨(R u7 Z344 7),(R Z4060 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1141 7),(R Z2218 u105 105),Z3570⟩,⟨⟨Z540,Z4141,Z540,Z540⟩,(R u92 Z1425 92),(R u57 Z2493 57),Z3763⟩,⟨Z758,Z1584,(R (R Z2774 u56 56) u62 62),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,(R u101 Z1941 101),Z3390⟩,⟨⟨Z447,(R Z4080 u100 100),Z447,Z447⟩,Z1187,Z2250,Z3615⟩,⟨Z594,(R u92 Z1441 92),(R (R Z2589 u113 113) u122 122),Z3817⟩,⟨Z802,Z1646,(R Z2829 u56 56),Z3934⟩⟩,⟨⟨⟨Z247,Z4024,Z247,Z247⟩,Z1019,(R u120 Z2057 120),Z3452⟩,⟨⟨Z473,(R Z4101 u127 127),Z473,Z473⟩,(R u57 Z1239 57),(R u37 Z2291 37),Z3663⟩,⟨Z665,Z1511,(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨Z871,Z1732,(R (R (R Z3074 u28 28) u58 58) u59 59),Z3952⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1091,(R (R Z2164 u105 105) u122 122),Z3521⟩,⟨⟨Z491,(R Z4119 u48 48),Z491,Z491⟩,(R (R Z1314 u28 28) u58 58),Z2382,Z3718⟩,⟨(R u7 Z710 7),Z1553,(R u120 Z2678 120),Z3898⟩,⟨Z897,Z1822,(R (R Z3237 u59 59) u61 61),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3975,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1843,Z3319⟩,⟨⟨(R u71 Z328 71),(R Z4049 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1119,Z2170,Z3534⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,Z1341,Z2408,Z3733⟩,⟨(R u7 Z723 7),Z1558,Z2688,Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3993,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u37 Z1908 37),Z3338⟩,⟨⟨(R u1 Z389 1),(R Z4067 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1151,Z2225,Z3578⟩,⟨⟨(R Z569 u28 28),(R Z4148 u48 48),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1430 92),Z2541,Z3778⟩,⟨Z770,Z1620,(R u126 (R u120 Z2793 120) 126),Z3921⟩⟩,⟨⟨⟨Z153,Z4011,Z153,Z153⟩,(R Z992 u28 28),(R u37 (R u7 Z1973 7) 37),Z3430⟩,⟨⟨Z454,Z4086,Z454,Z454⟩,(R Z1205 u56 56),Z2259,Z3632⟩,⟨(R Z621 u5 5),(R Z1469 u61 61),Z2601,Z3824⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2906 120) u128 128),Z3941⟩⟩,⟨⟨⟨Z293,Z4029,Z293,Z293⟩,Z1041,(R u57 Z2080 57),Z3500⟩,⟨⟨Z480,(R Z4106 u100 100),Z480,Z480⟩,(R u57 Z1250 57),Z2347,Z3689⟩,⟨Z678,Z1537,Z2651,Z3868⟩,⟨Z878,Z1757,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3959 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,Z910,(R u37 Z1879 37),Z3323⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4053 u93 93) u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1126,(R Z2191 u59 59),Z3548⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R (R Z1365 u28 28) u59 59),Z2468,Z3746⟩,⟨(R u71 Z739 71),Z1564,(R u37 Z2710 37),(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,Z940,(R u101 Z1933 101),Z3352⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),Z2232,Z3593⟩,⟨⟨Z573,Z4155,Z573,Z573⟩,(R u92 Z1434 92),(R Z2563 u58 58),Z3784⟩,⟨(R Z782 u48 48),(R Z1629 u28 28),(R u126 Z2797 126),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z157,Z4017,Z157,Z157⟩,Z997,(R u101 (R u71 Z1999 71) 101),Z3436⟩,⟨⟨Z458,(R Z4090 u48 48),Z458,Z458⟩,(R u120 Z1221 120),Z2268,Z3651⟩,⟨Z652,Z1500,(R Z2620 u59 59),Z3835⟩,⟨(R u65 Z843 65),Z1723,(R (R u120 Z2911 120) u128 128),Z3945⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4035,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z2138 u58 58),Z3508⟩,⟨⟨Z484,(R Z4111 u100 100),Z484,Z484⟩,Z1288,Z2368,Z3707⟩,⟨Z700,(R u126 Z1541 126),Z2661,Z3882⟩,⟨Z882,Z1765,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z914,(R u37 Z1885 37),Z3328⟩,⟨⟨(R u7 Z341 7),(R Z4057 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1132 7),Z2201,Z3566⟩,⟨⟨Z526,Z4137,Z526,Z526⟩,(R u92 Z1422 92),(R Z2486 u128 128),Z3754⟩,⟨(R u71 Z746 71),Z1569,Z2753,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4003,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,(R u101 Z1938 101),Z3385⟩,⟨⟨Z443,Z4076,Z443,Z443⟩,Z1182,Z2239,Z3603⟩,⟨⟨(R u92 Z584 92),(R Z4166 u127 127),(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1438 92),Z2580,Z3810⟩,⟨Z797,(R u92 Z1633 92),Z2817,Z3929⟩⟩,⟨⟨⟨Z161,Z4021,Z161,Z161⟩,(R u92 Z1007 92),(R (R Z2035 u48 48) u56 56),Z3445⟩,⟨⟨Z469,Z4094,Z469,Z469⟩,(R u120 Z1227 120),(R Z2275 u100 100),Z3658⟩,⟨Z659,Z1505,(R (R Z2641 u113 113) u123 123),Z3858⟩,⟨Z866,Z1728,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4039,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1083,(R Z2143 u58 58),Z3514⟩,⟨⟨Z488,Z4116,Z488,Z488⟩,(R (R Z1311 u28 28) u58 58),(R u126 Z2374 126),Z3713⟩,⟨Z704,(R u126 Z1545 126),(R u120 Z2674 120),Z3895⟩,⟨Z892,Z1791,(R (R Z3233 u59 59) u61 61),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3333⟩,⟨⟨Z360,(R Z4062 u93 93),Z360,Z360⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3572⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,(R u92 Z1426 92),(R u57 Z2497 57),Z3767⟩,⟨Z759,Z1585,(R (R Z2777 u56 56) u62 62),Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,Z1957,Z3395⟩,⟨⟨Z450,Z4081,Z450,Z450⟩,Z1193,Z2252,Z3616⟩,⟨Z599,(R u92 Z1442 92),(R (R Z2591 u113 113) u122 122),Z3820⟩,⟨Z803,(R Z1656 u128 128),(R Z2830 u56 56),(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z261,Z4025,Z261,Z261⟩,Z1023,(R u57 Z2067 57),Z3456⟩,⟨⟨Z476,(R Z4102 u127 127),Z476,Z476⟩,(R u57 Z1242 57),(R u37 Z2294 37),Z3665⟩,⟨Z668,Z1512,(R (R Z2646 u113 113) u123 123),Z3862⟩,⟨Z873,Z1735,(R (R (R Z3075 u28 28) u58 58) u59 59),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4043 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1101,(R (R Z2166 u105 105) u122 122),Z3524⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,(R u92 Z1325 92),Z2394,Z3721⟩,⟨(R u7 Z713 7),Z1554,(R u120 Z2680 120),Z3899⟩,⟨Z899,Z1839,Z3271,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3977,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,Z1844,Z3320⟩,⟨⟨(R u71 Z330 71),(R Z4050 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1120,Z2177,Z3539⟩,⟨⟨Z500,Z4127,Z500,Z500⟩,Z1358,Z2415,Z3739⟩,⟨(R u7 Z725 7),Z1560,(R u120 Z2691 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u37 Z1910 37),Z3339⟩,⟨⟨(R u1 Z392 1),Z4068,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1158 71),Z2226,Z3579⟩,⟨⟨(R Z570 u28 28),(R Z4150 u48 48),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1431 92),Z2544,Z3780⟩,⟨Z772,Z1626,(R u126 (R u120 Z2794 120) 126),Z3922⟩⟩,⟨⟨⟨Z154,Z4012,Z154,Z154⟩,(R Z994 u28 28),(R u37 (R u7 Z1974 7) 37),Z3432⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u120 Z1212 120),Z2261,Z3641⟩,⟨(R Z625 u5 5),(R Z1470 u61 61),(R Z2615 u59 59),Z3825⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2907 120) u128 128),Z3942⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4031,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1046 u5 5),Z2117,Z3501⟩,⟨⟨Z481,(R (R Z4107 u48 48) u100 100),Z481,Z481⟩,(R u57 Z1251 57),(R (R Z2353 u48 48) u62 62),Z3690⟩,⟨Z690,Z1538,Z2655,Z3875⟩,⟨Z879,Z1758,(R u126 (R u125 Z3193 125) 126),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z911,(R u37 Z1880 37),Z3324⟩,⟨⟨(R u7 Z337 7),(R Z4054 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1127,(R Z2193 u59 59),Z3550⟩,⟨⟨Z514,(R Z4133 u48 48),Z514,Z514⟩,(R (R Z1366 u28 28) u59 59),(R Z2482 u128 128),Z3749⟩,⟨(R u71 Z740 71),Z1565,(R u37 Z2712 37),(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z943,(R u101 Z1934 101),Z3353⟩,⟨⟨(R u65 Z424 65),(R Z4072 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),Z2233,Z3595⟩,⟨⟨(R u92 Z575 92),(R Z4157 u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 Z1435 92),(R Z2565 u58 58),Z3786⟩,⟨Z788,Z1630,Z2798,(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z158,(R Z4018 u93 93),Z158,Z158⟩,(R u92 Z998 92),(R u101 (R u71 Z2000 71) 101),Z3437⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R u120 Z1223 120),(R Z2270 u100 100),Z3652⟩,⟨Z653,Z1501,Z2626,Z3837⟩,⟨(R (R Z859 u89 89) u113 113),Z1724,(R u57 Z2926 57),Z3946⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4036,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1076,(R Z2140 u58 58),Z3509⟩,⟨⟨Z485,(R (R Z4113 u100 100) u127 127),Z485,Z485⟩,Z1305,(R u126 Z2369 126),Z3708⟩,⟨Z701,(R u126 Z1542 126),Z2662,Z3883⟩,⟨Z883,Z1773,Z3220,(R Z3964 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3986,Z35,Z35⟩,Z915,(R u37 (R Z1888 u5 5) 37),Z3330⟩,⟨⟨(R u7 Z342 7),(R (R Z4058 u48 48) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1135 7),Z2203,Z3568⟩,⟨⟨Z529,(R Z4139 u127 127),Z529,Z529⟩,(R u92 Z1423 92),(R Z2487 u128 128),Z3756⟩,⟨(R u71 Z749 71),Z1571,Z2760,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,(R u101 Z1939 101),Z3386⟩,⟨⟨Z444,(R Z4078 u127 127),Z444,Z444⟩,Z1183,Z2243,Z3613⟩,⟨(R u92 Z588 92),(R u92 Z1439 92),Z2583,Z3813⟩,⟨Z799,(R u92 Z1643 92),Z2821,Z3930⟩⟩,⟨⟨⟨Z162,(R Z4022 u100 100),Z162,Z162⟩,(R u92 Z1011 92),(R u120 Z2051 120),Z3446⟩,⟨⟨Z470,Z4097,Z470,Z470⟩,(R u120 Z1228 120),(R u37 Z2278 37),Z3660⟩,⟨Z661,Z1506,(R (R Z2642 u113 113) u123 123),Z3859⟩,⟨Z868,Z1729,Z3052,Z3950⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4040,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1087,Z2154,Z3515⟩,⟨⟨Z489,Z4117,Z489,Z489⟩,(R (R Z1312 u28 28) u58 58),(R u126 Z2375 126),Z3715⟩,⟨Z705,(R u126 Z1546 126),Z2675,Z3896⟩,⟨Z894,(R Z1813 u100 100),(R (R Z3234 u59 59) u61 61),(R Z3968 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1905,Z3334⟩,⟨⟨(R u71 Z363 71),(R (R Z4064 u93 93) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3574⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,(R u92 Z1427 92),(R u57 Z2499 57),Z3769⟩,⟨Z761,(R (R Z1603 u93 93) u127 127),(R u126 (R u120 Z2790 120) 126),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z976,Z1958,Z3424⟩,⟨⟨Z451,Z4082,Z451,Z451⟩,Z1194,Z2253,Z3617⟩,⟨Z602,(R u92 Z1444 92),(R (R Z2592 u113 113) u122 122),Z3821⟩,⟨Z805,(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120),(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z264,Z4026,Z264,Z264⟩,Z1025,(R u57 Z2070 57),Z3458⟩,⟨⟨Z477,(R Z4103 u100 100),Z477,Z477⟩,(R u57 Z1244 57),(R Z2299 u61 61),Z3666⟩,⟨Z673,Z1514,Z2647,Z3863⟩,⟨Z875,Z1737,(R (R (R Z3076 u28 28) u58 58) u59 59),Z3954⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4044,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1102,(R (R Z2167 u105 105) u122 122),Z3528⟩,⟨⟨Z493,Z4121,Z493,Z493⟩,(R u92 Z1326 92),Z2398,Z3722⟩,⟨(R u7 Z714 7),Z1555,Z2682,Z3900⟩,⟨Z901,Z1840,(R (R (R Z3290 u48 48) u56 56) u62 62),Z3972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1856964 ok1856964)
