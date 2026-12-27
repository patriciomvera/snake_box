import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 14362001472) (lf 15369281669) (lf 15369281669)) (lf 5167947789) (lf 62129454243881)) (node (node (lf 918828891648401540) (lf 3342667) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907596) (lf 126458870415456) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 119311307530437) (lf 139104127590605)) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 94905178124557991190806554) (lf 51132995575837) (lf 1007699)) (node (node (lf 4228112407) (lf 983064) (lf 4228112407) (lf 4228112407)) (lf 125907571875973) (lf 9445746397716005126304) (lf 1153061708313116862))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 15302418532) (lf 26940786647049) (lf 26940786647049)) (lf 909391) (lf 128108608659657)) (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 12618104422856248672278) (lf 69826438324327)) (node (node (lf 1261021641035644936) (lf 3383707) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11658900734477227884572) (lf 139103322218653) (lf 7986798679)) (node (node (lf 53328528793625) (lf 139648446742556) (lf 53328528793625) (lf 53328528793625)) (lf 8486430125394151096454) (lf 8634112179769926238370) (lf 3285391))) (node (node (node (lf 188423) (lf 3326269) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 101553901283135817486237712) (lf 16040943843)) (node (node (lf 11879456905) (lf 3473761) (lf 11879456905) (lf 11879456905)) (lf 62126769446957) (lf 123709622509769) (lf 62129856946281)) (node (node (lf 120409073868947) (lf 1597447) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 8523833451)) (node (node (lf 123156108132508) (lf 17046683688) (lf 123156108132508) (lf 123156108132508)) (lf 128107668906183) (lf 130307497435301) (lf 3326221))) (node (node (node (lf 79174032212100) (lf 3227973) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350181) (lf 17047347326) (lf 33538393350181) (lf 33538393350181)) (lf 14698586323) (lf 68726792429613)) (node (node (lf 945840594210685075) (lf 3309929) (lf 945840594210685075) (lf 945840594210685075)) (lf 1343636) (lf 14698569883) (lf 141303419363537)) (node (node (lf 121506840682651) (lf 1106040) (lf 121506840682651) (lf 121506840682651)) (lf 1859779) (lf 1585320401457348640) (lf 140754468831452)) (node (node (lf 15235113123) (lf 139649520484396) (lf 15235113123) (lf 15235113123)) (lf 876635) (lf 131407143526599) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 56627600613411) (lf 16107044928) (lf 56627600613411) (lf 56627600613411)) (lf 14832771277) (lf 66528037642341)) (node (node (lf 647185) (lf 3260753) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 139653010145376) (lf 3288719403) (lf 3288719403)) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (lf 12752216218) (lf 105181121531399715726917660) (lf 679987)) (node (node (lf 10805829783) (lf 102265050841116) (lf 10805829783) (lf 10805829783)) (lf 125908377182341) (lf 6913040483) (lf 141304358904033))) (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 983107) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1958095) (lf 128108541542600)) (node (node (lf 5435957261) (lf 3490139) (lf 5435957261) (lf 5435957261)) (lf 12819226791) (lf 122610110881943) (lf 110621361578709332299202606)) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956091) (lf 139103053652125) (lf 16577781975)) (node (node (lf 53328528777241) (lf 1597480) (lf 53328528777241) (lf 53328528777241)) (lf 57729259987013) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 1237127) (lf 3309887) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 14362001487) (lf 102815948431523) (lf 102815948431523)) (lf 132505178579089) (lf 1941613)) (node (node (lf 14027202705) (lf 3375461) (lf 14027202705) (lf 14027202705)) (lf 62126769446929) (lf 123159866687688) (lf 62129454063665)) (node (node (lf 981886983952621714) (lf 1695879) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806208975238779502624) (lf 140202833862871) (lf 2072701)) (node (node (lf 2617548835) (lf 13087637548) (lf 2617548835) (lf 2617548835)) (lf 7969930299079227113608) (lf 1062975421309026468) (lf 3260687))) (node (node (node (lf 24740957888517) (lf 3342663) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 126458065109076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14698569875) (lf 132507057873125)) (node (node (lf 15944596496389) (lf 3309933) (lf 15944596496389) (lf 15944596496389)) (lf 12819161239) (lf 68725987057755) (lf 141303419314353)) (node (node (lf 88521223348365) (lf 327704) (lf 88521223348365) (lf 88521223348365)) (lf 46734143692805) (lf 123710025212113) (lf 14093884496544902529118)) (node (node (lf 55528088969251) (lf 13893058618) (lf 55528088969251) (lf 55528088969251)) (lf 1925325) (lf 9076870068535266394278) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 13423370312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13758931085) (lf 66527500738601)) (node (node (lf 647199) (lf 3424597) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 990909030104334484) (lf 9298240007367613317292)) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (lf 68723839311931) (lf 139103053766869) (lf 1859795)) (node (node (lf 12819095707) (lf 10469629980) (lf 12819095707) (lf 12819095707)) (lf 8412670172895966150788) (lf 6913024035) (lf 141304291786976))) (node (node (node (lf 10000375941) (lf 3359023) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 17047249022) (lf 1400875) (lf 1400875)) (lf 62128917192781) (lf 7449976939)) (node (node (lf 5436088337) (lf 3244383) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 9076798002144061571270) (lf 132507192058031)) (node (node (lf 10404369013426501148690) (lf 327687) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705567) (lf 53332690034775) (lf 8121139304)) (node (node (lf 35736342700049) (lf 14227767336) (lf 35736342700049) (lf 35736342700049)) (lf 57729259970569) (lf 13134568224772871192612) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 3408193) (lf 22541666164741) (lf 22541666164741)) (node (lf 129205167055019) (lf 15436734566) (lf 129205167055019) (lf 129205167055019)) (lf 132506252353681) (lf 68726792478821)) (node (node (lf 1812127763) (lf 3506533) (lf 1812127763) (lf 1812127763)) (lf 97318457409680) (lf 8255168603) (lf 13577312605488510795824)) (node (node (lf 51129237020685) (lf 15033171975) (lf 51129237020685) (lf 51129237020685)) (lf 1441187618913386528) (lf 140202699612319) (lf 1711436586065559612)) (node (node (lf 3422871587) (lf 116559775957036) (lf 3422871587) (lf 3422871587)) (lf 8560262142083443753096) (lf 108203214782563847118798918) (lf 3490065))) (node (node (node (lf 9887797121271134789636) (lf 3457353) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 90673421238059478307602444) (lf 123159664394326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 46734814781461) (lf 130307900350637)) (node (node (lf 10537312403) (lf 3309935) (lf 10537312403) (lf 10537312403)) (lf 34638710399019) (lf 68725718605853) (lf 9445818464107209818288)) (node (node (lf 990879889489084564) (lf 13422362648) (lf 990879889489084564) (lf 990879889489084564)) (lf 55531042021381) (lf 141302345474265) (lf 14093884494345342271550)) (node (node (lf 55528088969221) (lf 131953878499386) (lf 55528088969221) (lf 55528088969221)) (lf 1053962173398220994) (lf 9076870067985174806694) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3506473) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 14362894422) (lf 26940786663461) (lf 26940786663461)) (lf 8707854109071898083468) (lf 62129453998121)) (node (node (lf 1302673) (lf 3359063) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 47834326425623) (lf 62129856929839)) (node (node (lf 18143619768329) (lf 3473789) (lf 18143619768329) (lf 18143619768329)) (lf 35738221912093) (lf 139103322218709) (lf 8121147495)) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (lf 98531217785703672605851654) (lf 15369789603) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (lf 62127843385361) (lf 109412288176133265261609002)) (node (node (lf 10805715085) (lf 3342687) (lf 10805715085) (lf 10805715085)) (lf 35737416605737) (lf 9076798002144061472918) (lf 8855513644349823500462)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 17114325179) (lf 69825498701855) (lf 8523849851)) (node (node (lf 87046200935750735069642768) (lf 15435874344) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12101532530700077023240) (lf 130307497681093) (lf 3326217))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578930204834) (lf 1695864) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5704933395) (lf 62129722662957)) (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 14832853203) (lf 141303419363565)) (node (node (lf 85837127663781805736280084) (lf 15436144742) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 811075) (lf 9371954918370892693662) (lf 140754468831452)) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (lf 876621) (lf 108203214782563297027211302) (lf 3277077))) (node (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 14362280022) (lf 130303739125901) (lf 130303739125901)) (lf 1531270608053633044) (lf 132507057823917)) (node (node (lf 117108525670533) (lf 3441009) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665770) (lf 68725987057741) (lf 974947)) (node (node (lf 2214846487) (lf 15033171992) (lf 2214846487) (lf 2214846487)) (lf 125907840344261) (lf 141302345375905) (lf 140203773386943)) (node (node (lf 15369281699) (lf 1597504) (lf 15369281699) (lf 15369281699)) (lf 7315529805) (lf 57731273498697) (lf 3391773))))) (node (node (node (node (node (lf 286725) (lf 3359011) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 15033172032) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7315628109) (lf 66527500755017)) (node (node (lf 139271) (lf 3178833) (lf 139271) (lf 139271)) (node (lf 1062944631225090188) (lf 131956428636256) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 121510330785941) (lf 139104127590573)) (node (node (lf 17044108140563) (lf 3359091) (lf 17044108140563) (lf 17044108140563)) (lf 105015911211163) (lf 68725718556701) (lf 1007667)) (node (node (lf 6375596055) (lf 17046683672) (lf 6375596055) (lf 6375596055)) (lf 125908377247941) (lf 9445746397715736690848) (lf 1148553160883421374))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 15436636262) (lf 57727112224777) (lf 57727112224777)) (lf 1712335) (lf 132506789404873)) (node (node (lf 927837191354318982) (lf 3539287) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 16912449656) (lf 11745452199) (lf 11745452199)) (lf 12618104419007622332438) (lf 69826438324271)) (node (node (lf 1261025489527685128) (lf 3408255) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1564735) (lf 139103053717709) (lf 17114783975)) (node (node (lf 53330676293663) (lf 11543085096) (lf 53330676293663) (lf 53330676293663)) (lf 8486466157489704943750) (lf 1876069) (lf 3293443))) (node (node (node (lf 319495) (lf 3211583) (lf 319495) (lf 319495)) (node (lf 10994736881380318601250) (lf 139651399532616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 101553901350691461298487312) (lf 16040943787)) (node (node (lf 14026940553) (lf 3490145) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 123709622493385) (lf 62129856946257)) (node (node (lf 837756402579759250) (lf 1597575) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356260913) (lf 105785658223678075989245982) (lf 8523833435)) (node (node (lf 123156108132496) (lf 102266124582956) (lf 123156108132496) (lf 123156108132496)) (lf 119311039013061) (lf 1062977070778040516) (lf 3162383))) (node (node (node (lf 109960357789828) (lf 3342661) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926672416805) (lf 117661971955796) (lf 59926672416805) (lf 59926672416805)) (lf 14295916691) (lf 59930162339885)) (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (lf 1564839) (lf 999920078253867162) (lf 141303419363505)) (node (node (lf 86322065875085) (lf 16912539772) (lf 86322065875085) (lf 86322065875085)) (lf 1613893) (lf 1585320401457250336) (lf 2089087)) (node (node (lf 1017906985415508131) (lf 12482773050) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 12175328519692063703106) (lf 131407143526567) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 983104) (lf 56628003282983) (lf 56628003282983)) (lf 15906513101) (lf 62129454227529)) (node (node (lf 253959) (lf 3342673) (lf 253959) (lf 253959)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 990910679573217476) (lf 8855504637150434525356)) (node (node (lf 10256777031044682629126) (lf 3449251) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550750362) (lf 123709890978005) (lf 13651140118577370775602)) (node (node (lf 12819112095) (lf 10469531676) (lf 12819112095) (lf 12819112095)) (lf 8412670172896167502018) (lf 7181475939) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3440941) (lf 10000343173) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 1597560) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1712209) (lf 131957033582792)) (node (node (lf 2214731785) (lf 3277149) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 122609976631447) (lf 132507192090855)) (node (node (lf 32437539397651) (lf 1105944) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956079) (lf 9298167940976811344076) (lf 2023655)) (node (node (lf 35736342732817) (lf 13422362664) (lf 35736342732817) (lf 35736342732817)) (lf 57729796874311) (lf 13134568226422340206660) (lf 3416479))) (node (node (node (lf 1368199) (lf 3326271) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 15033172047) (lf 129204227498147) (lf 129204227498147)) (lf 132506252353737) (lf 62129722712165)) (node (node (lf 7674638256168252833928) (lf 3391845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 123159866671304) (lf 13577312605488510992464)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 1441187619047702576) (lf 123710025162911) (lf 68726792364093)) (node (node (lf 2885984291) (lf 109962706092076) (lf 2885984291) (lf 2885984291)) (lf 8560226109437932765320) (lf 1062977070777794724) (lf 3293455))) (node (node (node (lf 42334217805837) (lf 3375433) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421184014633310388236) (lf 131955623329876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 8043744303020015894674) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (lf 135252682260630) (lf 53332555816989) (lf 9445818464107210014928)) (node (node (lf 121506840682637) (lf 11543085080) (lf 121506840682637) (lf 121506840682637)) (lf 55530236715013) (lf 141302345490653) (lf 14093884496544902529086)) (node (node (lf 55528357404707) (lf 117660227125306) (lf 55528357404707) (lf 55528357404707)) (lf 1794243) (lf 8781695141208057757862) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3408169) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1597519) (lf 15503515811) (lf 15503515811)) (lf 15906611405) (lf 57731139051561)) (node (node (lf 647215) (lf 3473749) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 990910679573102740) (lf 1957999)) (node (node (lf 963857191810515078) (lf 3391869) (lf 963857191810515078) (lf 963857191810515078)) (lf 33539064438813) (lf 121510733455517) (lf 16510632146)) (node (node (lf 14966579355) (lf 117658213859356) (lf 14966579355) (lf 14966579355)) (lf 1630279) (lf 7181459491) (lf 141304157569248))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 25841543503907) (lf 13422420040) (lf 25841543503907) (lf 25841543503907)) (lf 53331750395921) (lf 7315742763)) (node (node (lf 5436219409) (lf 3277151) (lf 5436219409) (lf 5436219409)) (lf 35737416622121) (lf 8191327264458147414166) (lf 140203907735727)) (node (node (lf 87421711769747) (lf 1105960) (lf 87421711769747) (lf 87421711769747)) (lf 11732696719070832476190) (lf 69825498701915) (lf 991350)) (node (node (lf 53328528744465) (lf 14362001448) (lf 53328528744465) (lf 53328528744465)) (lf 12101532530700077023300) (lf 13134568226422339960868) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167022243) (lf 16107044943) (lf 129205167022243) (lf 129205167022243)) (lf 1728595) (lf 68726792478765)) (node (node (lf 3422740499) (lf 3539301) (lf 3422740499) (lf 3422740499)) (lf 131953275027628) (lf 6376087579) (lf 13577312605488242360368)) (node (node (lf 51131384569877) (lf 15033491552) (lf 51131384569877) (lf 51131384569877)) (lf 565315) (lf 140202699579551) (lf 14020088513050138345532)) (node (node (lf 3422904355) (lf 117659287601196) (lf 3422904355) (lf 3422904355)) (lf 647245) (lf 108203214782563847118798886) (lf 3391763))) (node (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 125358687682646) (lf 97318390292645) (lf 97318390292645)) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 34638710399003) (lf 53332555767885) (lf 9445818464106941382832)) (node (node (lf 990879889489084556) (lf 647192) (lf 990879889489084556) (lf 990879889489084556)) (lf 97926090784102505085681668) (lf 141302345441489) (lf 141304358887647)) (node (node (lf 10773348923200854310916) (lf 12483231802) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1679437) (lf 1908841) (lf 3244315)))) (node (node (node (node (lf 873787397950718084) (lf 3522857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (lf 663631) (lf 66527500509225)) (node (node (lf 1433745) (lf 3408215) (lf 1433745) (lf 1433745)) (node (lf 91277957943850287122169894) (lf 139653412798566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 18143619751945) (lf 3506557) (lf 18143619751945) (lf 18143619751945)) (lf 68723839311917) (lf 123709890928797) (lf 8121147479)) (node (node (lf 18144022470681) (lf 131951865233436) (lf 18144022470681) (lf 18144022470681)) (lf 98531217821735768159698950) (lf 15772475619) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32438747488291) (lf 126457259802696) (lf 32438747488291) (lf 32438747488291)) (lf 62128917192721) (lf 16040960235)) (node (node (lf 11879456909) (lf 3375457) (lf 11879456909) (lf 11879456909)) (lf 26941055115281) (lf 9076798001593970114710) (lf 9372026984762365821102)) (node (node (lf 120407060603027) (lf 524295) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866543) (lf 69825364451415) (lf 8389615723)) (node (node (lf 123705863954589) (lf 16107044904) (lf 123705863954589) (lf 123705863954589)) (lf 12101532530700077006856) (lf 130307497681061) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064422562) (lf 16912449615) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6107619411) (lf 68727060930637)) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 14832853147) (lf 132507192107217)) (node (node (lf 85837127663781805736280076) (lf 16107044871) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1614019) (lf 1843297) (lf 17181941996)) (node (node (lf 15235063971) (lf 131952938975276) (lf 15235063971) (lf 15235063971)) (lf 745551) (lf 131407277777123) (lf 3162391))) (node (node (node (lf 95118293049477) (lf 3244363) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 138552827412566) (lf 130303739076749) (lf 130303739076749)) (lf 12544200348022960848916) (lf 139104396091597)) (node (node (lf 14295474325) (lf 3457393) (lf 14295474325) (lf 14295474325)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 974931)) (node (node (lf 4228128799) (lf 15301640216) (lf 4228128799) (lf 4228128799)) (lf 112713432342661) (lf 9445746397716005191888) (lf 1153061708850118878)) (node (node (lf 11611185285) (lf 13422362688) (lf 11611185285) (lf 11611185285)) (lf 5436448781) (lf 57731273498665) (lf 3440925))))) (node (node (node (node (node (lf 286739) (lf 3424547) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 15301640256) (lf 1368103) (lf 1368103)) (lf 7315496973) (lf 66527500754985)) (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 15033368672) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 121510599237829) (lf 130307497500845)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 104466155389082) (lf 68725718491165) (lf 811091)) (node (node (lf 6375858207) (lf 10469310492) (lf 6375858207) (lf 6375858207)) (lf 117111747289221) (lf 9445746396616225063072) (lf 141304359002353))) (node (node (node (lf 1409392645) (lf 3326251) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 16107044931) (lf 57727649128457) (lf 57727649128457)) (lf 1695943) (lf 132506789388489)) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 17046683768) (lf 12819226795) (lf 12819226795)) (lf 12618104422856248573974) (lf 69826438291503)) (node (node (lf 1261025489527668744) (lf 3441023) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356244527) (lf 121510330736797) (lf 17114783959)) (node (node (lf 18143888220177) (lf 12482723880) (lf 18143888220177) (lf 18143888220177)) (lf 1646665) (lf 59930430971973) (lf 3318163))) (node (node (node (lf 581639) (lf 3244351) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 14227767375) (lf 96218878664867) (lf 96218878664867)) (lf 132506252353741) (lf 15772442795)) (node (node (lf 11879587985) (lf 3514795) (lf 11879587985) (lf 11879587985)) (lf 62126769446953) (lf 123159866687700) (lf 62129722695761)) (node (node (lf 981871590655615122) (lf 13422878792) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356260897) (lf 123710025195735) (lf 8523833403)) (node (node (lf 123156108116112) (lf 11543248940) (lf 123156108116112) (lf 123156108116112)) (lf 128107668906181) (lf 1062977070778040484) (lf 3211535))) (node (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (lf 14698602707) (lf 68726792233005)) (node (node (lf 15944596496403) (lf 3539307) (lf 15944596496403) (lf 15944596496403)) (lf 1564823) (lf 1810525) (lf 141303419347177)) (node (node (lf 121506572230805) (lf 17046683655) (lf 121506572230805) (lf 121506572230805)) (lf 55530505183301) (lf 1585320401323032608) (lf 69826975096895)) (node (node (lf 1351717) (lf 13087752250) (lf 1351717) (lf 1351717)) (lf 1679555) (lf 131407143297191) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 16912449600) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14832738501) (lf 62129454227497)) (node (node (lf 385031) (lf 3375445) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 990910679573217428) (lf 9298240007368015970476)) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (lf 35738222026797) (lf 139103322218715) (lf 2023651)) (node (node (lf 14966595743) (lf 13087506460) (lf 14966595743) (lf 14966595743)) (lf 7822338331541218279556) (lf 6778806307) (lf 141304291885296))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929608) (lf 16913031292) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 53331750395977) (lf 131957033566408)) (node (node (lf 3288473609) (lf 3162463) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 118211661586583) (lf 140203907735787)) (node (node (lf 50031738724379) (lf 10469212167) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956063) (lf 8265136760400524181660) (lf 2023639)) (node (node (lf 53328528777233) (lf 647208) (lf 53328528777233) (lf 53328528777233)) (lf 57729796874309) (lf 13134568226422340206628) (lf 3449251))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 15301640271) (lf 129205167038635) (lf 129205167038635)) (lf 123709085524113) (lf 68727060930667)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 1794139) (lf 13577312605488510992432)) (node (node (lf 51129237069845) (lf 14362001415) (lf 51129237069845) (lf 51129237069845)) (lf 1441187619047702560) (lf 140202833862815) (lf 1711436586065690716)) (node (node (lf 3422855203) (lf 11543371820) (lf 3422855203) (lf 3422855203)) (lf 8560262138234951729288) (lf 1892455) (lf 3326223))) (node (node (node (lf 9887797112474236461060) (lf 3408201) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 90673421238059478307651596) (lf 14228062292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1744981) (lf 132507057873069)) (node (node (lf 46730922074117) (lf 3211631) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 68725718605909) (lf 9445818464107210014896)) (node (node (lf 121506572181645) (lf 524312) (lf 121506572181645) (lf 121506572181645)) (lf 55531042086981) (lf 123710025179297) (lf 14093884496544902398014)) (node (node (lf 24741763391493) (lf 125356808634426) (lf 24741763391493) (lf 24741763391493)) (lf 1925315) (lf 9076843046387410583718) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 14228676692) (lf 15503581351) (lf 15503581351)) (lf 14832738445) (lf 66528037642313)) (node (node (lf 9961593105864873607174) (lf 3490133) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243495) (lf 131956831289446) (lf 4228243495) (lf 4228243495)) (lf 1761367) (lf 62129856929895)) (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860077) (lf 139103053766813) (lf 2023543)) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (lf 56630687899719) (lf 15504023779) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 116561655005256) (lf 32438747504683) (lf 32438747504683)) (lf 62128917192777) (lf 7449960547)) (node (node (lf 82209907429036952849055752) (lf 3293535) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695688745) (lf 9076798002144061571222) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 11543085063) (lf 102815008792731) (lf 102815008792731)) (lf 12819325103) (lf 69825498701911) (lf 8121139304)) (node (node (lf 53330676293657) (lf 15033172008) (lf 53330676293657) (lf 53330676293657)) (lf 99135754491495030974873608) (lf 130307766132963) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981860438178) (lf 16107823216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839167571) (lf 68727060930661)) (node (node (lf 82814444134824463330082835) (lf 3359079) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 131953275027600) (lf 104576584825608357357961242) (lf 13577312604388730732592)) (node (node (lf 85835946946058649289785356) (lf 15301640199) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 581699) (lf 8265145767599913156766) (lf 1711436585126035516)) (node (node (lf 87650737709102135901454371) (lf 123156845821996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 630851) (lf 108203214755541699262988326) (lf 3490067))) (node (node (node (lf 95117487743109) (lf 3539273) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 126458199326806) (lf 95119232770189) (lf 95119232770189)) (lf 1531274456545771588) (lf 139104396091621)) (node (node (lf 14295408787) (lf 3375473) (lf 14295408787) (lf 14295408787)) (lf 67624193466427) (lf 68725987057749) (lf 9445818463007429755056)) (node (node (lf 990878240020267148) (lf 14227767320) (lf 990878240020267148) (lf 990878240020267148)) (lf 97926681079912863791333380) (lf 123709622460577) (lf 141304358887615)) (node (node (lf 11611185315) (lf 138550948364346) (lf 11611185315) (lf 11611185315)) (lf 5436448837) (lf 62129454243941) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 15033983072) (lf 26940786663433) (lf 26940786663433)) (lf 647239) (lf 108807456308923179341512744)) (node (node (lf 1302663) (lf 3424599) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 16107110512) (lf 11879702699) (lf 11879702699)) (lf 65427317907479) (lf 62129856897071)) (node (node (lf 10330320810210796666888) (lf 3539325) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311901) (lf 139103322218701) (lf 8523800679)) (node (node (lf 35736342749213) (lf 10469965852) (lf 35736342749213) (lf 35736342749213)) (lf 127008023060679) (lf 15504007331) (lf 3252619))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (lf 101553901350691461298487368) (lf 15906726115)) (node (node (lf 14026940557) (lf 3408225) (lf 14026940557) (lf 14026940557)) (lf 62125695672361) (lf 123709622509781) (lf 9372022478413690945710)) (node (node (lf 120409073885339) (lf 1105984) (lf 120409073885339) (lf 120409073885339)) (lf 17114325167) (lf 69825364418591) (lf 8389615707)) (node (node (lf 123705863938193) (lf 983080) (lf 123705863938193) (lf 123705863938193)) (lf 119310502125765) (lf 125909316706469) (lf 3195149))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 16913129596) (lf 1417261) (lf 1417261)) (lf 5839151123) (lf 68727060930605)) (node (node (lf 10403111059) (lf 3506535) (lf 10403111059) (lf 10403111059)) (lf 1378133375235407890) (lf 14967070931) (lf 132507192107185)) (node (node (lf 85837127663781805736230924) (lf 16107233392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1630403) (lf 53332690051153) (lf 17181941980)) (node (node (lf 11476983971) (lf 11543707692) (lf 11476983971) (lf 11476983971)) (lf 876623) (lf 128108608643239) (lf 3211543))) (node (node (node (lf 112711552966797) (lf 3260747) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 139652339056726) (lf 792728653582860428) (lf 792728653582860428)) (lf 1531274456545656852) (lf 139104396091565)) (node (node (lf 14295408773) (lf 3482023) (lf 14295408773) (lf 14295408773)) (lf 94905178124558541550600218) (lf 68725987057693) (lf 974899)) (node (node (lf 2080595991) (lf 15435874328) (lf 2080595991) (lf 2080595991)) (lf 125908377215173) (lf 8302034753247350751392) (lf 1153061708850118846)) (node (node (lf 15369347237) (lf 647232) (lf 15369347237) (lf 15369347237)) (lf 6241755205) (lf 66528037642343) (lf 3490077))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506467) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 25841275035683) (lf 15435874368) (lf 25841275035683) (lf 25841275035683)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 385041) (lf 3244369) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (lf 121510599237781) (lf 139104127393965)) (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (lf 12752216234) (lf 105180088500219139439820828) (lf 811059)) (node (node (lf 10805829787) (lf 94568469331996) (lf 10805829787) (lf 10805829787)) (lf 125907840311429) (lf 1859683) (lf 141304359002337))) (node (node (node (lf 2483134469) (lf 3375405) (lf 2483134469) (lf 2483134469)) (node (lf 10920688686960707141640) (lf 16107724912) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1827023) (lf 131957033582820)) (node (node (lf 1140957193) (lf 3391835) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 119311441748119) (lf 110620845065368920025317422)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 35738356244511) (lf 139103053717661) (lf 2089207)) (node (node (lf 35736342732825) (lf 524328) (lf 35736342732825) (lf 35736342732825)) (lf 44535120453701) (lf 57731139018789) (lf 3326211))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 14228774996) (lf 102816082665643) (lf 102816082665643)) (lf 123709085556881) (lf 1071986469458690218)) (node (node (lf 14027071633) (lf 3539297) (lf 14027071633) (lf 14027071633)) (lf 62125695639569) (lf 119311374647496) (lf 62129722695729)) (node (node (lf 981886983952629915) (lf 1105999) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356162593) (lf 140202833862875) (lf 8255266875)) (node (node (lf 1335331) (lf 11543273516) (lf 1335331) (lf 1335331)) (lf 8560262142083443769540) (lf 1044961022799544484) (lf 3244303))) (node (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 125358553464916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14430134419) (lf 110016382146554406048989228)) (node (node (lf 46730922074131) (lf 3244397) (lf 46730922074131) (lf 46730922074131)) (lf 1368215) (lf 53332555817045) (lf 141303419314385)) (node (node (lf 121506572230797) (lf 17046757502) (lf 121506572230797) (lf 121506572230797)) (lf 55531042054213) (lf 123710025212121) (lf 69826438225983)) (node (node (lf 24741763391523) (lf 109963645616186) (lf 24741763391523) (lf 24741763391523)) (lf 1794253) (lf 9076870068535266394310) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 17046683712) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 15906480325) (lf 66527500738633)) (node (node (lf 385055) (lf 3391829) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 15301804132) (lf 7449485359) (lf 7449485359)) (lf 972894631594852500) (lf 9298226494919463764140)) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (lf 35738222026781) (lf 123709890977949) (lf 2023635)) (node (node (lf 10671579287) (lf 109961632350236) (lf 10671579287) (lf 10671579287)) (lf 8412634141899923931268) (lf 7181492323) (lf 141304291885280))) (node (node (node (lf 13221568645) (lf 3522861) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331913224) (lf 17046683715) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 62127843418185) (lf 1925227)) (node (node (lf 5435957257) (lf 3211615) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 122609976533143) (lf 140203907735783)) (node (node (lf 10404368998033204142098) (lf 10470088732) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 1826911) (lf 8121139304)) (node (node (lf 53330676293661) (lf 1695784) (lf 53330676293661) (lf 53330676293661)) (lf 44535120437257) (lf 13134550210374361710628) (lf 3482023))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 15302516836) (lf 102816082649251) (lf 102816082649251)) (lf 132505178546321) (lf 62129722712109)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 6376104027) (lf 111225344864161882050265136)) (node (node (lf 33537319477269) (lf 14362402902) (lf 33537319477269) (lf 33537319477269)) (lf 1441187619047604256) (lf 140202699612375) (lf 1711436586065690684)) (node (node (lf 2886000675) (lf 13892943916) (lf 2886000675) (lf 2886000675)) (lf 8560262142083443769480) (lf 61029808136231) (lf 3457297))) (node (node (node (lf 9887797121270329483268) (lf 3424585) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238057828838834188) (lf 139652204838996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 51132995624981) (lf 139104127639781)) (node (node (lf 10182981046450943836164) (lf 3285391) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638710399027) (lf 51133398294557) (lf 8892402629997261095088)) (node (node (lf 720662262378037388) (lf 1597464) (lf 720662262378037388) (lf 720662262378037388)) (lf 55530505150469) (lf 141302345490593) (lf 14093884496544365527102)) (node (node (lf 55528357437477) (lf 126456320278586) (lf 55528357437477) (lf 55528357437477)) (lf 1925339) (lf 9076870068535266164902) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 14362001475) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15906480269) (lf 66528037642281)) (node (node (lf 1187975) (lf 3539285) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 15436021862) (lf 7449468967) (lf 7449468967)) (lf 52232641470487) (lf 69826572574827)) (node (node (lf 13745439023113) (lf 3441021) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860061) (lf 123709890928845) (lf 8523817079)) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (lf 98530627489893313900199942) (lf 15772459235) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3195187) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 123158724870216) (lf 32438613270563) (lf 32438613270563)) (lf 53331750363153) (lf 7449960491)) (node (node (lf 9731940489) (lf 3318163) (lf 9731940489) (lf 9731940489)) (lf 62126769446959) (lf 9076770979996205891734) (lf 140203773452463)) (node (node (lf 120407194837147) (lf 11543830572) (lf 120407194837147) (lf 120407194837147)) (lf 12819325087) (lf 53332690001951) (lf 991336)) (node (node (lf 53330676293649) (lf 15301640232) (lf 53330676293649) (lf 53330676293649)) (lf 12101532526851584983048) (lf 128108474425509) (lf 3211529))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064430763) (lf 983119) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6107603027) (lf 62129722662989)) (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (lf 131953275011216) (lf 14967087323) (lf 132507192107241)) (node (node (lf 85837127537679366701088780) (lf 15301927012) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 680003) (lf 9371954918371161129118) (lf 141304224653533)) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (lf 745549) (lf 108203214782563847118569510) (lf 3522835))) (node (node (node (lf 95118293082253) (lf 3162443) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 131955757547606) (lf 130303739125925) (lf 130303739125925)) (lf 1531274456545771540) (lf 132507057823949)) (node (node (lf 10537312389) (lf 3408241) (lf 10537312389) (lf 10537312389)) (lf 33539064422427) (lf 53332555767837) (lf 1007735)) (node (node (lf 990879889489035404) (lf 14362001432) (lf 990879889489035404) (lf 990879889489035404)) (lf 117111747322053) (lf 141302345441441) (lf 141304358756543)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (lf 6241787981) (lf 66527500755045) (lf 3326235)))) (node (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 15301640259) (lf 57727112241161) (lf 57727112241161)) (lf 778319) (lf 132506789404901)) (node (node (lf 1433735) (lf 3473751) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 12618104422856248672326) (lf 69826572574767)) (node (node (lf 1261025489527685140) (lf 3359103) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570745373) (lf 123709890863261) (lf 8523800663)) (node (node (lf 35736342749209) (lf 138548935098396) (lf 35736342749209) (lf 35736342749209)) (lf 7896134315035445444742) (lf 15772442787) (lf 3260675))) (node (node (node (lf 73735) (lf 3277117) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 13422755912) (lf 58827831861283) (lf 58827831861283)) (lf 101553310987325458780586000) (lf 15906726059)) (node (node (lf 10805715081) (lf 3440993) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 119311441764553) (lf 1974385)) (node (node (lf 102815008776339) (lf 548871) (lf 102815008776339) (lf 102815008776339)) (lf 17114325151) (lf 105784551419033653416149022) (lf 8389615675)) (node (node (lf 88521290514576) (lf 16912449576) (lf 88521290514576) (lf 88521290514576)) (lf 128106595147973) (lf 130307766132933) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3195205) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 17046683727) (lf 26941055131661) (lf 26941055131661)) (lf 14430150867) (lf 68726792429645)) (node (node (lf 14161240211) (lf 3539303) (lf 14161240211) (lf 14161240211)) (lf 1351829) (lf 14967070875) (lf 141303419363561)) (node (node (lf 88521223397525) (lf 983047) (lf 88521223397525) (lf 88521223397525)) (lf 1728707) (lf 1585320401457348688) (lf 16980476124)) (node (node (lf 15235080355) (lf 138550008840236) (lf 15235080355) (lf 15235080355)) (lf 876611) (lf 131407277777063) (lf 3227927))) (node (node (node (lf 918820095555379332) (lf 3293515) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693907620) (lf 125359358771296) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 121510599237843) (lf 132507057627309)) (node (node (lf 954848892909928580) (lf 3506545) (lf 954848892909928580) (lf 954848892909928580)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 1007715)) (node (node (lf 4228112411) (lf 16107044888) (lf 4228112411) (lf 4228112411)) (lf 117111478853765) (lf 9445746397716005191840) (lf 1153061708849987774)) (node (node (lf 125905692565637) (lf 1695808) (lf 125905692565637) (lf 125905692565637)) (lf 7315497029) (lf 62129454243913) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb43894c478c860952622c45b0a62127a621c9170e99310639c876c8f2b24343ca800690c324244304c3f8e461abc2f34c3d8e4622762ce87128f5b15843d6889c987702fc015806098731244249845f099130de39f8c3589fa1d42440c88107c530ce10282ea9863048c5e18350985f19243af4c2d88be12fc2464c2b8a36130c2494c2986222ac2613c8bf0ac91c0e38187070ea6233c2d64c2588aa0d9c23c8b330b55308e2c785911565308627a8476983f1c0423b488f911e0edc48a886c97db0d9c5f64c1d8ea62df65be8476983708242ea4c198e9e2bf436a4b39872a175241ac83501292cc60d48564919f2ce446747ed96621fb23f7c6550e9d1fa648587e88f671ecc3f74c178c121cda3e2c7c50129305654987370c222702601cc031485304e1ca8c118b12174240bc07d05051ebe3d78816981f2a4c606c6110e6d302e2208c09812a220c48687c2980f1c6c39a4c05958208ba40ac90b1029300e5bf89c0980307f41704bff8c3e17125fec0eb17bd2fee581856497f308bc1a78ac1958220525fbc4350ac92fd61878bf097e717cc39b487b90f60f8a5f8c1a706992b8e571888e97df232c4094bed8b1216aa5f5c3670c1616ca5f4c1b5023d2f2e06e8bca97cf162432c85ac97cb16bc382847897c70d9c5944be186ce11f25efc1a917b52f761b1847c97b7016c0924bd98e322a6a5ebc14902e12f56301873497a7105c0bb4bd183da08ba5e7c30d069521f645587a187c61e8443e4bcd80fa0a125e5c18f02912f2646287ec978f184439a4bc58702171a5e1cac10fd12f063a986ff0b592efe36983b30d260e4c2f84bbd8c3210d41dc4bbb8b2a1ca41ce86210bd92ee6566834a976f16b437f874e976b06d4583874e90ef10c421d83e300da21dc48687ba975714445d54899924222625d9c0d909b605125d8c09506661f244778846975f03140514bad8706122a5d5c46109212ea62ca837d0c42171a5d3c6ad174b19ac3754ba38e2e1cca5d0c6ab0b36179a5cfc54508ca12c25cec5470ef52e6e33485970b85263e5cc898f13352e6639b86171309263e39b8b99131e1ccc2f987150e2e1c6438d89a11332264c357839d0bce16544cb861113092e6639b861b13092e5e22780a2972b1c5c39847978f2e21dc1f14b93921e1e625c8c2c908761b525c7c30909be1e0a5c6c7390e9d2e2e31d86bb055a0a9c18341c58e2217b20e0c1c1013207125c4c0ad01560d3a5c3c6310c6a16aa5c2c19309be155a3b8c45509411dbe3b886f70edd2e0e3a282f897031bf4381876c96ff186c39b4b7d922e2246485889096f71e2c5964b798e061d425bbc7fd01462dd609a833706111ff612387fc96e720ac1354b7186fa170a5b7c39d09752db609c8b1c96d716642e24b6990f20f8a3fec335060d1ec63d887fc96cf0c344fa4b65950e0c6c4ea47ab86a21ccc42886fb0f56223c23c4b638f0e2d862a487250efd2d7e124830a96bb149c22f848c96b714d43b64b5386120c2c0c58b5296b31c442464b578e361cca58acaf91221235658a88d496ab092413f4b53854a028a5a8c5950b852d3e0fa82e0969b07f434185c496971c6438d89b9073a26ca3fcc9150ff12d2632484e50eb12d1e2bd8585031a06fa5a2c40f081a1d625a1c7190e3625f41ce897696831abc3be4b3f873a1ca425b4b3d8e7219843a74b3b8e021d422f2c5e50f0520b6138882d0e9d2ce647e8918966f0df42e34b3586b60d741e64b33919e23f44494b31918a246a150c2a10316028a3ffc7b30ffd20b648c88fd10592cbe47b88cb922a232a58dc66104e22c6c2d94b2d8cfa1d6a3f1c46109191e963d287e296570f3c1e6840707211eb63d688be9653115423c4b278c121cc23f8c7dd121e1fc2592c851105324544144b019602223a568cad11195207e487881e96472b443fc4b218bee1cc250aca1500352c7e2fe8730948f252c52380a2963b118c0704b1b9056233648588cc93cb279449c801a8fb724343ed4b1995f222ea58bc19302892c5649088f496271a74588c695161f02541f187c5121e21e2586c363091d120638884810b8d2c2e28d848c9613149c3ae4b07959a0d42582c5611607215c461c8c51185244e2b089131603245445e4aff88be12da57ecacb11ed2ba657c88f4923f2ba448f48d99216236257dc4f7035e158257cc921123d2bde46c890b12492bd634d86cc95e714d42b04af1834e0d42577c45f09692bb6492890b11392bae324875a95d324844274ae78a3e143c1f84ae588be12c2571c9150fcd240e3858751120624844884ae18a061d4256fc9030e151ed604a805d0f8624343da4add81f60b8256dc07705091f3643487a9812a1ea43e64ad989fa158256bc67903fa171255ccab908ed22563d8889495ab0a1414081d904b52b3e0da8ace95a72b341a64ad1922a2142567c34d0ea22b364288acb922a244a564c4510b012b1e49088d4958b002c00a82029587076c2d04ac19216214a034c15d02b201a40958129157f001c04a8799121e1f1255ec15d02b201bc09587bf0f3b001c3cdc79d0f352aee47e88ce90b31ecc42c4ab990a22ade48a888e956b038c1704ab3800e0f8c3cd890910f52ac639f874e906b1f0c4868834955f06f40dd80a2955b076412a83ed87da006a27dc43109f61592555c4eb0a621582554c37d0915) (ReplayFast.packedGroup 6 0x6400b800f11c932e607b80f111d51dce25984b70ee61c442f34cb781ee05da65ac431161d32ce0038823048132c60bb817301e20522653c1b5194d32be00b8019115132b638884b0994f016c30c843517b60eec2398564956b079455a4bcf85722f3a5d3c1a909ee2e9c5fe4c678032005c4f24bbd80b62ef2611c52f0ac12f9e00c801711d52e9e21a8b698fd2309a518c2bd0da928b636a881511f128ae20e87cd0735289e0f78be694470b0436a4a1d943a261c18689889443171c2e2840f00c128761878319138528665e181248f87019c21b87c2942b07bc1174a138e461ad42f34a1189fa06bc0ac49f994fe18444da49c980ee09f24d4c7a9117126362c287770af925be6458016929704e41844949896612d439483a09287165c38949418afe15f4225878c925f104c20784909243242c1844305826a0cdc182491586720c1a487c58b15bd24362c68ade8bdf26dc32a89ba8bd717ac38685ee921705041f5490986b61242483c03500fd006e4ae801a91fb254c47e48fb92c623ea477c92b11dd23ae4b088ea91cb24f4472490592962852471c94f11c5236e4ac88da918b24bc46248b792ae22da45ac967116922b649988ac915324dc45448a7928a229a1f8c94907e122964a388a4909b00f4426435d809a0d721d1c42507450e7e212839e874310941d0439b883a0e6a1ccc41d07310e5e20e839687370d541cd439986aa0e621cbc355072d0fc64a183f0803300641f8400f801e0fc200bc01707e1006e513801a91fb287400d48fb945a006a477c96f003523ae515801a91cb27e400d48e39432006a46dca23003523164c6801a916f288400d48b59462006a456c9a9003522a64e4801a914f284400d48a59426006a426c94100350fae1f5801a86bb0d7400d435f86be006a1f2c3e500350d6e1ad801a86c30d8400d4313909a0c4a425c84d109521064268840904b21344124811909a20423fbc84d0fed1f0642687c08f7321343dc43e3916e0f8a04ac8b70129001e45b8006914322dc45a479f91de1e7a444c8ef11110b7648482dc901b242440647df92121f7a433c90910cd1f5648787d490ff243c5b44799921e1e6242fc90f10bd1ef648787bc8f4f24343d34873921a23aa40ec90d1039219648688ac90b7243443240d590b6035240dc85b103520be42d882e8e17242c38547cf92161f3a437c90b10dd201e48a88068faf24543eb47c7922a1f1a401c8c510051f2e46287ca8f8723143e14871918a228241cc8c510e51f4e47e87d2816b23f405a483791fa23ea419c8fd11b520c647e88708c73248431c44d59242135214dc92105351f4649087d08e17241c3854807920a1c2a31cc8e30c712016472863889ab229426a4803915213523ebc8a709a90f8e43f83e285bb20e416e47d5906e0b7214dc83105351f4e419829a83ab201c0ea47d1900607523e7c80503a903563eb80d48f971f5406a47c78fa6035205ac7cf01691f0e3e880b4812b1f2c04a47a78f8602523d1c7c70129001e3d180068f3f1e7c00343138f4e001a034c31300d1108e2118c6690ef106c43b4879884221e25c5c35918452cd630a8736885310a45c54b2b966a2caa3dac03f0f692b9e4d78ae68d7b1e145d346a988421aa2108c04304210836021820c841f010c1074441883611021bac35306e91a9e21086a68a87107c2a1453f883e14fa2a0c41f0a810dce1a9837280bb00fc02e439b808a0e6a1ccc04507310e5e0228396887f106c21f44438836110a21ec41b0879042e020810a8d7310a435e438d8672329a030c35b0719011e02380608227012408942178096085a2abc4290d71109e213855688d70d7c235438b86b60e2a1c7c35b071d1aee21486ba95870d8456145a186c216822aac4270aa91566213855887470d741d1439f86ba0e7a1d0c35d0741018e0238062988f0a9c6234c3b808e30ea5d9c16517652e162138b8499571a6c2c485d299531ca41ce85e68f931f2404a4b93800e2e4c3ee4ca78e4e1e0a652c70d0b911e663cc80069947184430b8a8c9943187c2f3483b924220ea150c0c50541327e2cc81e28bcb17941754c9d8c361cd264dc549089613042bd4adf92422b7a166c2cf059a028a64cc249060d325e1b18474992b092c0f1479b825e001c3cd87f290f30f8c3538879121e23b2649c30304f9324626b877e991f012402589670e4e0baa646c5490f052df65be8750803b00743ce493993d224e2645c24d060d3226356877c990f1c6458f4c858cf2172a641c63f060d3206307873498ff14f429d8b0e900311c423a44b9897202521d3c55f074e127a25cc7c3121a2002259c4b30e1e12e263ec7390ea131ee394839d09711f2647787c898f3104c2954c7789b60c22636c67f0de1319e6338c6c87230d6c1c84c758c461abc3794c738d5a19b43784c71873a12c2238c70508e216ba637c45508ed31b637986f5082618ec1f84bd98e2e2f62635c101094131a62068409078d2b9e4d48ae713093196632861b0c0626e2633c35b06ba0f1a632c9ab0c0a28ea631c9330c362512630c33d067e028a211c42908461bca62fc7510e0211d262ec4550945316e1f7852a98b310d436a4c578c2e1cc262ac5950bcd314e31285c298a31abc3bd4c4f8b2a30fa49cc9390145313637e87329897040429784b48d7b16542cb86bc9893)) (q (ReplayFast.packedGroup 6 0x6d45ed81250e6e1844112800106ea0c9442e885f069e219444288570a86110446185629a5b34b43d387c9110622cc22085430ac534ce1af83610e2534c66928d2f8c2e1cda15ac2b5052a0a6411485a90d99243644087970626217416c890d06e934b61598325069d22ae20d841f0ac50ff623b83fd08f114263d088ab0a1134ae1ab835308f134a60cf83270699000667287a70f9221743f083750002014408581209a4f0acc192834a9a4b283c3c28a089a4727846848a929a43067c0c1811e9a3f115c267847697272e4c0854d1d8f4e1f1442e879908b211dc23c83fd06e9346e210841f0ed10cc63a28539066134660f4858d08e22b7a197c745065e1a7c3b54d1798a616cc1b6887e80d301a44de4d13935e003c00c80171159337e1948cde80d301a45514ca7858a06d465383509a1f20341084d0b8d361c743b44cc5873a17c2629c64b0b1616b2595c45709ce11da588c6970c961b32198c3310ed920961bc8c528b6b040c08f40698eba282c4f9898114da01a454e878b0f0a2a1455281b501b6277415c830d1a16213c428885715f21fe44148ab71196230c67a8a790e5a16d23e5c033040516d63af878b150a296432486750cd619ec5478be703de16d42328271133a1c4c032858702ee16b465c85fb0b3a2a5a06dc67d0ebd01a64c089f314ae257c5368a29058a01a4547860d01b627741868d0b0cb207bc428885310aa215c41488cb102a20dc13882690b5a16cc11486d507f602a411b82350e0e1c142c483710422202c40787bd0f32025403680e50f95036e0348a8f058a26044f98a6d01b626741878d0f10492ba638f8a78904b0b1418781a706a2215c4618855106e214c3f4885111962adc3fc884f107603ac12e860d14b2295c4af8a290ebe192433986870d9a2f9c26685b5150a1e1c55283290e8a1a5c34f8ae90e26161c2d685ab03d207c41b68881104a0c4c12082db05f12ba62668a5712be28a4229846514f2049408f847900aa041c1b68b0e8b6b03ac27b8ce302b2158422981270a5e138a13cc5ad0452161c10285e881b701a4547860d058a1afc4f9875f0c9216d406d862704f116d6393872b154a2ba454b427980d227cc06d827885ab028404c82d484f32a3c54b85890c1a29b4162898112c2296452b895f14521d7c32486730d0e33145f380e3197203dc26681c7072209e40f885b5147e2ba45528787150a06d4595871303be2c441a7885110a6215446587e9106e16ac5f48ccb0d9a0db434e86951a252c462c48323064e0c94175810117d21f9c3f588cb106e16ac3668b9106da2c42595c46509c20e8c2628173165601dc0234ae986521a6c66f85bf95d21b322dac5890c1a016c1b385ab11a62344465881b107223dc11683b70b9e1b3213cca970b12183416289610b5a234c4658859103623dc664822f0daa1b3451f804f08561a4c34d83cb154a0e8c3c3854f150a1e0c0da8323069d036e52c875f0ce61a1c6628be705be32e42ce821303c61c4c13c84e102e501a6162898113e629b468489dd061a342c03481e501b60b1468782e101c634543af85f310aa20dc42987e9058a26044b08a590c921a042da85bf0daa1c4c5f3842b08ca137468b8621152e0e8c66c8aa50f0e2a1426281b50792013c0924d17930229b451f84c7194e15f45424d158cde1d7a06dca6d130201a40f681e703ca0b141868d0f1a16215441b88530fd221444148a5914ae257c51482e101c6036c54b860119b22a943c3875f150a1924340866f17222fa436a86cd17ce10c434e8695099a344e44087a902060c4a06dc2e112c229642ca85c70b8a103c01b86490cde1c4c5f380db09c20d6c07f8173042601940f18d11846209b2034c2c5061a01a4687c7270e562a9466c8a9680d31d7c1628d0b10a620543f4885110521fe41868a5914ae257c51486490d0219bc138826917ce08dc11a82391a1e1c4c2ca85990b762a5c170860119b2038c65c822f154a267402a8787034e2a1427b80689a1f13340328a5712be28a423284e114f205cc4ce81a701d63304035811f1a1b220408387a89a170c345e78351065206d4552878715093426341875e9a0f0ca45fa4d05840a040417547cb8256040c3e54cbb90c21efa4ffc9ff1975340e33a875899cb010401f8120896f339425b4d0187261a4c2f34cff909e2be43b74cfd86560cb43d14cf988821e5c4414bfd81d613dc67c8bfc99f7232c4364cf98fce2adc5f04cf78d360e54390845510ea228c46f83b9076e127c25185d1085e0da429d8105171533d63a2832916b533ce0f785ac99e318ec2ab4cef81ae044a676c2c5036a329c1a74ceb91861582674cab719c5339e44c87e4965f2cbc3664ce58222109c25848ff918623fa671c0eb09ee11da670ca7303de274a66fc74519a9329e42b88c310a621bc3f48ca68d77179c2f682ab0d752bb63b48aed093d336e41b8cda99bb139c279888099b71a4c3664cd98e8a0ca466bc34b123e33525adc71f16b5335638e869b0ed5334e3d188670731334643788f8999f076c3894c67801e319a5f3c00f17cd33362998539161d332e02a81b30249332602d8619045d331e39485f30c32179c1ce8a3e998b1a1c3398a59169e05dc0b8807b17ce04ec4754cc380a208aa660c2bb00ce09c265fc9cf13b619ec657c00f195d32f622c84769977) (ReplayFast.packedGroup 6 0x1ccc2e186fb192d02de03487370c22185c30d86050f1a17cc05b873291cf2e8c43e46678e7e13d43a88c4d1222247448b891b107621643d98891118636243998d8b0df6338c6108475131e038c07380ed07fe05c41ba812710c6218417f82fb11ce18cc14886671b8e08dc49d83129b671e343b1887d16ae36ca4b2c6110c36181430b8dc30e7e17cc3a78911123a245c41d885911221ccc37e86fb0e2e02dc6c48c1d01c603ac07380ed131e05c409382ff05f60a446e689e112ca283c52f82371a7234a455f4dcd8e7e1d3c48b87330e361bec48d88c3112224743d988590c2e181430d85f30f1237246d98d8b1adf371c4fd8a071ade28026e3cd391a5206d46e38d25181137263088a0513ae27e44a0c2b9176902de38d87170e2a1d2428184f5131e21f46d9878f17b2290c53e844b09820e744a08b9f078e0f3c2a58cb1070202dc0234db38f12366e5388a37150235be1ce8c4e8f1b1d244ae8a550f261e345468a3d152a1ccc38d8db314ee08542a484c1073a15f4259844d1b352656308861b0c0a185c6e1873f0be635bc6dc87510e9e13d43248dc1132a37346e48ba3152537360fe8c0115ae32142ca8599006e372e4cc80f111b537262f98a39151627e422586af0dd5265612e8995174621f454d8dc58b2a2b5a4cac7630f12265443e4dc1951a28f46e08a949adf184430d86050c2e370c2f9891d122e246c42c889111861ccc37d87170e3637145028a4d151a293c4ab895515162a4c5398d391a4e34a435787a71106371c4fc87891add371e0da84f50aca11d41fa84409b8b07f460080e308f20d8c64285c70b2a2a526e1c311062a28144fd8a071412271433c8dc183fa360a6dfc07702ed05e60bc81830ac135ce6b98798900f0b642c688069b7b0b6c22c88069b770a5c14782289b731cfc18b8ae09b6f0a3c43c4db5889631d26d9ca3d14ee2eec54a41f38f2a07ca6d8c6ad0ef536be07880f7114936b643d858d0f39262e496898b161d36ae3578d6e9aff15246bf4da98572369e0da83509b4b0acc195834a903f207c3e24da38c463686395859d042617a26cfc05b06e936764658ab706e207c45f24d9b8222028a6ccc6b50f05357e6af82f891d3199c1f188e89b2f1a8c3b54d9592b628945874d39858606c41a84995932a275469c8a8305c2364407b85990b9217143748625179a018243eca8d14fe1e24549450790fa141a6c9c17d05f536464ca80f101ee23f26c7c55b0f25363627f865b0e99362e20d841f0abd36261ab835308e9361e441843e9a8f16346a34d858c921d2c5ee85c89b07165431085c499cb33946958b0e9b03273449a89c7161d35ee5268a1f12aa2c3a034c06900021cdc4df8d7b0eb935fe260857e9af726fc6bd8785174627026bec2c1134535ee4df89bb0c1226dc2fe89b9174616544e087231a2a1d7c3408d130e661c6c4d98bd188ca1c4a02bc05702492dbe3948b6e901301445e841f3901207ca6bccd17024535de2cc85c89aeb18940304d7383ce08dc1348267080a01b26b8c2d915bd35be2a48ac918c21e026b5c05103e208ba000c069000235ac3088a910c0a2a642ca8617153e186c52085f31ade2e8c5534d6f987e0e746b6cb5714f535ae39b80689ad308bc0e4822c9acf18dc1204d6580aa358e108822c9a2f3414116465798a6345c32b887e8c97195c32585a911020c4c6b0c45901ce11e26afc2db0f393576604843e94bb297400c800f002e23ea000c06900021cdc308861714ce29ac33a875e9ab706d41a64d599a5e29aa6abc7270ef90006000875c9aab0d8c2e44d53857608ba6a8c4450b01353e02a81a50249353633e86871a97295400c800f002e006a17bc67d05ed352638d877099d3112c2c046998e66214437d8ce8800301a400086989a8f07a42d64d4581e203dc4f2469997461a62619c3231865350e3ce8cfc9a8301540d881248d3327dc3c28d2f13e1000603480010d3134fe0d685648d332e8c34c4d3d861e06bc1a64d3b9a3e11dc284c3fd0a111a664c187851a5e25fa0d0c7990f3a1f1434c887a800301a400081a1174634d269cc9d503fa29fa69bc329179d06865d181a09a63139c2b04d25808200fc09141a19a6203ac07181b51a5e303469b81a1057234920d0c35110a220a44c781770ebe0b84032864903ca09c40d04d37861a34960d082e09a4711042b241a18ebe0684691878513b506860fe827b02ee265a000c0691746000469a81b319962f2442b87370c22185c69282c3034100060008d359a5e21ce4328aa10f162a22432c7870f0a2a0a42fc41b08421b4a0eac3f707ea11f2000c001112e21643d987370c22185c69281b5024a08940d0c351061a217a000c8651a562cac39986fd0dee1be437d871908f20ff40008d31034221941938d2f03aa01441b881251792215c5e7885f8ebe348c3c289db05ef1a0c54641d583420c9c697808f01161cdc5bf861106ea1d7c42e885f0c9221cc3cb88850d5211040ea87e50fce2f243f4863910ae22fc11f834d0ac61e5417b81830f8d07560d0808b17d2049469081030446087c2b18795118608fc0ea4d2d90c20dd2432ca5f0f0a34bc52940018e661bec1fe84790e362cac69881b51a5e2194000805106d204945e487e910ae22fc696486592ca1e144ad4001836a00045e487e910ae22fc5bf8d2c8003))) (q (q (ReplayFast.packedGroup 6 0x1dca72bc1b51cab13d42b04e53836a2d6c09187b312512c663b68b190ac12c2e07d8b0a8b7f16fc3b54e518242393e07380ed0f3139362768b0e99a31b5466883ba9c97038c08e4e4999aa1a6c2df4e479596204a722c4e91c871cf43a84e418ea21d3c20184e910f538fe16181b706a138f629b8531161d38ee15587809c730cac1968b0e9c6f041c2504e358c9a1cec3a74e338d3e1a5c587491392261d42718caf9188138be3288b0e95b30d345e18122835306a456c489b913622f25e4c4e501c62f22716c1e51be938a602c84391c5233443694e2b8d360cac1058cd515ee175a714c5ff072a0ee2608c5f50e3a1a6c6084cab8bea32aa609c71f0d36304a713c0fb0919389618d834a9bf71cac10982ea894b37ec2524e23886a158a710ccd50dfe174270fc7a70f7601b2580cb0108e938563a08e149c3b115424f4e1b958e21aa70cc32b056e0d3a70bc45f091538563a18b0e9c27166c3894e118a22123265ac43b1969383e38285b09c1b356c427889915f212843808b5a906317e42c488309c170e542e84e09886a18643694e078cb21b32702c18d0aa9227e288875c91372adc23b4833836a0d3a418c89b113e232c41888330b5e0edc10d85d490e3174446e88d910e2249424f87011b91380e22a8477093e2adc44d4e0191a6206c6644ae3834e11dc571811e9bd7016c6f54dff836a0b1402d84350c3204943f587e9106e214c45f86d3069e1d9c2b14ce78942339c08f4dfd88be1c4a6fdc87111b937e642983489bef20c44604df5858a33226f9c1f703fe0fb2602cc0506a137c624885c10ebd0096012806e9bdf068c1a64ded906e2152154c2a905561df2599c3670c262f8459985b29bd71fa40924c25854630926f4c94b193223ea612c1dd04a90ece1b385890e420e546128b29111a224c56388310ba21b0c1d946cf887e1b3a625c15902ba05fc03787bd0f891f362e985d104161f325e4cbc91186047c62585609bcf1bec67147cd8f9a0e5a6f2cbfd1521378e15585569bc3122c6efc48d1bbb00dc1c740e980a203a40924ddb88b611745594abf820e041455f4c6d859e11246364dd986fa37542e34dd78a922b92644c78906721c9c6444dd58e22123a67dcb070ea902ee05d8cb0932b10d402d8655132a0d9c37f85ab19f60eea6e9cb8d15fa1b326e8c7e9117d373e41b86d49b9b181c1ca8721076e0ee41b1842b0b861bac2c386930ba1372e6e18661157624643a74dc98e3e14d43b44dc78e9e2bf436549378caa24da680c71f11322be424f8d010ed136ce0f282269a3313d43a88917119a224448883670c262f846d98d6f08ea197c32887090df6116423888811a3207c41894dc38cc233ca6dac47915c60482642c1fd190936ce1b386131b5716ac38284749b2b166456b4d8b85f60344319c2f905f618cc09787f7110135ce07581a717b535be22b84ed053e1d4264bc65d057a3062626c99901ee372a61fc10f08ce2cfa5a1c0f105c10b4627a82d10e992c4e20d841d10be33441dc4af1858a2bc20cdc12903360562567c6d50d9a10ec2188b12932b1954306805b06ce13d421a874d077625964378916927713d456749378e7e0c441628bb4816f1cdc2f986110c36181430b80b713da27bc4f889e7126e2e8c4fb49378b2a30fc1ce8b5713d5239e23487128f1b1c5438b871b17b2259c5308a4314fa165422584c117760e7410985e7079e2e7c1e386ab005e0d6c1bc80168ccf2e8c54d42d1922e224423e40b78e6e185c302861b0c2217cc05b8a6714d629a42ca8a35174629bc3998c3f0e360e74531429f922e224423a40b78e6e185c302861b0c2217cc05b897b12e225f44bf8595053e2e8c4c1429f987e2d0c39940b780d21cdc308861b0c0a185c6e1873f0be6265405b878d05a21d445d18911123a245c48d883b10b21ecc44888c30e661bf437d871b08ee038c075898f02e2049c17f82fb05220a7c5078a5f1b8e325a14fc73f0c22186c30286171b861d44488883b122e1ccc37e88910df611dc07180eb131e05c409382fb064605dc032871b123a20bc2f9878d0cce239c49b8d9b05c2079449d82710c920a7c5b08a7492770abc15c89fb1b6a281a333c73f0ea2244441d89170e661bf444886fb08ee038c075898f02e2049c17d82ff05221c6c48d88c3123a1ecc42c86170c0a186c30885f30ab6199c6c58d6f1b910b462f986110c36181430b878d09ea24ec32487330e2e1c6c4738c971b360a7c4b28c64853f1c8c2ca86af0bd21bac3768451053e0b4249dc6110c36181430b8dc30e7e1d3c48e88590e661c5438b871b192e31344fd8a031276280264bca89148629f422584c10b0931363028937179e0c8c5a08c651502259653a893b8a9233a249bc937139e27544ec8dab13a5239e38d8717149e255c54589f9152636ac539478d9b861cfc4ad8a2514a628244ed8a8d147a0ae43c68751123a245c42c882f112234e46938d2906a21ccc3d387c5034e1bec3dd847701ce03b46b9478d952a2e8c55087230b2a257428184ed09fe266c3c686491b06170c10081f906b603c40b880df0e251e365d18a5312b61cfc3a78911123a216469c8d271a521ccc04a8d950df223c411c86a90c7102de0348737132a184430d86050c2e370c39f85f30f1a259432486671b66239c05b87511746245c54d88910b2a) (ReplayFast.packedGroup 6 0x14a428a80189dff0c6c7128acd16790c16785830496bf26ec6518a9c860b004c1248eff1e1e0c147818b5f0646326278ace6915393c4e0c0811e9e2327045ca89bc965f2cbc74b4f03859a19fc1404b5f9dfe092448a8b2716be3c0c77b81f504fa0a0c15786491e222a545508a9d0e3a1cc2788cf131e222a92789c7391c922a5c788cbd90e613c3e5af8019193209242cf81f505c6078a77ac60d03e20dc477a4f0d956e232c73f4f0b8492167410981f503c53c1e31d87130be20e742354b27964e2d7c7838efd15450efe1df85f0964f2d7c5938f071dfa34ec54f4f0784923bfc7834b27849224545934f099a1e33f2593c1f5164d361e3cb8d86964f2d7c1248eff1e060a0c77e8a91154e1c5c5934f0783ea0a0a782ca8f153a19545514f0383ee3be41414f018e722d6a77cc6711df13bfe009807716ed3bf6343867300313bee0fa8adc9df31a1400c4ef79dee3be4545860115193be62fd860d15293bde4db89bb0bea26e277ac6550b653bce3ad84130eb93bc637b874e9ddf2a9454287891539316e1f48c5a96bf04f45af4d9d81da367265ec0e719793bb6083810503412cbe34d8b2e9dd714843ae4ee980fa0a02773c1fd15b93b96129830a9dc70d9c73f4173827a05ca770c66103de20b276fc1f905c13b763b682990ed13b6e0d9805502453a0e55b8acb1d0535d62e485c5081a35d276cc6690b893b5e09e83089d6719ac3ad4cc58d26331273dc0cf021538f63e487e1021538c66ad8e31109d01d65e6844900e9297639c8e81171a1d4432f84e9161d12e633b866914b906e625c81b8931b146c261898c9bf320546fc4bef83ea07ec47d4beb97de2faa714c48d1d663ac250ac6131429383644b88d308f22ad42d74d3b8cfe19b452e4d2b849a19b435586469a3b04f42714cf79baa170a571c5110eb126562ff8cf68ee334ac69d469181d62b8a344c2c71c51157e38f8e0c874f182c4ca42a580220a921ccc04b009a17aa058c4f50e721d444888af91b92226422a871f0a6a127c48b889108ea246c46183a716b60a643b88181084201042b0855f01621e8c433839907ea1e9c441869b08810b5e34483e90d210b4e169809b05ad24361a9890c959f34ac68e485f90be2b3a69dc41f1a75068621081a09c6722ac73d4e2b8e3a38aa714c6191c51383629a8e0c856b183415a436b86a60daa6edc4211c6532d620d8cb4999b107c71e4abf80822afa63fc41f18fd262e20f8ccc81af1c4406b479586a61e523b9c7230ee50d5e1ab8dda876717fc1d947c39322262a25bc72d096d06b60d687c2998f185c6634ec385b23b5a61bc317186d304e2fa8c129adf1cf46b74a11863a28425f6c5f917d939b63928e6c97ff16545ff48258cee2092515c045145532fe6578cbe9ce71cb476149ed8c4627b26a6c6751ce532be3398d4c9427166c50949cf939e32ba5f3ca5917cd241e2088906874701341d143a1809a0e8276bc73f046e0c02490ca61001e248276ac1dd042d3b4e30082c504512b8e2818ae286d30da41894b0d81c62c32768c24d06153b3e1be848e9d9b19cc3ad4ecb919e1d4a764cbc3023d3b1e10182e09243298400c8017116912be429834e84e729b422f8a7880eb01d40058039005a09cc13b8309019610640b08144895312bc25483c8854b050400a800b07de2484152830a878312ec1e084b4873f01341cf40d78916123401b80d706c13b1656587549d87119c08784ba811f023c1204ec1827205d259cc5f90b122ce275fce811c810dae1b2836b15653af64cb80f71d393aee19c877c9d7311ac3894dab8ea6245c44888cd1b553ade28784e29d6b1df43bd81970aa9317e55b8acb18bd3ace2928513001d3ac6247848d081a0e3a46ac8d50d993abe03b81729d5b19745c64e9381ba3a4a755c65509ea1b3457e874c9d531c7419586a50ed5226e0d784f71135398639c86551cc13a9e32a8dd29d4b311c3c14ea381d6140c5be4ea18b8e038c74fc36316513a7645b80f1132d3a6618d8b3c8723103c1c84c218caa308474c4e9b891a122c07a835a854b0a9412a4c6b8a5e31aa74cc6551d2f16242fa85ac9137226c2b04e95836a2f6a749c18f02253a462f483c10be108f643d823d0f453a3e2a3877e9d1b13d43a84e8b805e0e42744c4fd12252f9639c8c3495db2adc4658be490e30e5438f853510e21bfc3828aec9bc3117c25e85191bc13a1e52c866f0d022f9a5d7c187175d3a1652c867b0cd62f9a5e8c72517a13a0e60f874c9d031cec328874e9cff11e438285aa9cfb13ac29985609b5b162c6d64e4389e2390a3cac79510ba0dca73dc28d0aca158405981850f4539e639b89f29cef20343d14e758e4a12c25a0c7850e462d02739c61f16a1371630f8dc49ce314a433d875e93db1aac2cd8ca893cf27cc73787190e361c5c4f789eb13ee319c4f886af13ce16544f649e78be627cc65489e698cf39c44f949ed93da18444d249e993d21454633485b90b6220a738c6171349279e4f3861b134939be39989f2972f31d47358b9698cf14a46334c4f8c3e313a736c5490f121dea735c6af0e461dec0cb877c9cd31c64733c6050e6104de09b84e29ccb2c543b54e638e76194c3a74e618bea3922610c8cf17192cee5658ab709ea2cec6104e5f8d422c3a72ec91f1ab5396e45785409cb320dc3f54773873a)) (q (ReplayFast.packedGroup 6 0x23aa80ac1f120293f261708fc9206307e410088eaa05f07ec170502d9a5e2a7a815c0af0ac940a616181ab069d409e31085951699409615c83190695408e18e8ad318f900d601a838e8e971d2c23a50218e7236346ed501f98ca2a5c3038a3ea03b0ae47124fef827a3fba80dc66b1a25229e3398017001e229a80cc693202f08142f5501586e216ba7dbc07b02ee05bc01d84db1f6d404e10081f911593f262338fc8a0230ae460089dca01f3ac401c848ea01b21b41db500b8eba1d6c6418f8c894b2ce41ca84a4a0130b1466c4fe589c211aa7f1cda51fc60d347f28350a00f0fdc5558b0ea00b16242fd8dc2a0070df431283c6a0030c744ce4fe986323fa2698c5331a6120f60eb8d328e171c2c41e4fff8cfa0a1270dce1b076d3ff60e485d49ff70e541db490986be24227fcc76b1d521a844c5483186ce20c27fbc6791feb0b341424ed585463b527f9c3450ac106e63af875d0cea1e42055c0ab03713fc67f581dd85d607741834fef8a2a05c27f6cf47032205ba7f5c2eb060e0a8c10b4e89835e0c747444fe985720d427f3c83b15be0bec17f858b064a207e40f82409fcb0b0c67e4fe3833a06ac3d14fe18ac20fdc273887e856b0ad45d84cd3883a334a7efc7a319fa0acc1a74fdd881a3f6a5f0c75d0ebe19f43c8480186ce232c55b880117c1068e0d185609fb7353433a806100722ffa7ecc8cf0b653f5e43c8da5158236ea76ecedd10f21da269ecd3d123e33d27eac72b042a0cd41754fd388ca3f46742875e9b27119c08780e1170a39ca6c5cd931b153f3e0da86f709ea24ec3b28912870b119c087838501c1309e448842b184d17b62ce85ec9f9b00b401c83ca96bb03ec5ae4fcb81ea03f46994ae995d22a927e4c13901c13f1e01b85c69f8b01e40bb4fc38d6e0cf43c14fc1806e17227dfc59d0be13ef627285609877010c61d4fbb8ce217227dcc54f0f053ede206852a83ff0e240ff85c89f6b096c1404fb393ba19fc3368be69f6319dc3348be69f5f1a143388be69f5b3a1c6c14fab8d6a003a7d4c00f002e006445b4f4f930a3d3c4d14e8d8dee3a32094c6f70dfa0bec17c812b025a04a43ce823c8ddb1bac06486ec9f4f145c5f345ed842617b27d2c94307053e8e3178ccc9f432c0c1a84f9f8aaa1e0a7cec6491ef538261628e089f3714544904c33869630cc1134f998f5e08b27a4c75d1de61d6c4d08f4913c13e5e14f8c7c997732ec1b94f959d1e2f9a7c9c6b50b3617c27c8c67317cd3e3e5ec8aa48fe305f43f84f8d8a2a14a45f34f8b8cde172253acf8b0e321c6c53a4f8b94f21c8454b43bd891a0ef42484f898f0a1d727c2cf85151a183c51e4f8786720baa7c2c6150c1228e27c1c17102ea062405c81c29f03119c3894f7f897a0e0c70b4f7d88ca138a7bdc36316a13db628e8f6c9ef3003c00b801911c53dde00b800f003223f27bac61b0c2228e21c1c38907063dce1f88f71802e00641ad4f6f8a463db634087589ed7166438940f98a4a03e27b4c75d1de614445f34e6d8d5e39b27b0c44b1ec1298e5318a689ecf1e1c3c48a9e9ecb31cc5f34f638a3a14345f34f618d5e188c3754d9b8c2e366c5414a6b844a0d42531ca6314d63d7e1ce8c4e9ebb0dfc2494f5b8c36185c51e4f598f0a340a7abca930f1a2a827aacc610efe1df42a98f538d66028a7a8ca890a4226827a7c5150ce6344a7a6ce9306113cee1608da69a1f343c3df4485890a172c2e181db0b2e005c1f8800f1a6530d637b8c349e07117c79d4425884a3c0a182c425060938a62128e289dfb109477e4ef9884a3be2593c425164d2ebe2128bae972f10945cb400f884a003a00bc425002d25be212896e8033109400c42a1884a0a82630c42518c10b3621282cc96a710945a94b77884a2dda051c42501452abe2128aae9e9716542e243878d0a0e1a7a4c5150ce624827a3c16f02ee136c0a44385970a12d207cc0f9070a124a1c3c3870b953d162128c77002e003c1f88d329e8716543894f419e62277279fc48b006e12326eec5110a462f9a5a2c48b091a2d146ee4f3d8caa371a35dc5951a2a1aea634c9ed0c460e745728c6909ae2f9a695c59b1a553cee25f8aa89e73143c79bc4651a393cce37c8f329e6b18342d64f338cb218346794f318eba14742868ecd17cd1fc6068812f0fe2042a797c0bf008d2eee311844b078d1d865dd82e718f512de54b8a7904e629b451f84b70e25109e3c88760832f0fbc5c28427032e0c22796ca9714f228fc5dd8a8e9e570df42494f2994da26742938aa287ef15841fb85629e4f1f7c08540db9546277406d8a9c9e37119c78d44b78b3a1c441ce84bf167e2b9425b804909ae035a3dac0230f693c964068cfc9a7f10ec69f4aeb80720e3a4d7caeb0d99109621289ae9ba70b0432e8dd29e470e5424f4f218cb61d523ecc0f700f605d23cfc65b0a0a1d52077c79f0fb203ba78fc3f7161d39de18e8af082a71394617414f82a6053c2b04c3b9cee084252ccc3b0791109652c8d2f08493c760fc820108c60d7a57ac5f315e923fe36a88ff1c4529562c687d0949f0c6c6e5442594aa29644d787330e6e10943088a4e995b32b42f84f1b8272252c17280e09e3300c414242e985d217c278bc5f30e612986171878294a3085c1754425884a1c5c38c8a61189e2942787cacd17193c2e38c87309e07) (ReplayFast.packedGroup 6 0x4c446388bd0f662adc465812508fa2e241b18c1f16321dac29c828f0596016c11284d9147e0db4547862519091366299876b0d7e257c5148ff9152e36dc6e286310c6a16b45474131933a341c0da834f09ee03ac4af8a571a622bec81c81a30aca06dc2978a7910020fcc21683fb03aa14b451f888d112e136456387b30ffe047c0ab810101a204c45b787f30fea2a5c43387c91d520e5c147828b0dfe1762400c1b509ee159421581b703462bec698834f13ba19f435f895f1452295c6cb89bd055e257c5148a5705662ff470a9069151d09ae1d78d96838b418c0e287911746295c514895f153a11bc4ee82c1029606d41a7826b08e313943ae426b836a215c46184311a62214455b8829109e2be416081a30aca10ec82090550e021d0465e875b08ee220432480ed0f820c4c036823304d511be3ae8ecd1f190f7e79b8fd0838b07141eacba31379071683181b5038a22ec46388bd15f2216455b88cb1ab60d3c5d182b905660b0c4ee83d507be13945f043df93ba19f48259063036a419c35f814b0e920f7c1ec846f0a721f2404a8c9d107e23c4547832106da1d1423e84750ed611c42fd86a688df0fcc4b0876d0e8a2c043af89f306c60db47c685151da22a3c6f98f8a87bf277433e8a292096052c3a483df1632262c3af862f1f190f7e3a287410e860c84420888087ab418c0da81c5118e21641a782c305660ae45d18d5b11762be4825881b0f6622f40a583a500b63a54265812301c60404170901116422a3c1ef86131001071683181b520ce22ac69883d5109e2144429885910762be446587e9102a2e8c514846f038a139427981b9151e3f4c66580ed01ce11cc6d68c2f0b613f4e51486bf1fc214bc29a8a791fa61d7c5f08e8513ba3cdc27189f3024e1d1418682fd0ed608e4149898a9fc322ac2b1876d08821d047f08884838b418c1ea8859109e2be442987e9102a2e8c2378a29036a34c445590670d7e068c2b281c505720b0c64e8d97206a2a3a0e2d06307aa214c5d181b50ac214d453c852f0aca068c42c884f15f21fa440a846f147e28a469888ab20ce1afc8068a8f206a365c02a8edb045e089c08085f30bf6081454b8729073a07145b7503587ea0fe4707500da0c60f544298ba3036a158429a8a790aca068c42c884f15f21fa440a846f1452214455b88291a6222ac83386bf0b4632748068d971996015476d80ed01ce089c1028f2d04122e4a806c3fb07f2075413880e3061a0b844f981f904023c6c4754d9788822214441887f0f4e1d046cb4c9d947e18944ee81b915ae165c7c6446f836a0e9402d8e950996048c071810105c22c842b0876d09ca11bc23986ff03722a3c3098e0c96430e944b0852f0a6a29e425989490742119c73890351fb627745478a1f857228521ead063036a0d3c15c83d509ca2e8c4e3cbe113b90f7e3a483df0eda1d1419043df80b606d4833883f10821f241ef876d12521ecc74a81231746038c08389dd14f210ce170838520690f7e272874117c2271c66e43d5836a0d3c16182b30572356c69888ab20ce1afc0a58749034615842b287a30f921e9c3e285350856219c41f888306421d141ef8441072e0f541ec83f507f2287c59084330ed624945d18e0f151d2c863998a8f0bf616242d988c911a22b1c44a85d508fa08247274a1f855e19d450f86250dde1a4c3b58923156e41ac23e4a1f8e6628fa1efc745036a419c1a782c305661e8c3ef842b0a6a016c216906d07be24a43d981250246039c08543df8e8a419c16182b3012a23c435f876b193a0f7c5148a1f16421a9a64ec7450ed61a4c216805b20ce0b0c159842b0a6a0ae41578ff91456327433e86ef0be61ccc54783671002403264ecc9d13b941b60da834f05860abc33a9069036a24a43d9812520d72e8c0719010a0d3419c3b586930dde187c5d18a291ff22a5a833c73312bd3cde28a8f36a0cb03ac3f387e90ff22adc429815d08fa0d441a68da51a7200a420082b918953f562358e931c2637ec7ea8254a0c71ccc4c043858e5a0e12830c0331f9a05d40bb844f030e070a82fc6810ebd417623e8565024a02bc0ea83af088201743dc888aa0ab1dac82a876c959f140c8114005959e0014085853516520fdc1ba505b88921bba7eec051024935366818fdd1a9920d63ae8ef310694166339824d04fd05ce28a8172906b31dc29642cb906a0b2a82bc69f0fa510c627984310ac9415629c8ddaa0a714a4593c6870ebd109e463856480eb25845bb8b750e922c9c4a58c8b06120c1c475813d001e1a1c21382cd00e91ede3cc87b700b9414629c8b809fe71d0c2998ff30ed93c761be8ba91e3a123a827c37b0075388634d8ac715f238827c5c5971f1538462308e109bbf377c70b504d922e383e46688911c1e11d2511c60b0cb210d451141a38a72068a0dbc1b7069e02cc2b2504b8842107c3b75049835e0c641a65047919616ba0c8c30703220c2a822c1af063a0d32219ccb50d4e21e447984330f51410e0d784fd2045270e4ef831113850e061c085caa083376c70a876aa07f1dbc3b687431bb52c0658c85610e022c020c8c191028933fe162869b19fe0d3a768c1391da2005a81ec5650152055a81dc46502892d560fa8b54a07314d457d50379d0a1e42040c099010140ce188831b13e627741708305206540d65a7903383f6)))) (q (q (q (ReplayFast.packedGroup 6 0x356c41987e50fce1fa413082c515f22adc45f904b1fe6307c23e85650ac22e8c1a981d51b2e277454e8ff906ce2a5c6e28a8e82db05b428a84251dfa092c14141a38346267a0abc3291cde1fd43b1800501620c8c195832d20c6419c0f2880105c21ccc0ab84e509ee06e447d81ef151d055e0f282e101c60c2409381b502ae277415c81ef075e2a3c4ce81650371055e170830901b2049c236825d17c232641688c7711d614b401883f308263bcc26d82850d7e1ba41c380e314ae23ec5478bfd02ad02c6002892701621fd439c893b208606d427a81e505c2038c47481250fce210455b8e831b0a1ccc2cc892399722672058c00503ca249c058831b063a0ca449182e081630cb41958ba314ae26f40da84f5016231f448e891710b21ecc4488d391b4e32f41108997907e048a493cba31301248e39989f311f72774168899c91d312bc11080af1065210627a87e7156e3a0c23e87330b522a3a002c76308da001241fc0411c791ae64cb89d7060a3a7213fc1fd0cf22b5c377827f048e1ae23c7c30518022b5c07b80f106c114e60768fdc8643119c08784b485a30c1465c41a381ee23ea03acb150e99001603a81a320c600143fa81b505720b4427a831b160e31f2002c7f5036a419c195832d0a7203ac400831d17ca2e8c59d891714ae28a442887e7117a22447f18e3f15e203a46b98be910c21f7c19080048a7306d4833832b065a0ca440084f50e66295c514899d13ba27cc1828cb918022a3c29c8c7d123a246c42c88c31b4e38fc16283208a730ca44f9899d060a32e4191894b20650c863d4888b09ea1ce4698856506422c3c220865106ce41343a643218cbe40d4621428f89ea1ce432a860d0e9a3aac48d87671186395a0d1c0750f1e418c0d1828f05a32e8c551428f8e720c6c49d41a3836a1fd40d184f7204620020d1c28f036a419c0d1884f10a2214c42b8af9156e2b2c40a88c320962e8c6988a2915462a7439c84f50ed61d3465e85650d2618c4324842b07f21bc437583e3110223a415785f311e235ac6dd82290d4e082418941a383461ccc4ce41a3851e356c0d18801062239ba0d1c83305660b0c0da906705a2248c4938acb118622ac6988ba3108228a44ee8aa3060a13d465c874d0346159480883f91c5e2a3a168c2ed10660acc1618d5b20ce412c420876d0a721f2441f832105a21ccc51445338e662a72168c1b520ce20cc15982c320961db429c87c90fc21f143b58b5b0e6627745808305197240445478b2109ea1db429c853320960b447418b3306da22f46cb8564960313d429c82b3058606d407180e71c9e042c8088a8f16022c86318865f13152c063a6891d122e1ecc4668123044a351a420c73910031ccc551428f851e1fd639989bc851f06d48338d2f058a28a455188330e7213d4427885116320a3c57c8acb0a66363482a47f3846209a23ebc52920bd1ed6764834e80eb01d42eccba3150914262848c1e815f215c46181b5027a02ba26dcc77176614b416a84130509136607884d8895f06d466582c30fd212ba26cc0f70035109e4c289a3060a03c407b88ac853b214c42b87e9118640ac092428f859210ec5fd834e827b14e40d18b19117a2adc60f41318c8a3092057c5651a62213c428885315f22adc3f48d252096049423e8c1f03aa0d4c0984075815e0ca4191807509ca13dc39989f3133a0c24805875f027a40da0e2c01f1c3d01d603a9063036a419c057832b065a0ca4191873313e60c2409389bd05720714052828f133a03ac1d7428f860e25848058b75027a1e440518e7104a22f9a0e2c30704620c240938a2914ae06d414e83af133a402c4a5813d0f2239c47428be70ebe18bc1298165038a23ac1708201051e2a3a1d7c31906a22c8c0ac429d94ae1f1418382310612049c51480e301d6393c170899d038e402c4a5813d0f2223ac738820117ce2a3c31781c5051f0a3c1b686630aca383c45f428fa06a0fec1fc8b72838b262c5878e150ac2115c3eb88bc836f0a743774075815e0ca419181b709ca13dc39989f313ba01d44ce41b7a0c606d483380af06560cb419483230e66295c4f989dd19160c245f0812709b63e34296899d07e63bcc07587910d7e26f40db815782ae353c3f387e90ff222fc81e41578f521e9c44587bb0882055c21341b781d6295c0da8e95036e0d0c83241578f661ffc074806f02ad06de1d280eb00b63a545fe87eb151e1ebc6e2901f045d02be0e28ba3133a13dc83180eb12be28a452b81b5015e0c64824884f10a2214c42b8af90ff22adc3f488c302ba11f460f81251a62068c2b2840100ce04c61d790551b2d02be0e28ba3133a13dc83180eb14ae06d40988a9d015e24a4491892710b21ecc55b88c3069e3864092847d034606dc5fb82c50f6902be5d18131153a07144ce84f720c603ac4af8a29036a0a3c428885310ae2adc3f488c3183e049469881a30aca10c43b580af1bb50a3e0da834f04d70b144de4131838a2e8c4ce84f720c603ac4af8a57036a1afc09889291246249c42c87b3156e230c1a7812508fa068c2b281b7004607541d7844120ba220c15987a682631afc0e28ba3133a13dc83180eb12be28a452b81b5026221444298857156e1fa4461847d024a34c40d18565015e075413541318d7e2e8c4ee81c5133a13dc83180eb12be295c0da834f17c2) (ReplayFast.packedGroup 6 0x18047154d3d865234f2669c4131e9d01160228cd296731c8459c4c35863a30d269dc7271f8534c63c48f609a431c9c3894d1f8a2a342206bc04901ad0c8639683209a0b1e1c7b64d018e4a3ee2663c7271f0d32ae3918f928bdb1cac2f64c978cfa34ea25cc675097100d6208803498af18841cf4c219302185c4b4447b9aaa11ea5fdc72b152d2efe633873097131b3436983f9087d28ae0d583509003069c075811e8feb348468f8ce48b7f0c144b08ed7060e252c123824d11d62abc5f3807b166514ce18d82c117722002284c7410e861c0428440af815e26fc5518c57153d02be057853283932fec4ed40af8fea2e240e480af18ae16fa360cd05024516fe39c8b73058a02c42ad8a97133a165410885bf109e2144429885515f22b2c43788370ed620044ee8d8703fa0c441708b8d1972192436186c11b06172451f83630e56084c5df45bfa03a0d2c1888d8684232a5c2ca873916e6267452b895f058a0c8c194832b065a27cc6c3831b100219743958ed71222247448c8859106e34e41a88cfd0f52203444582110be616fc1f98be71906252c81885c48b7f18642f9895f145210fc36886930ece376c66384571a0229e2108c9171122247440d865d192e28ac08d8d69042102be62b82c50e7202c42ad8a2912be295c5478f050c1a075405785be83ab1ce45b9899d152e295c4af8a29058a0c8c194832b065a07544f9831b068a23ec3958ed713ba34c4645874d17ce139403e8ec120652e264b48c57130102ae01f80aa8d970c746c341c98392308436589bf1cd22a8a365c6cb1e2a26ea365c6cb0d361ce43008b73171232ac62b8d869b8f34e47268c7c9b0f27744f988fb180132ae1889008984325fc4b48601184107266c381c90b9a3bdc3988aa28393173477b81c90e622a72597c4ff0cbe1d3210dcf4d1fd507262e68ef70392086c6438a8e84371d8c78886550b121a6c39c82c51cc21b34597834511ea240447b8ac70f66232c565821b195507260e48f0b151d361e2e68ef718431cc44c046cb990e26f20e4c69b1d4e0b140e444db834e03ac3da42c98c7a1682106c5ab0d9a1b2c1b682c91b0d055e0cf8156839317d434d86550e722e3461084db1b8e244416482b708362b1c57c8cab0ed6010c0e4820c95ef335457b8c129acf0c2c0c8800b002a036476348a793963bf445348219ae62f0c68347d5912e24745948f9d17191e6e3ce879b10420bf41498d6683a321d449483b7093631020e6c859103634e46d287c50faa07340e8822a9b6f07c43ce4d9790360ae44048d8d90b21ecc40d8d391ad21f1455f8e5089e70d9c22a8395076e21b455b88cb09e5361602d884f10d6244469c8d291b4a0eec63e8e811e3d0c0e181816e8fdb069c07587ed0e95358e6b48d6295db18341b38df515da204a0d1c99f01e2068a6b2c60d10aa20dc429881510a2232c16281ef16021964349827897f70c145fd4d5d834e140c8328d729457247448b89191036224441b822d02361b522dfc5bf069e1a7c0cf81b114564084276874c815f0b143068855106e1b5442888cb1a8e3bd442988150e7216fc34f8a2b0e9a13b46c686970162156c057888110fe20444428d65087d28ae30682c50162156c48e89171232216440d8891119a20dc1a78d470daa067c0d8811b187608b2057c739058a18342df869f0d2e016c1b38beb19a207a4217843914561d34276887b161e1e740cf80ae9457244448e891715f221644378c41069e0edc63f819f14552fae5f58df49a63183448e89171a621ecc46682051a8e0bac10881011016203c727809500aa0472698c60d123a245c48c881b1122233441b8d6b045a351c36a805508e61f1427f836d1c9e1e6422c847a83ab195416287390e9e247442c83511a72245c466889110360cb4195860d1a8e306408d822d00863c2208dc03f023607542394cd782722ecc0b84c9d80b608b2621c1b11a72015442987e9102a345c08e4bfd887e1b425fdc4d905c207ec00d801117f511ce02a805b1ab9086e2d5874d043611cc0924bfb82722ecc760817117db01dc5a94bb38a1e147c76847ed8fda047a567c1a7159d293e2c48a4e870f18041c34b898636374a5b9c31d15e22dae566874a96b7003c599c51f02ed0836792820c96470b1466b4133821a04cc0704b219d0a2f9c58ac51d0eb10a7e22a829e96030b047034ae183b60d8256bc1fb03ea23aa493ce990cc207bc7ec429f8a060a7c3a548e98f161d743ad850d1d09180e3018607137921063a78917119a2fb43978a8e90030c6c756474b863a2b82279c74b17d9139e276875089b71a6c2fa8ea6895f322c573438783de196459742618b1217ec6794169934607ec0fa88ac82af06c43e2413d83f22daa081c1391f063b04070807d08d23b42058c0050e662a12057c0e702061ed2002c733137a1d8c23680050162055c8318801036a419c0f282e101c612bc05784e509ce13cc09e8001038205a4130884f10a6215c41d8af90fd2230c5ed8ba314523f4c4f98a9d0e8a4152130c1e51ab620cc1578261058a2e8c4ee8fff153904f6002815720c61d8c0f280b110020b8407180af09e613dc27284af036a419c3ae8791027a213c429885710762be43f488c317b62e8c7e9899c827b038c05784f71ab620cc130873311f502be25781b520ce23a409e80af024a)) (q (ReplayFast.packedGroup 6 0x38843a282c5034e2fd418780eb0f6a213c4288853020e2be43fc8ab70fd20cbc3b6876b1a9e14ec70a8ddb08fa10040ae41458282258413b80b1058a075471086bf0ec611b40a2817382220cdc19a80a302e626742908aaf0ebe102c324842905c6083451f828f075e2a3a147c1ef17d508363958961089a0e742608c3f0afa2e7c2f885090e2216741b08be7167e0dec02f84a882e70cd4395814b034e0d3c42987e91ae628fc1ce84c1187e2e7c0c881730eb61d7c28e856b17ce31ec2cd864305d105ce214863f17ce1a1c6128fbf04a905160ea81410e56258413b80b11c421afc3b1846d14f2051419b833501460294106899d0a422abc3af840b08520a3c2ca8e870e263fbc0b984dd197202f42be82131d22131a147c25d0ebe192439586bf08da2a3c0f78beb147e0a3c65c80f10b3a084c28487130d160f9c235428f82ee05c403c80df1c261a2a106ce2103aa0b140d380eb069e21444298ab70fd235cc51f820d204e188474f8e2a841b38840d382c5069e214c3f480e91ae6215441b885111962adc4278af901d61ed4083810508aa295c514895f0162156c0ea8a8f18de0ff43068b1109ca3854277875f0d3e0d64324820c828b388453c81410e56173452b8a2912be09dc05882c508da0c241838b731d26037c118899d05d61c4c0d380eb040a16541a787b5151e2154083864b20ae15ca0a0c27701620b140ea874908da2a5c0a089f319be3364494830f10b226741a78521033200020a0ca9712c209dc05881d51c42050424a828f066e0cd40518387028a2674290875f075f3a1c2a28f36828b180434d89610296069c3448cff0eb61d7c297851d0a1a15c41908be7028a40c477283ed1f1600dc1704387814a075452b8a2912c2257c2ad82c5151e0e1c4ee83af133a23ec2908aaf1b7d0ebe300869b1c420b140d3864b069e213c42a8dad106e0e5c42d8b88851f0b144ca8309024e0eba0a0c1d5152e180434d8a571452258413b80b10ab60b1453c8141066e0cd4051828f133a1484557875f081619241c38e490d9a2a3c47b8e87156e3fbc07184f2881726744ee88fb1b7d0a3e7108601058a069c075834f0f6a33fc427849b1b5905061d181d5152e02c416286bf0612049c1d78627051e050213bc329102e09dc19180b11c4207543b18b4d0e660446395846d0222165429981ab0e260b84233846501fe3a1c7e0411192c20c1c184872b0d7e2a3c088899d1296148476b875f0c92320c2148be720a6102c20789dd184a07bc5f58a3f073a13042f883c90b3a0d8465c802d05c104465478a571452257c395814b0c9628fc1ce84c1187e2e7c0a28111032631ea325c0eb0c1a0d9c6b98aed0fce07a40f88ab7119611e473f84570c952d3639982770e5611b4191830901be1c4c2ca8e9305d608140588a7916e62d344ce40df81be3f925a6ca571452257c13b85cd06560cb45478b4d0ae52dce1848e931bf60c1c395894b1dae32e42df8fd48ae7183471082c5034e15cc3d980e916e515ce71080eb0c1a11541628897114624041fe8477162213bc2b98b0f0fd601547cc4b7381d61ecc40d88011a9e08a40f48abe969b183422a8e21058a016c1b3822d1026206440d8ab71b3a20e47068be30776163407384391a8509de1948277102f2efc4f94277864602c41848127102e09da589c00f003234ca13bc32304ee0b1439989958e5a3fc4087811106122a5c547838713ba32646458ad70b4223ac170871301ee40ea13bc3230612049c0588277102f1ccc1d7c1d51c420b1454b869b0c0214cc4ce81a70d1203ac3af84e50a3a14341d78be719162772344c2c50c921a0c36689dd12020c6442c8af08a67148476b87d71a2a2f9a13bc68907461afc31382770a6515ce22a8d4107fa1fd4022849e84ef075419180b1058a1ccc0a0c30706122a3c51f838713ba32647988c8b0ae60b8456b827702821d7c28e8be68ae70364475803700560f2c2b983cc8d130c8c0ea83071daa0c2474982eb0e1a1afc1d2862b051e2d34697895f0d122a5a3ecc2e11f8e2882344c69b1c421864162805b16260cac1968a2914f227744ca86891b2e1ecc40d87c5068a35a47278bda851f0a3c299c733152d0a3e710861900b61ccc53c8a8f18260e541b38e1a83ab1afc0578717137a1afc05787170e3a2a5c55186f70dfa388423682c516e626740ea89f306520c44299834b13ba213c428883b15960bec5c18ef10ea2049c11886491e0a13942ca81fd0fb2360c2e4881700c1075635f80af0e2e388437b8aa316e626743b18ae905da075429989dd11f63c6c108cad705c1075671086bf015e1bdc38b8aa316e60b1438e81d51b0e084432e831b1769075671082c50d7e02bc38b8aa30e3a2a3c782828f03a906ae39485951f0240c2033c1ab00ce344407182e103ca3304133864904621d7c18584e5024e056a688c15d02aa1394093875f061619246884e2b8b2a2d442e38e87054a40c270ac4ef0a023852401c457100538866108b95130114262cd8508853b106c14e4e1f8e5a37f2634c4bf18d1383e38c8e0e838b00fc0e24e199156401a70ad04b208114261f78f0689e71ce428444738bf213ca14ec03f08e506ce0d9829c8bcb1c9c2f24c698e5231a2707c5fb0e6136b638e8e20838b029c0e2435986b236b2252c721094937ce3938f549ba7) (ReplayFast.packedGroup 6 0x29b41ab800313020a3c22182dd069a247c04a42dd93ba258418e8831133a23ec19a8add03ab2abc0ea409594f21d8c5748c410a761ce43b5898100b6184c514834d15b216ac428885909362b2c0e884731d022e342d48fd680072a3c1918a5712be28a44c088310006213c4888d39167a3a045c689dd0cbe322c04a8e388007073419188310b562fec4c08a790ec62ba402d86131132000c1c341cd9302016c1a384431d32391c50a400395f20c8c41889810e7228a4001885110a62b2c3f48b3d1d022e3409189dd0cbe126c6458edd012b390c2c6400395f20c8c418832b065a2604176873914ae257c5148d3906a233f404a82b911e22774645858d094a041424d8499039a1da400186a705ba243a2c6c9dd133a23ec34b41cd86560cb404a88f115f21ce40828abf093612642c6876915be1a9c0e6891d1d0116ae4c085790c9626740f28adc870f0c8c418898114f21d8c574805b0c26156c39c8a5712be28a42d584730362110c1c381ef0c9520c618d831d0ecf27744ce88fb0b7d16ae195832d0646016c309873908e61d9c428885315961fa440a886f171a35e41dc86550b551d9e39c861300b611cc69c8351058a0e1a239c3650cbe0edc4b2874e870f0cac196829f077221b45658e8118fa15cc71c4357947e2a3c0578a6d130229e402d86130ab62a8c39c8a5712be28a41c38245072a0d5c23987e5109e21ac1db83b906ca110c091834f020e0acc2d5c2c3053d11ce53c8a3f15462a3c2ad83570ec62ba457c8c410a7616241ca8613158e17443508b3904121ce412280af14da295c4af898108860dac18e899d11f6146c81984631d82116e01a849086d7016c309834d15b22164082836b03a1110e4ee8199034e267447d81d515b90d5e39c824513ba29e41ca895f14520e1c4c0876315d2016c309896114ae0cb41958357109e21ac1db83b906ca0a7c0528d3916ee40021abc3950b12184c44c8ac71672174410487670d42127c22d845d06d60edc43688cb0b5616bc32f81f106ad0a7e3d38883088502be3b18ae914f2184c1768aa30e72258452b895f130202bc1b3829f124e267447d89dd08e62a5c6958697066e0cd416680a3155e01dc0ea8c9302dd1a5e76b8be705c2147c03e8ec115ad11ce22a836700b6184c39c8589072a11cc4188c5d076e041c082886b10ea073456f45c38cee170a216c535072a181c34b868910e210b421b8e5e8b1f163c2e8481f88be2e7c4a18f7e902f13d4489469f8836107434440438a6a010c34f480b80b61fa44378e95161a0eda3d6c2b918091dc679f8e9a8e17103c369c1f504920a0a35dc6130caa0b1421a88fe8d3f016c29a81b50e3e1ce42fd839510e21a843528689085a10dc34b8e39161e041c7294697988a13a43d646898ac637dc1dc4387872a17ec39c82c51ba60e1c60846358e7218d2325c6551bea391c5c646358a6a3a222bcc6551e1e2bc2252c1a70e722b64618812305861f9c56585790e9d010e0208043094909de39c827718fa0d8c48e848f0f66392a2bcce811c86197c71c4573899e116c24f4571863619844a0456f8b2e3b62299c50b1f4d14263c58d0289e70b0c51544a99e860e82237c5950c3e2ffc2e185ed081700e41ad43e1855e0ae437a867d13b90ebe1958f08870f1a6c39c8ac711b223d449286cd0da6342c326865b087231fa1acc2b90586207a174c5970cd22dc2173c60d03de19648128ad10b650a6e08185250a263b42147c2b91dfd09de2fd85890b5e233c3a842458bf6293a10ac23504161a9414d420d8ed61db435383e10c6e18d429f8b8308aa1c2a0eaccd715ad05ce0be80d1107d05060d38af11afa0d4208bcba30061044632281e10b4100c601889bc81ff13041d04031858a075471086bf0ec6045c38a86fb0e3a1c7c38b8ae9152e04440188a850f2233b44198a3f10a20e7455b88cb19c6267423789dd1e662a3c796862104261aec65c85151b260512018c111022e1c5c514896112be1c7454b876315d21c7c37e8e21058a07543a4846d028227cc018852100020664557834f050e0854427885110a620ec46587e9102a03fc4ee830d1e662e0c79682370c32016c1748bda81ff258455782151e6215dc2b7832115ae0b8465c859d048a078a018c1170e2e1d8c71081d515d21c7454b8111028227cc37e87150e9211b44ce8bf5061e20844278851147e20ec465839d098230fc5c18b9f046205145478f3313ba3cc456b82e101fe00dc018817305061d5c03441738af229620a2d0311f5905064b082c50d7e11b40b94111822e1c5c38e8a970ec62ba40ea8e210d7e11b4191832913e604443c8900b1069045e39982770162388416281d50e9211b44b081410e5605144f98745022e08344ce852100020664557834f042a213c4298af90fd220543b6876b0a5e1a4c1478a3f17b62ad4664428f873a1304656420d84ee05040a2811713e61d1439580b11c422fd4410884f147e2be41ce84c10eda1dac297869318f612c438882e70be1045e4f987450e561734514896112be02c42ad8e21058a07543a4846d14f21154106899d0a4200040cc8aaf069e0a1c10a884f10a2214c44c8af90fd220543b6876b0a7a1a4c34b828f022e16542f88c570bd1045e55b8a2912be2a3c3b8860d100e045c174ce4f1016358a147cc5d0246016c02a8044841b))) (q (q (ReplayFast.packedGroup 6 0x126e5ed853906d7039c18940f3937a0dac07982ed1302000c5518a3f09521294396849b150a133c6ad89dd10a630043f480e31d29133e4c08a3f00062a8c17684a9094a1cb424d8a85203a214c3f48e9508e6038c4ce8f1b20622b72239c981034e2a8c80e8853102a1fa44288acb10520ae451f805b14ae257c51480e915b20494067847289530c6c36544a5947e2604176805b000612944ee8d871802069c0718a190699129651f898114f20e7c3b18ae900b6000c551873914ae257c51482b9203a213c428885315f220a456587e9102a31043b5853b0d2610b424b899d01f6025456e82e516da40c224bc2b9034e03a46188125020a0c4c23787550a0a0544440863704d911be3328653110110b60f38d69044e17cc80b901e81e70dac4de8003154628fc53680f3092a2604567899d022e2a74176805b0e72295c4af8a291b0e0c6c15c901d1276213c428885315f22b2c3f48815171a31f47318649080613b443f88af085a067c0ab853f1d521dbc54b82971b662ffa216c05b18622f6c08080e31f9103ce551836b14da28fc001876314f22ba41cf84c7016226044de8acf133a045c54e82ed0e72258452b8a291b0e0c6c15c901d109e214457c8acb18821dac5c68c7d1cc614bc29d86490806139443f80f3066e0cd40518aaf08a215f2079c117153a258452b895f130203cc0ab80af0d4a03c42378a9686d726f41b5800306560cb41918a3f1302016c551849913ba0ae424b831b150a06d46d3884f10a6215c57c87e9102a230c216872d08be35e47a1901e885b1ce451f8a5712be28a43b18a7915d20e7c29a842d1b92388c54b8bfb0d262a742ca8ca0892f000c191849913ba2a8c4188095133a125c396849b88be126c4a18532893712f422f84a9103d126660080fd01ea32644754095812a2b7224bc2b9147e260453c805b1546295c4af8a29034e30c41a8810510a2214c4148acb0fd2205409280e908e72e3463e8e631c8619940a888810626079c11381cf04cd0dae4c08003154629b408b8a9d06d62a14002871d1f9e2a5c18d8dc513b90dae51f898114da2a8c19182ed137a016c001873914ae257c51488311aba26746c382b901e606c405780e301e232e41b590310b3229e43ec872d0be60eec22d891d1cc62e343328e3888b71ecc40d8d1702410eee276845716f90dae536845514ae28fc4af8981154635744ce800306560cb402d87391452038c0788cb901ee2df48188599144213b427f85f31c72365c48e8e6281e726f41a888530fd22f6c07180af85c202564a59030808702540574003947e26044de805b00062a140da8aa3151e1ce452b8a29008627cc194831101e6410c6ad8ad9092a213c428885310762be456587e91d7e2e3463e8e950fbe197c27480cf03a3362c828810a808726045518a8f00062a1439c89bd0ae228fc02181d1208626741b589812086267439c857113ba295c4af8a291a32356c53688530fd23a540718f1b07372b5c56e41d18e5a12544c08739137a15c452b895f1452074418e8387933a0dae47d83039e3640ca0e8c32b065a0c8c02d8613036a0744428885315961fa440a8a5d058635e20e8c32b065a016c0da8e3f1fbe29743ef891d0f663a5473d8122808726045518a8f00062a1439c857113ba28fc0da8a5714521d8c53c8ae9099214d4021863501621aec54b899d14da2a746958095015e2f9c19b84610a26156468e4095860a149403e80f90129034e22a8739109e214441d8af9156e2b2c4038c410ed62ca459e853d01ce03b43cd4003937a000c4f98329151e2a8c4c0828f13ba28fc02d831112c2034c53681cd069a21444298acb0fd231f427280f30e5a117c25e848d0ee2038c08e81010e262bfc2ce83a081e7295c4af89810ec629e457480f2839b06640d3899d15ba146c07d8ad702ee118c22d40f380b60c441948739069a2b64427885115f22b2c6208e8118fa133c24b880706d5034e00189f306522a3c5518981147e016c30983110ab61ce452b895f145220841b3899d1ade361441d8af901e6073424a80d30332067c0d881d10dfa1bec17d8f97024e1fc4272817101c636d20e8c73918821dac29f88b11166219c3e4839b0d4611cc3d040d386220d3456c88510fe22b2c6ce82fb165e3a0406982d9156507364c08a3f15460c4452b861306ce257c5148d6f1b0a2be4236805b06521ce43b18a7915d2131c22a8c410ed63e5c297853d09ca13fc0e681990afa10ac1dd887510da21644658acb1b4a2e1c6e341cd86220ca41a68ad910b20742079c3671ade016c30987390e3a21047548c410cbe194443f88af02ae0d3456c885903a2060c29f40af99163b5c5f3409591d603cc7604003937a2a3c5518981012a0a3c4ee8003092a28fc4b080af14da09cc25e844305ba0d344288acb171a31f432484e51c2e1dc401a86d2815f260414789dd12c2045c56780af153a267447d8337066a3c6c1668aaf01462b5c03b8303139102561918003092a28fc4c089bd00b62a3c3098aa312c220c404a8a97015e29b413984bd0b56073454e835713ba34ac2998e170ee23cfc01a870b071d0d5e0f787ac815f20c43098a5712be26041b38d5d124e1d9a04acaa31062125439c8a3f12c2295c4af8981048a2774645858d1aba29b413984bd0a6632643b84003937a28fc5518a8f015e) (ReplayFast.packedGroup 6 0x369c592826884ef3cfc24583771ee5086638e85fb0b1217541028219043a0bac080827686170df41e683c70186011c016802b1bb10a96388859d0ee1090634d8b00846b0b044dd41cd8a5e3ef206cc7390fdd00161b985af03d209046af4003839a00140018763046a0a9406c403188da1d2401842a588be06e46ee828b8e5a250a06cc005046a11b451f8981137a016c0e68a85036a000c3a48763151e184c15289dd01b23ca45f040d98ec626040018005039a08d454281b5137a28fc02d846d0c260a944ee80d913e61d14194845f092a295c1878d0715b2213c429810110762be43f4881517b6038c07282e103ca2b5c1158bf901c20a2c1618127107e0bec37e833081b32f842888ddd0a4e19cc126875b061606443c880d91a560e846c942a58e920d5c21b830d06320c8c4f9899d1e520c248058b8507be1e4211ac1cd0006001451f89810ec629b4265811701622a7437c86fb0e3a2a5c11a8a8f0cea06ac5ff4235937a016c54281b50c260d9c70687b310362f6c07182e1070a079456b822f057227720e8c83f021608d43ee82f905b21e620e6c003000a12544b088e9153a045c53682730a3212f43b881cd000623a454e811714da001424a8273097a14642458de1081e1d7a0a6c05b029907362cc8e1e800f0ca40e84005854a27cc0e6876315d229e40018749000e2a140028d3d00633ca40dc4007800607344748a9d006229b428c80071a122772003c00311d22a740188a6d054a27cc1948a3f13020c34160834b10a62054003899d01f626f471682e0800f0a944f9830d137a0a944f983290e8a1d8c5748981034e0d344278af90ed61a4c42988150fd2000c0e68a3f14f20e7c4af8a2900b60ae46b980e9085a2b6453681050a32001c40784070a122a72203c74519aa0cbc30c8d62854b07344c08a790ec62ba40018749054a2a1400281b50a6a29b40dc84e51bba3ca42b088c710b20ed41a79049055e27740fe9058876b26040da85350ac2231c42c83231916277418c8351066f0ae44de42a58006073451f898111d22a740188a6d0a3234243af89dd1d0e0b04152903115ba0b844ce80e3034e0c641a888531bd626f20e6c981039a2a140da80030ec62ba41da846d147e26f402d8a8f14f21d2419b89f3065234f40a68f29138d0cde4de81cd150a000c4c081b514f228fc3b18ae9076a14d42038a9d09922a3c309805b0e9210a421b89dd01b619f46ee8d2b0a6a2a3c51f89bd0c26016c4b08a970c520e5443886890d2610ac3778c8b066e0b3221bc2b903de2fe2214c003137a26040da8a79147e14d42038a9d00b62584191832d06560c2474984290e5637ec1758fcb040a0b8470881e51d0a08ac3af881909ca33aa214c003137a26040da853508da28fc02d895f14521d2454b8ff1072a21c4387880b0d121a8445f84371c3226747948e26880f26040da89bd147e37fc71180e3118e0b8440d8e2c839b000c474840713e61d14194876315d20ed45478a3f137a184c4c0805b073e29e454e862d058a2bdc54b8429179e0d3c0e689dc8853213c4298af9102a1dac80c822c880f000c3b18ae9076a14645478a3f137a184c1cf8a7911d21d7c2148a9d0c5a19241628407152e25845fd85ed0bce3f2c388841185c212444978aea880f304c34d88d4876b000c53681170162074e4748a9c829b0c340a641d19cba33d20a6c2b91bf22852079c0fd01ea23aa030c3110951000e00189bd01e627cc030814d0e5a07444ee81d315460c441948a3f1302016c5fa884f10a2214c57c8acb0fd221bc4c081a708be000c5518a3f12c2410c5c68c7d150a192427284bd1c2e1dc42468363027a038c2f9811d02022bfc4a48393074214bc1da8dc50ede1b0c54e41d180c2053455180f313e628fc4de84071302295c69b899d01f6214c3f488511596213c57c883b08be1254188832900b61ce45148e63171a31f420184e5091a12f454281b51d2a39042748ad9019e1f7c0e84407954603cc4f989bd06220ca4239414d80c211b455180f313e628fc4c089bd00b6000c52b895f14521d8c53c8ae9073e101c4ee814d03a73b9c4ce414d93020c44194805b0e72295c4af8a29034e2fd456c884f10a2214c082883b15f22b2c3f48c410ed603a4092853b0e722e3463e84030c62053444082fd05f6074c189440786220ca439c82b91a6e213c428885315f220a456587e9102a33d4620876b0a761a4c2168497171a31f473184030a0d018655180f313e60c441948981137a000c39c8a3f14ae257c5148a6d022e208449d8a9d133a2a142528495099e277433c896103fa0b8465c80f70b3204f46ba85c900c210442038bcd1fee1ba42a581bb0b01133e39c8329062224ec4108d37109e2144429883b15f22b2c3f48b8d18fa398c20184ed110221fc45784cf033e055c29f823517020be2267c31100b62b6424d87f11d85129607989f3130226f451f8a6d1042267408b8a9d00b6000c3b18a7915d20e7c26384a513ba19e422a89bd147e07f46e282e1152e407c0718cb9072a16642e48363111e11e2252c98115461ce407989f3065226f4188893b150a045c54e8a3f00b6000c52b895f14520ae469b884f10a2214c57c8acb0fd22054620876b171a31f4731852f0a761a4c201846f09ca10b443f849b0332055c2bf857d1d521b9c54b8bfb18a9)) (q (ReplayFast.packedGroup 6 0x3f407a8755206223ac3248d76803b26040018045008602544de837d154601840028a8506460ca44f9849913ba0ae46d3885110aa2b2c41b801d153a1894057899d09fa1d54324821501ea33da04ac04500862a8c0308981000a2a140018763097e29e457485351c6201140218323065227cc06c8095133903660028a85008a000c25f8a790c6a2a8a021ca8f0206011455180d913ba0834188831d13e626740218add11f60b945b68ad6841b03644ee810315460014542804513021d8c10690431ab6267442780fb15ba2be456b8f01070a29e2106c0d913ba040c0228aa31302001454281b508da295c4af8003074a0c8c19489f30086267427e8be50c6a26f4488891d14f209cc2bc8ac710b21cb454e8fe31b4e219c1cb8c9904320834097cc69152d040e0228005150a2a8c00184bf14f218d44ce80fb01b2277456e8ad702060c4414d89f2820700145428aa30c6a267429a8981036a1ce4489800709ca040c4f940d9800a2a145518739130215c44de4005954600140308003008a130c39c8961025e26f406c8a9d16462a5c5d48f1d01ea40c206cc2830986112c312900316e2036433485328507130c38885970a662aa2097c32913e60c8c551800500c2000c02284c3130209fc04a89dd133a069c4de82b906a2214442a8acb106e007454e844b0c4a400c06c82e90a6503667818aa90746118c8188ba8803b19743aa84e515521c44231903117522cdc57a8a96800b2a3c4de812f13ba011400184c3000a26745858add08c62b5a002caa3008a04bc4ee827f050627cc18880d90006130c236873914ae257c51483a51302069c683884f10a2214c41d8af911962b2c3f482cf18fa390c74084e50a0a21ec1f18861104600742c485fb1d5203a4002401d9452295c43d8693153a25844af8a9710f2368c149877105fa0be4231835f02560b6400e42cf8ec61dac3b787150e3a1c7c574852f152e0a3e1398c7081b30b145dc80d88507011409789dd04fe2a8c00184c313020b740ea844302960d344de88510af22b2c54e8c7d171a112c2728649041a2d5400681f504920b3c1418047168e241c37483d084ff000c2618323065227cc6458533193208364b087710e1e118c7e58210825f2a8c18d8b3d123a21640228739130226f418d82b91dc20d440328199034e267407d851b02ed0116551898114da0114030812f150a3f3c058412f95460114536827f13022b3c4ce8003022e2a74312812f13ba36540fe8cb905c104be4de820d13e609fc0308003022e2a74312901d109e214457c8acb171a192409784c1042a30fc1908a970a5e1c746204215827a40c41c088ea825f28a452b8061203a21445658c7d09da2e3423787f7109e2be441d8981159e257c3b18a7915d2310429e821501ce03b40978ec30625085680e884f15f21d8c5748c41130229e40308851159631f427f8e6310a61fa455b88590572000c08b8a9d0c4a295c3ea8d410fea085454b420d84fe2604567899d00c2000c08b8a9d0c4a1ce44b08763041a075419a89bd155e40744288acb18fa2e342728649027a32e41708171027240c213fc117153a1ce400189810ec60c8c19489f3041b112c4de80610c4a02bc4ce81a70e96247442c8351055e0ae413f89dc815f3b5c1068cb9015d0836312859903f220942b78be6808b29b45518981151e011454280b1041a0a3c4f983111f9d0a3e4de876315d2260439c85711f9e410c1c3420d81621c7454b8003022e2a74311876315d20e742f68981150a13d40da873906521d944f98e891226267465c8302808b29b45478aa3008a083400184c1092a29b408b8a9d08962a3c0698a97137a260438e8acf0b12156c39c8a5712be28a400183a5051e17ec0ea89f306220cac4278851158e232c5658dbd202a2cbc63e8e8109da21ec433879d072e306a195c3110bf616244c08d391b4a0d2c694832b12223a041e6432b80060e944af8a570f5221a41cb88b906221c7439c883b158e2be43e685d518821a84104853f06b2134c17e420d8006130424a8a6d022e2a742258a8f06460ca419589f301a62a5c4de85890e3a20c439c8a5712be000c1d289810bf609143b381a70e9603ac2818911123a2b1c42c87b30ffe34e41a88fe302b2219c0b98397023a08742ea40d3873a30fc31185ed078e0f3c475837b1d15011655189bd14f211544c08739008a0c8c194832d13e62fec41882451d460752022c55b13022b3c14781d513e60c443b18ae913022b3c53c81170e72257c5148407008a213c428885315f22b2c40a8c410ed62cbc5c68e810a76034c43c85a50b5236ea022c76315d229e408b873914ae257c5148003074a260469c8da5069a34a43d487a3008a22e4479820d165e3a046e3420d9222245c44c8af9112231741068105022a0b643ce83711651101e3b18ae9130229e422a873914ae257c5148003074a16242038d391b4a34a43d487c5085213b427f88811d021a84732442996fa240c16c8e4e880f16242fd84550e72213c428885915f22b2c6ce8dbd1c1a31045978e810a7624321e6c73914ae257c5148981165e371a0eac99d13ba25843b388fb066a0754170432d8ec62ba453c845513021ce400183a506460ca4196832b13e620c475187670572091459e81ef1222247444c8859103634e41a8804518ba040408c8c328663) (ReplayFast.packedGroup 6 0xbb4038808392be2ec2038c005022e038c4de8d3910a620544288acb109e226442a82c300aa03b407382ed18620ccc4228843108e21243ef880d0f7a2224450810b048213d427f808300e21c8477880b51ac61b1421e861313ba09fe6008a8e84832b2c06d8ab70ea21d5462f8d890e760ffc3d040839112036c04184f509fe01c42a08e1d016a0d543d0879d1c6a35a41d5843c822f038c1918005022e06040c287330dee1c6c12083510e6e21445658e8d0ea2139410ac2151a5e184410c424181c61ccc38d86f704821d44489891d0f66048c39b8225134626d425782148483038c00284e509ea08546978c0d043308346008a73152621f45b08a7e842b261408189b5037a034a106c9e113aa276c4e981d38f122d8208bc0e305da001408b8bb1126a30044aa8c0d1261065e27f8f20822f039c1768005014a040c02a82c30e6630c438d83330213042c3d28848820726144d1893316ed036e39e84e681b3346c39c8a5a81a726144d18ed7191605dc03e8d12816300440788ec117da335a057c2cd05010256004807b03f63fd2035c0671b2a30040d183111a8a2622033c9c306362d9a022c93f10fd010e2868508803b00744bd403180220024477401d80061c5c39880078c2225a2002cba3000700740028003000e0df401889dd0d0607f47c58ddd0ebd00c64c08003000a00740038043150a06d4236876300620c644de82b906a2215c461804509ca37745798a7904e60a2a022c003000a007400380430ec606e2021c37d0a32130c1418aa908c6118474390310b91001e002801d08da1d243b180431e5201144e38043133a011454280050e9200742368f29000626043b1806713e60c340038a79097e2d72033c0fb16122dd43af87911d0a11847088d1d097e1562022c003000a0074261874908da010c794899d151e23a407d8b0b15ba1d7c54e8c2b16b21c3c23189bd03ca19241b1837706fe0844475860d0b661a2c4ee81d7119a18ec47c8241152e0efc6d04043951e010c5428981034e052c002801d08da25843b1804500ce27744de806b17c213942888ddd012a27cc187800714f209cc39687130b3e3f2c219409593ba2a143b18d2b032e093454b81910b1217ec07a84630642123c1708a7906c607945799047117901ae00289dd0d7e26040d3801d0e92295c4af8a2900061d8c25f8a7915d214d469e89f301b613946ee848715e618bc69583b505c222ec46388bd152e2c640f2889915f2216440d88cb0b1217ec38087430ede40a46dd85ad0b5e12841ff8d0c80cf01145428981034e001400e846d12c2000c3b1831900ce26f415c81ef06a2214442b88cb118601ac2728ddd15e629e4139872d0e26167c7e58385091e0dfc475406b937a1d743af89610c923a1436c84610ee2122c6d18363152e17ec2d9406786321afc4c081a7000a007452b8a2900060e943b184bf14f22ba429a8d3d13e626f415c81ef06a2213c428885715f21fe441488c300ce158c73e83f70ac2110427288850ebe21fc324874104d218dc3b44045800a00743b18791008a27743ae8ecd1bb901165428a9d0ec609ac00e846d14ae257c5148003074a260418c86591e7626f4427885110a621540f7860d15f220a44658815106e330419882710b663ccc114880916221b341208293039e01ac4c58bfb075e40fc3ca84b70212157a021c00503a609ac54780430006001400e84c30a3226040d38961069e215441b804513ba1d7c4de86490ce61a1c3068be70d9a118434d8771152e2fec44e40459302069c5478043069e2144414884f15f2000c002801d098614642368961012a27cc66f8045152e2fec38f82a504e61c4a04aca8f0cb20c6412e814b137a07bc173826906c608c424584611acd011618c8981034e010c1a7884f15f2000c002801d098614642ad846d12c21d141978cdf059e1db454b8bfb0d2614bc1528713012a118c29e80451b423f2c7ae8908812b0a3c53c40458cb2069c1a68855106e17cc36a89bd03de0b9c60283f50539010e00e898106460ca413f89f313ba26f418c82c10cb207bc578830710a208c44148268803b000c5368117153a010c31280050cea1d8c00e899d008a02c438e8ae9152e08541ce80f11b2501162908508803b000c5368117153a010c31280050cea26043b180af150a02c437d871d15d2007454b852f042a0e747394043808629b408b8a9d000a000c3b18045133a23a4058871d15d22a5c3118c3f073a27b42f68f8d19720252022c04314da045c54e80031302069c07580af150a02c427b86fb008a309c23b40af800a29b408b81d2808b1d8c38e8ae901a62a5a021ca6d022e2a74002800313021d8c022804311d202c426286fb0e3a2a5c311839d13da17b406c80af133903664748a85036a0c64671801d13ba225c297867d10b239cc1a788eb04222b5c1578f18808b29b408b8a9d000a000c3b18043008a267447480b1098a1c7454b8623073a27b42f680af9f1a32e46c9809585c241844754045822e2a740028981034e0d344288ab711d22a146f380b0808700145368117153a000c4c0876306460ca44f988e906122a1405884c5170a1bec38e8765152e27b400e899d1f1a0f7a00ec0eb11350016022800300860df45518061000a2a142368981012a00746ad884f10a22be45658f0114f209cc781848f09ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c4a5820d1932323c5bb807701a6364447e817703f631e47db80c115b5034e76b894b19320c1c1268c8f16ee01dc10c80d30e6d08664718f7901ee2cca069cb610f12086430b8ae7084e034a10ccb5f09b2168c10c420d826a275410689d30d7e1c942a48c8f0f06028c3218c47139e003428f844700f20b4c031c57d01961304031403d860e00f449a892d12a232641268b771dae252c426807701ee2d6a107c07116ae01c401081b5000a083c113c21f1511088e07b820105c1087e39987370be6270430b8b7f0c223d5a107c071004206d40d8819f034e0664002898f06460c1c184825d05da252c09a820f129a29c47498c8f0e4e2ec40ee8287188e238c0518215871a1df407b80730ad605da107c3230232074e39987370e3217cc4da89f916fe366a08cc725061204d476b830704ba11b42a48b610f061e241538643188e003400981d903c20064051851f088e15f426087370be628847c24103942e25345874071804206d40d3832300e202d2041ca8913c2268464c824d1dae252c49088b500fb147c03e8cb680e300841a381b50362067c0d38005137a020c24a832306123a4c55280710c921974330899d153a2a3c4a587271fe240c45ff407194520bb44af8bb105220a5422a810301b6398c778875509fe21fc43d8071115e2184413882b0a82226440a88910942127c08a8119165208b411385a7075207b41ba410388aa247448b87b3105e2244136826903de07b40f38103024313fc2008474820701b43df88610f3a039c0828b291b3e0482041c2ed12be2ec41488299064628a45428aa502fe197408180db1cc6065c43f8881110a1f04013882911ee1b3430c80828207246441b891d105e09b408186cd0da218641fd843f004e1f04445410382fe2a12046ced712961df4183846b188e0784389402784da09a4013806c810f190c6124083810e0a645fe40218042140c075829300420bb4002828d042a0604041407185da0c8c1838231145209b41348881004e1f0442581d300d901165428a790e4a3232010c04500e20234107835110a22b2c73180db10a61fa455b882900420014081420f89fe199467d410385da0c8c183823114522204081884b03a7021c042833282073494440810310f505fe777810996c229e2081c8610f8214e4036826d04ce19840f3849b0f3a0dd46b0408d80e20ae4022c9bd004301c4191800500420234043828d05220d44399873710a2214c37b86fb0e362adc56587e90e9e1d44746865d0cca198402281d306a2214c3f4853916fe214456587330dee1d3c33086651cc6036c414846f10f61f04430806d06ea099c3d581e706d5011673180db053a074c092847910f6008c1d88d2c804301c41768323000a00841a887330e6e214442986fd0dee1be438d8acb0fd21d3c3a880db1cc63a34692865d0cca011429c810317620604618811f0446087c073830703a608c43e78ab282070014042811700aa0ccc07381091861011632e8d2501b60bb419181d308de212c1998181053a047a010c07105da0c8c00282c1057e0ae40228911123a245c48d87b3105e22444618d250e662ec437e86f70df21bec38c871b02fe06040c2828b0246047c72b802101c6039c0e9820f09fe199423a84010205083e18382310482194c131846f15661f3c408820e84830c1c118826f0c721aa447687bd04810116022875101171bdc39940459cc6036c176832309fe0114045817f03022d5c27f84f51cc6036c0e9830707c62204118880f11c20a7408f87370fca1f9c55b87330dfa1be437d87191de21f1c23c820f0cc2098c3e883690c390a7627f84f501b6039c0768e6304ba0c1c0e9887b0f3a071c62389c1136a26ec3c48d5683a7286c5178a1703a62892137c7970f7609060368103860e08c4081826e808b0ccc5d88045108501c61918071053a2144120828d06a10a76075829a84830904038429b8a061fe40ac81270611090628180eb04820a4e1a88851156e2b2c141cc1f0e95090610a80410a0603ac120891d122e1ecc3ff8891024a057423e80ad003e10046254241842a010428180eb0e961d5460f88970f661ffc092815d015a007c2028c4a842b1fb438086908107140c0758333108e09043f38d25024a02b43e44071864601c40468295051a0a441a8884f10a2214c42b87e91186020c4de88fb15962adc05a84f50aca14e43a88cbd0eaa36241fc86ff0e760a0c081c1e505c1020e1a88851159600143998737131e1bdc38c8e8d1de217cc3a8864909ca020c07180f70f560d8c2d286b916a204f462640838e360852038c32300e2040c0418185016a0a3e59d88bd1ca90a2e39e84ed1005020e0028103137a01c41768117010508861dd83fd161d08762a183d70881040e0388323000a040c0c08185023e1cdc3f287e70fd217cc44c8ab715962cec4298d4906a21ccc4c786fb1de211e436383630b4a083410c830509b2321475e410380e20bb400281031a5e045c5d8803d126a24b44ad87370be618443c78954822f35045e18d3882070bb40028333108e040c49887c88207029408140718646039c0768117137a01c40458181030a02d472a88c710b20d4472a88bd159613d43aa8ab7118e1ecc45d89130dfe1cec62f8307024636241188221043a0ffc141c0db16f21f4455940b58ece2a12038c005022e) (ReplayFast.packedGroup 6 0x1cda137c02106460a0c13789f513e62d0411089ee84df1c9c191846d04de00845518287937e1cdc5bf86050c22290454c8f5f152109be3c2877f0efa1d74779826e850729ec4f587851f123bcc3ad8c770cd63de2137c54f0d5a3d14212852c84c71dfc3be8ef30a9e1ab47bb424d9ece2d8453d8a771de61d6c7c4866b048b14347bc424182f63c4a081ca49020508e648e88590f660d44091821f844a1cda0bfcb571365048633f82cd1dd1046e15782b90de219fc4ee4027955e147c564402180420014013812114be27dc188873f064a0c9c10f87330e6e2a2437d871b036a13d408d8e8d16fa24744e080e710b21ecc71f8225132d0486013874906461c9c09083110e7e0c94193817f04721e4c3bf852f04822d5c0e94241836a205a11cc73f06221afc399871b0e661cdc0e986fb1d1a06d427a811b123a245c48d89130f662244461841f1a4a11d42b283f5075a02cc60542218e321cca0d8c7270f062a540d886b50a1e147c6a541b1952a34ec4dd8aaf016d05fe0bf81b10e661c6c107ca771a5e26ca0d8c17f0a921ccc39b8719036234bc30a8609137226ac0d589b683632a545af89bb1eb606ae260876082ff1c9c3c48b610efa1abc0abca750e65048601080a88237369c399885115963a32086c9f101db319c73c407b80f627c2054c9e71cf101ee69789a4808b1e243bf877d0a9a3d4a013c005154a00844f98327064a0c8c4f98311000a257c52b8027133a069c0758db90a06247448b891b10b21ffc44888c302ba0564637812d008a2a1414785650a8602a44d440458ab605fc57889bc804f1c9c4b08a5712be28a44f9873f06221d240138a85036a13d448987510a5e247448b877f0f0621643d988910f2632f436c86e30d5e1acc35689bd1c7e14e46d487a313ba1e740e38ad5042e01ec03b82eb11d6043405140278e4e295c4af8a2913e61cfc18880050ab6009c0228a7900f226f4090874f122e224407685f30c02183454b8a8f04fe16540fe8ea081db0b143a7891d10b20d4448b88911832046c22d80ed1b19048635f8a5712be28a43a48f050cb6193460080e3022e0eec58740d38be61834547827f1f5e04f449140798ab63bbc54e877f0efa3a3c2a680d2808b156c0a5872714ae257c5148749000a12545b089bd02fe1e2416280450c923c1432d864d1802038c4918599027a1c4c2f9845318862c3c27680db123622540fe847a808b1d3c57e820c804f052c3938a5712be28a439f8311000a11b44ee804514f2115403c865d05821d3c0138b0680f3156c4b08eef153a1dfc3be8e8f0d5e1acc356854d152e2abc5f380a3088a147c03c8585098e26f41228a8f0cee0de420c404593ba156c52b895f0e9212545b0804502fe1e24349865d05821d3c48e891910b220dc36886cd137a34e460486010c1a186454b8a8f147e10fc35a81ab1b060fcc34640278e7e0c443a789171122247441781b102ae1ef4107826d0242009a107c73f047208dc7278220841b052c24a80450d261b344de86010c1a186454b8a8f1e5a084c0d5892305c1034e4b086b30d5a2abc0518be7016b147c03c8cb08043008452b80050042297c1ee83db07a6024c048808906462d5c524872501a6292c0da88ab117a2b2c3998e8d186a0c6c4c880b51b01034e0028a5f16ae292439283dd07b60f4c04980910112108420d854916c21e0c3c48a5301a6360410683091322049c0d3831d01d6140c0ac87fb0f62224448d8282841b251c76b894b06120c1c09a82a70c86028c5578c9900ee36bc5ad88a481a70c6c160865d0da223dc060cacb1de21cca04ac1ef163501c6127825300322abc051851f1f89017e07b902e8043008418d831d06460014184830700e2259c4f089a1193209341238ed7129604d445a8921014603dc03d81fb012a2a845528b3500be290a038c021063a01c4039c98f133901c6038832300e61c9c05ac005016a0c1c1268c99061204d44a58ed709ea156c3a480c11802034c00780950f261dfc2978e57117a2b2c39987370dee328c2f7874c81a7300464c894b116e303445640c1991e085205ac307049a3264184813512963b5c4de808704fe23ac56b8be712c201ec5bb8095153a0e9c51f805f80be413a04ac67f0129021e07b88ea80e70c8c0108309060e01c418d872700e607840ee8e9313ba01f64d187371a4217cc30284ad0bda2762039c309026a0014647807d01461c9c4a583070ab61d242368c47115209543be80f700e6320c62d817713ba1e4c5d780c717e61bba03ec94b060e093c454822313ae277460689a280e3008418d831d06460014183807112ce2a244f089a1193209341238ed7129622d44908aaf00f901c6191802106360c74038898f016901c618d831d00e227545428c991b223004041c9f90e6d01c6183831b063a1d24002846d007a091c05a8b57191e2abc060403d860e0c24647803d092a3a4c66382a3155e021a01eced7060e0c2401e89d3041a1524153838c807b2d944e987250a921e0c1538c4700262aba010c323000a00840cc81a7036a083c1838083064600140108199034e06d410780710362067c176803d17620a1c5ab80d284331c9c1c68b8f162d085607b8d32810f0c2409a894b060e27546478727198e07740518087042a22a2069c199034e06d4002846d131e030618383090e92)) (q (ReplayFast.packedGroup 6 0x93c052814503022ec414c8295010e0b8410881e5206227741148a8f102a23e4580408792961c9c043826f03890606191872712963b5c647832f153a26f40a2809b060e0c240c08185038a0b84108903103b22ab44ee82d3151e0954019802d0cb2320c3af84e502c2158406588c10856373a0e2c72712963b5c647832f153a26f40a2830901c6021c0b2811f038a30bc3f58cdb0f05051630086190c1a2a5c51f8145151d093e0a581c3014609441278f8d065a248c5e9875e84df04040ee415388762e440a98564848b1e1c5b18eeb048a264c18789ea846f0a0c137400189ba0002098c727060e0c2411b8e9301be0bac0988d2080d717cc308806b15210a1e697828686f7168438943219cd22a620e2c30703ba0784255871281db03b40e2832085531c9c3bf82a905d50d663be875d19220b7677982dd0eb507165ab81c485bb18ec196429386120c1c76b80df0c860a9c38981e104aa414c19641df8c860a9c2ab41c586b2295c514895f04d60dec3c38a85036a369c428885310ae20a446587e9118610c40ef8801023e30c44ce80e305c226f416e81e51db627cc1928327038a1f14727823f0ebe192413889dd04fe18346a3423f92be28a42728f8d1f4615820efc46d06460d641bd8787150a06d41358da710a61fa44288ab708aa00840c089bd0a720b744f9832503be338c4ce41df93e61c9c08082eb10aa20dc42c8495150a06d4135895f1452295c14984cd0a2a1d7c034864903be1e0c34986d1087632d455f87470b2608fc40241df8296137426f85510e26070c0ef80b9124605d2149c9bd10ae230c542872700021e0c15583850c821ad4149438585561afc5f3855720a61f5c2ef89dd1aca2a3a16ec1b505da0b72000c52f0aaa15840c68b7509ca00021bdc359064609ac393877d070a0dec54243818e4e0e021c2c77d06d626740d38da716060ca21c0c77d06f73a3c1bc42938526085a1bccef30eb618ec5f3436b8eba1d6c31d8f8c86d30c1c38981e1060e0c244a58ed7026a32e42aa82111d490cb61f8832c86b31254191846d06d2040454e8005191e1c9c22a84950f0a2d04197877f14ea2674297835886d31c9c1758a9d0f0a2d043bf82a98552085c00a81df0e2613742354359834e03ac673432181da0a0e5ab82828527005475c423780be37a2076c32304de03b411b829314ed0a2e3c38eea846f001464787270f0a1dfc3be852f0d5a29e41978993046e29c41908afa846f1e147478f79022f19ec58a40ed84de03b41918b63064e0c941768237022e0a2c0da81d286ab07f46008b4302da0852145c323000a323c5b18725004211b469782cf05160704190898500d22bec07584f70e6e14bc2b285f30bfa18243bf86c9137226dc3ab8f7b0f550a2e6978725051614a428a8b35065a26ac69787370e6617cc2fe8b4b142626e2145cd2f0ebe1cdc131c7250bfa18244dc89b70fae19bc2ca8bd10659045e1918117036a098a08bc323064a0c9c11b8005191e2d8c176802108da0a2c0e0811700d10c8645e8ab70642263a08bc4e5046e0014236826306aa1e144ad8a53133626ec0758117051e1f240ac88b3025a05cc2a188011ba215821aacb630e4a3bcc648852c85171c94197828b066a0fbc28a854f08ca2f44034875f09c6057c09d82e10b76076c345834780be34ca19ac28b0e4a0cb4199c737066326ec2f9860516be3d6c54a85970d6a32a2197c7851ce23e243be8c910d5a0cb600b8b1284c72d8c392886504c62a0a190c29d03a508de5b1832104d62a1452b8da7036a214442987f90fd226f411b899d01d613dc40081591a9e05ca11bc00516c62a141358da710a61fa44de8ca7147e06d429c8857118610c440a8851156e20a44af8a2914ae323c0a5832d0202043c08f8c311db6038c07381c50f460b84108879d03ca277411b8266865b2d8c54286bf0e4a0bac102832d07de153c680846516de378a196c9bd0862295c1968a8f0c1a0cac114822d13ba079402a905305c22f9c071862f16563392196c95f1452295c3eb8e8704462f9c3af859709ca1c4c2b2846706be10ec81881c70f8a3e2c7278bdc865718340f7822886531dfc29784710ac10c863928a9d0f0a1dfc181c54f1d0a1d6a137c021050609bc0108a7b050f0a1c54f42e984422a62141c021154509362a78f3681db093414180ec85cf070c7a34283849a0a0c149c9b31a5e29e2141c293050606d4151c1d315090a0e14183230612049c16782dd05ce03ac15142e79a5e261476b87370be617f430a8609137226ac4db839d0fae284c68942dd86460c24093800504d626f46d38ca710a228fc3fc82dd133a03ac14842dd84d6369c42a883710a61fa419183070462252c16e80e305c208440f2903113ba0cc432c8a8e85bb0c8c76b894b137a295c4af8c8f0e4e045c120811f1762040414c81dd1fe208540a28211151e27743068b00859f2a1469789b48507008414142a385221fec448829d99c61bec399429380420c8c1228b610f0e0a0e551826f9a5e26fa122ca7b0f0e3bcc3ad875d060e18fc122424d86460084126826f153e27c44dd8005191e0c240938a83036a2a74141899b01d60a3c1484283860e1c9c4a5828b05063b5c5894283953a094c00d822305050a4627b8158851f1fec3fc87e910a20494535873685172a743eb828396be) (ReplayFast.packedGroup 6 0x1c9c047c17318c1023619c833d0a921de44a789eb18c22abc39f8451136602dc2728751123a21641a58737055e17cc37940798e4e1dfc3938e8f000a323c23685490a9a01e43be80450d5a06f405a8f7880f31c9c48a894b011a09241a34027933a26f4010800508da023c0138495019227cc39f80db0f1227cc39f89bd12c21c9c03c833f067a318455782f708a2151c3bc80df10a22b2c3a787510c92139405d86f081bf0d2c80e82af02363d944ee40db933a008454e82c50696214455b8acb0e9e1fbc324865d1e0a27740fe827f01c632e459485991aa901e635f807881931c9c48a833905460c2474980df05d63fc4690859b1849023e0108a85036a24ec1a6873f10a2215c4f980371186245419c80e31cae252c170852f15ae0764623838c804f29e44ce89bd12c20084002855b004e3bbc3c482c50696214442a8acb106e03244f9873f0e9e1d4432e8f0509ca277460080e3197203c42cc8bd1011e0cfc19e8c6102922abc757408f80420b141a5885115961cfc3a786490cba27740fe85990b920d8c09e85f3032e28a452b80db10a61fa455b884f10761c9c621873f0042023c23c811f0e1211640cf8632819326741768339046e0832013ca790a9226744de89610e4e009c08489f3067a318439f8aaf05ee2a74162834b10a22b2c3a787510c92197478284e513ba07f42c0807701920a12047c73f0042039c16d82d9022a214456580db0e9e065c71a83e30f421fc432e88230fc20bf4047810a822b0d2c69482b7107d039e39f802105f61fc40be83bb022a039a17bc96102e72abc564850f02e5009e19c802685470b442df428f99d2131c2bf42378cba361c782402786120c1c76b813512c21dfc3c087230c860a9c5f38557004e028a113c4651d6d039e39f8021069a213c428885310762b2c3f480db0e9e1d4420186331b16039c08f40c1858219741a580c110a105ce3bd86ad065a147c6a8408b811624ea01bcaa316762a12010c037000a2a945ab8037000a2a940108aa705460014191803700422a9c0b982270ab61d7c11b846d154a1e444e0828f02960c3c18c89f713c231dc296840d082a303c0fe85cb0dd20a12147c005006e29f40108aa7046e156c4e0872d154a1e444d08e710a2a248414789f7061a278460682f39342259c1aa8a92851f0c8c183894b04a622d41118c0e844f1d7c54482f30a1a14741878319124227dc64589e082e700dc0028a5f06462a9411381b505ee268407584f713820a3c1488127061227dc192817285ef08dc01b82270ab61e440028aa500422a9c738875f0a2a2484002803714fa27043998bd913da2dfc52142f588a62ae2113c037000a089c55242f39ea21d7a178c1a701d6056211bc005006e08dc55242ef861a0c3c7a44237800a00dc0108aa7046e0a8e4e082839a5e2a8433a8c0e846f001401b80210eb62a9a0b9c0ed112e0a72076c0eb0f66049407581a70f661ffc400815902ba029c0b940d38a3a1a1c3ac4037846e00dc076832301a62d5c1418455092a11b44ce830f01d627cc1848e9301be1c9c6638d211fe2178c3c1852f11350a0e5ab81e9933a2a1418c87871e81034e01b8b5701a507165ba8ed70389034e11b80ed05160c8c01b834506862a1452b8a2912be021c54e828313e60bcc17a82f1061a0bbc192832713ba414c39389bd01a60a8c45d88c7117a1ecc40d8ab7119635e402a87c50f5207a41968f8d1a3e1d7c5478649056a038c17b41e9937a034c4af8a2914ae18bc66e845508ee11d40718e4f04fe07a41b68657199a1352151c9bd20a6257c5148a57086208fc3af8d090c9219cc547832d099a0ad40718cb9038e0a8c0a98e5919950a8e22a8b0f0b160bdc3f287e70c7236740d082a30f8d0bde29c82a317d10ad6170821104f604ec0ba42a382022afc1758d4703d2081452a88c8847f139411f843b0ac90a0e1918237051600dc24a846d0612037c3938368810f1e143ae875b0a2a3a1201bc32301da08dc0438037039a09164c7831904dd073639383590f0a266c4dd8319039900de19180050e4e0d643c28c8f004209141a28a8514f2295c4af899d153a0c3c18c80eb09ee26f44f989dd174e326464587fd147e0a0c01588c7117a23043d9881b156e20dc400847d02023fc48138241056a2a3a015c4f70e4e2bec2b2852f08561e0c2ab839d1ce634cc108803700560f2c1e485db0bbe1c4c25382ea8507353c21d8b6884c718043068a97204e2a3a043c323004203b411b8245068a0d0c04382ed061a001401083230e4e323c197810d000a098c137c7370bfa185c30a8609137226ac4db90271345098e3938c8f065e26ec0e6c9db02bf1cdc30d86050c220bdc6e0410d8e4e11b453c8a85153a26f44ee905301a601a4170821103ca119c087871301c20bac09d8205065a08a4320863d10321e0c3af88c3039901a665c81f502da1d7c0348efd02be153c7be40d38296034c3068d1f151d021e0028323046e1c9c647832f021a1c9c191802101da08dc122846d1dae2dd404381c585263e7a043c32301da001411b8021048a0d141a182a3010e0c8c002894b191e0714128c737049f17cc2fe86170c1226e413189b720263d2a0e2c3231dae1c9c647832f03031cdc0a2c9bb0662328c3eb832c810f2dd41918ed712960c1c3938c8f065e295c4af8a9d137a))) (q (q (ReplayFast.packedGroup 6 0x1dec36b84c7017e0f2c1b180c90e26114c23c889710b21ecc1a481250e6a08944dc85f7136d037e393832c818302ec08b8727008a02740df80c11b620a3c28683f08183045c2a383f10cd6039c2b487588177045c39385491b620cb45b18339067e02ea01dc001015a02dc54f8727018229ec38d89bf00761cba022c7270089030600080b71cda0ba205bc1a700421ccc37b8026815b1c9c00080eb02962a7405680b70a8e314406f40b78002052c0608a7901d6069c0108e85164202dc3ac86ad08a2139437882af01db0d244288ab718dd037e06083a3152e29e44b0872708da143402185471d1e1d641478a8f0ef63184324867d0dae1b6c05f89dd0af6131c1e583631652224c55d82611379030608b80ed0e4e15245b18db1067e2c8405dc50d017502b60108001034e2a8c28180eb153a037c53c8c6f112e21641a482af08aa258439380ad0d5e1df419c8c6113e6114439f86f10c923072056c001034e2a8c28180eb153a037c53c8c6f112e1ffc0ae87b3024a007c0108859069202b417884550d2204144468a2914ae257c53a8a97018203b44f9873f025a30741328405157a2e2c6b840ed8e4e322419c8f9481832a5c54e80df14ea00040d38aa30a0603ac53c8c6f112e1ffc0ae87b3024a007c0108859069202b417884550d2204144468a2914ae257c1f980c113e61cfc0968c1d1716099456f82d91579030654e80df14ea0004551850301d629e4637888d1132115423683390181037e4b08df308a22d8419c8e6d0e4e15246d88aa3000203fc5f3846501da1c24348810101be12ea076caa313e61cfc05284950a0628a452b895f034e00840a28349032e19243a98911123a20ec076828905f1065e15786f505ca067a0a2c73f0a0603ac0d38851032e1fe4565815d080a1d4a05dc4651cda152405d84e3074239cc0a140ff96c20ce44f989611be6029424a80011546140c5148a5712be03ac0d3802107e603fc38482d908ee225c42c87b30ffe03b41a4812502ba0ac400f8abc81ff0fcc5518b61067227cc4b08df3014a0cf439385491b6212540008a2914ae257c0d3802101fe104c20a8197028a0d220cfc4bb07820e820cbc73f0a0603ac010884f10a2214c41d87f90fd20be40cd8801156e05b623b8cbd08ae3c9c11e4145855e2b5408cc33713b903fe5518b61067227cc39f89611be611447368a97067a1c9c2a48db1092a140c05d8ac9147e0a8405c80ff0c9219dc54783670bf236aa07fca5701d6069c010841915aa0d8c4ee847d112e216407682b10691039e78b86bc81bf03fc25a40c98b720e4400682c8804f2dac1a6400180e6032401380010e4e037c3c280e71a5e24cc5ab8c870e6e083c30489b71372093c2ca8f8081cf1e1439389bb16ae1cdc7348a771946051454a859517a1037e39380270eba1d6c779851501ce34bc06f40e78eba14543938359067e0b743bd85550eb63bcc196866b12ba0cd2000c02701920084236872701ce1e145428a571452257c54e89bd036a09ac653834d147e213c428885310aa215c41d8829156e232c3f48815106e230c29c843100022a3c306815302322774829811b09ca14547c68561197a18bc08a81e515ae08a40788ed113e605b453c823f0a6205ce1038ab282db18bc4af8a2914ae119c0878e1301c22a5c093820b041232cc55984d105f9045608a82e08237414c306895f14521d243af86490ce61b346a3832d099a0ad407182d1023e01a47768a78823318340f7865901620cac58082711a8e36ec687806c800300044ee81fd1802342408ac16d197100063c28a9d150a10c44de853912be28a452b872708da00042728f8d0aca158431785970e2604540f29031019a119c53c823f0a6221dc559823304cd04561708f8b01c62f72000c25d044626f43c28a9d12be28a452b8961150a1c9c3a4875f1a2a30bc74384cd022a2a5c2ca862117a21c4c000846906be34ec81882131b42078c3ba829304ad0456300885f0daa1b3434a887704e207940f382e11566038c2da40e78e4e1d743ad8ef309ca145419682dd0cd619cc3bd852f150a2a744ee81b5160a3cea06fc4e5136a344c66981b50c763cec3bd88570a5e33aa064c0270f0e3bac064899c81b72e644cd40c9804e1e1c775898e8187183c1b38ee3169211f2060c7270efe31ac15440bd837a318205dc789193502de3938961008b318402240b58d5a0cb2058c601144d023e09c8bb301610236569874e804f009c55189bf050e35b201dc61b0c0a18445208a99152234c43578b9d0971009e0138b570075022e4a58d32807701e401d81d280f30084045403b931e11b401d8789041e152403c8d2f12ba02340028c8f0a9201e4697846d011e39a40d8408f8e4e15243c18005191e01e4697891503920a9c557811880f326ec01080c108da268c60b8737190e26dc2f989b903fa16540d587d8807700842368079041e2d8401d8d2f12ba023619c833d067e1c9c6308aaf016e02342878333065900ee4dd80c112661c9c2a4877b06720cf419f8c61155e0234047832d0aae1194287822717a230f46bf8581027616541b080bd018605a41c580f70075023e32186410e26119c0b482e105c6078c10a408d87ce02d203cc727004211b403c833d011a032405d894f011d02ee05d8049009a12cc2608b7f1289032649980bb867a) (ReplayFast.packedGroup 6 0x314c08682e50b0e13947c687770976038479a85651c260e4c09386c3152e174410582090dfa1bdc6598300816f01e40a5824d016e277447d90531da2084205bc079049a1c941458a85036a26f40438a9d00420b141a7885310ae230c42a8837102a21444658ced147e02dc19680bb09ca158429789150c860e3205dc75f0c7e245205bc5290fae30bc5478261065618346798a97040a1b342c38cc481631d741b584e518461dea056c5530f05029e3c28b2c80f32a8c000802f862227cc18d831d133a23ec8198339129500060028001138201e455380a7004234bc55080ad0e362f6453e802f151206d4141834d0d3226845bf8a431ce21d7c4f68f9a805f000400280a700f22a9c4e08d2f015a1c6c53e8bd91542259c236878b022e02c40178fdb152502c6002800100f22a9c053896700421e2c77589a1034e03ac399834d0e362f644288a7d005e2adc46580c3148501e60028001138202c403c8a9281633034053402f8c46112c260839d187e2eec1e785ed005e0d6a03cc0b1074a000400280a7138234bc5508079151218943c680ac816300040028c03014d02b639980a7800a000455240859ad208b41058abe80bb2b343aa40438c1e1cda01dc65519f500de582834c804737944df401f93961a1c4534001800203ac0d380210046007c05b8733069a1bec38c871b10a2214c34c8ab70fd211e440081250e6e04042f983b1006e010c1678864806f1e1c54c8a7b148213043b9401f804600045148a5712c2257c07581a7029600841a6884f10a2214c42b883b0ff22adc01b87e911862a7401d81c1150a20040928afb09f613dc0d98291020203440c1804f0a5e05745fb856508fa307c09384d300ca007c51f842b06c60174037833918c227cc06582d304ba2af416c8c6f02da0be2037c72705d61e0c2f285df0795017654e826b08560d3442887f902ba007c032804f10aa20dc4298815109e2b1c41d8a2914ae25844af8a97171626f4300885f0d86017419c8c6113e6032c169825d157a082416c8ed303960be202ec72705d61e0c1848205055627cc2e98217038e04a201dc0eb0042069c1a6885115961e1c5518db913e60ce414d40378f0a1e2401b402785921c4a011c001034e0084011802700760d3434c82ce807700040118027008600ec02e885110a61a6446587e9102a254c393806f16821abc735833d18c226d46b98a37172e188c22782af059a1bac4ea86490cea29fc4fc81ef04f100ee0d3802100762a0a037c00100ba1a6454087190e6a18144da405d8002069c010834c808702dc0d38021150e00ee34c834c804f00040a58023038203ac0d3802112c22a1427b80270e4e00ec35f834d10a2214c42a88570ff21fa441b88c302ba04945fb8afb0aca01941358329009e28fc297842b18c21dec0658693137a0b4c13189ae807700040118a8509ee03ac0d38021007629e40768023153a000401380430cfa046201dca9d0002008c54284f71452295c4b0895f01d6069c01084951be6029401d8349109e2144429883b0ff22adc3f4829102ba307c23e8801024e05f406884010052042c3ee87bd00de07444f98339061100ee0008023004e2a74393803b0ef6010c36d86d707c226f2021c00100461d6c013403b8002008c01383031539009e54280eb00422a8c01b88512089008e00080eb034e008401d80271a5e0d34399885110a61bec38d87f9156e1fa423c83fd1002049439b80230c2a18241ba885d10c61f6c3dc805d010a029c08580d102a9009e02180010076009c07581a7029600840568a7908aa02c4272826b15720d22058c00100761d7401340ad8e4e15243bd86b51ec61c9c2a4877b0d6a25845b18c6106720cfc05680c917cd02b63ac86490a9234140698447151e27742bd82c109820d2451f88510c160d9c7864043800200ec07581a7004202b453c804309ca09ac076404381760cf40568a7514f22a5c000803b004e1afc39387590c9202c40218cf10ef5010e324896118c2029422a8a2914ae257c2ad800101d6069c010852f0a8e339c7438be7020e2a3c31786730c7a17d41d989dd00860b04277850106922c3c43f88550d3a221441b86ce8163258405d8c61014a0cf40568a7908aa29d454b8a2912be000401d80270d7e1c9c07581a700420fa468280d30aae2a3c4ee877b07660b04297834919ce21444298105156e232c3f48b2901623a5c092837103d61eda05dc00100760e0401340ad800200ec01386bf0e4e15245b1877b067a155c1f7837880871c9c4ee82c106920bd43894027804e34bc05b89be804f03ac0d380211546140c1a6802710a21cfc55b89f318de0ce4084403b8e4e000407580ad0076010c05d8a770e36030406f80e709ca14346038d4b0be61ad4509877b072614bc70140e78eba00ea06fc0ad0076010c05d8a770e3634145af8734818302ec53b8a95180e18144dd40bb8e4e00040d3814b0a922d8c3bd833f067202ec35a80c11a961434064c46509c6050c73985e117a103065b1833913e2257463085490042341428e80d3088e2a342bd89db098228f40a689ba81772d8c19e87270a921dec54a85570e320cc439a404380761c9c08b80430d5e1dec2a38eb301bd010e000814b007602ec08b80ad0e4e03ac0d3802108da29d41d180c108a2039c06f850d0086151c3ac857b1592)) (q (ReplayFast.packedGroup 6 0x2ee39987370e362d2c3088a72816f03ec615848f097e009a053c33f067a0ce407d80bb014e00d41c783e707d2149420781750292004400a82a11f6a080a053c33d014e2abc4b08c630e6d029e0538efb01760b9419f80fb0e4e070c61c809702c22c7469940a781760b8c19e83390646066407d87270406029c00981db155e30e4289852500321c4c22f839f195629d405b40bb867a0ce4191819901f61c9c004800d007207ec55780bb1872029c22f85130a4a003c70980d398ca1cda065c72705c6366410b40bb804e132406480bb0385032623084630e4e027419f818d01a20d7c3c180f91f5502ee264839f004e118423181990e4e025c04d809906be155408981fb01f2003c05d8cab0d6a298205dc72714ea085c66382eb0646029c05bcc650e69029e50589bd147e260454789f3029a2772013c0fb15ba009c264900e804f02dc06881c30136085c06380bf0e4e029c0138a7507462b7407d80bb02c2144c29280c9019602a41e581fb022617cc66387130b0e1cc450589bd15462a3c4f9903313ba1cfc6e540d18e4e028419f818914a1032e7978add040602ec06485250a26058439380b714ea0e8c07d8099018e029c1e580a90be61cc456b40c98a4a144c0b080b715ba03ec39380390186070c053809701520d6a061c09d02660d6a05dc727016e009c56e80fb091a12441e183c506ee00e453a87270e2601ac16486410c8a24543998a0b137a23ac4c08aa3150a2a3c4f98133126e070c54e80c50ddd009e29380270ebd02de07d87271c2602dc2648e28816f1c9c7098add01f602dc05d85130a4a3de47d48be701831c6c5e340bb9c26124401c837700d70cb403581c3012e018c09d835a816f26cc5ab89bc8163236c45b88ad1c1e23aa054c727163a005c17287130c821e0a053c55507de0dea047c3e7071e16f4389408b88c611840a44087889a263203ec45f097a2c2a03dc461065901e63438f90809f0e0c2e1403d9ede19d47ac8ae3090900ae7598f688047197402e8f3a804312f46eb400180460004002802113ee0c44186830f154e2784015803d17c2270439987370e2a1844179403d805600140118001004227dc1888aa705de156c02788728043008c0108005007a26840d380eb00f22a245528699069e270414e88970f66087c0924079800a008c000803d13420c74553831913c22dec5508aa5009f34bc4e0403d800a008c01e8aa7138200ac0278d2f154239c4399873716ae2dfc5ec861114fa290c54989ed1f3606e2027c005004600f455389c10056156c69a8eea807b00ac002802300020c6c4f08305007a300460a403d81ee03c445a402b800a2a94011c001007a013c50e80230056029c000807b061e036a035c551026d013e0118001007a00ac027807904dd013e0118001007a00ac02789bb02be01aa03cc30d0151013e3c28f890eb61454335804f061a27a2035c9f1061a276a01ec0010046001419c8c8f005611b401e824508da00040158023000a0ce464781cd007b0ce439383590f0e252c058825106723b5c39383590f0a0602011c001007a008c03589f5061e267a035c31d06222622011c001007a00ac0108079133e069c18c89df06721ff418489bf1a5e2a7c0358a870d320d3c157832106721c9c4cf89631b8a1abc011838d04322e3c520819312de325c311905b014501e60158001063a263a035c33919321c9c3c48b610efa1abc10d403d807a01e4000814b005626fc6978a9f00d61cda03cc001007a00ac18889e70e6d01c60bc883e80d31e4c3be403d807a1c9c034805f060a001419c8c8f011501a6393800100f200ac236806905c20ce448a8b7512963b5c0ec8d33188e00cc3be87930e6e17cc038817718b614ac63c8255081206da038cc470386026c06380c504aa320c377406980022d940da83390002052c07880f700d2038c015802108da0c1c04381e103ba040403e87b506360ae44df406382ea02e40b8403d807a0c1402f808f00c61c9c69940638092012c663403d8e4e000403c800508da00f4031851f0a1e02dc196403d80f2156c19c891516ea00f476b8071188e0c6c3c185490261018e000807908da03dc0788d3300c60ce4043c3071dae078475c4063800201e407b80f11a660ce42a48087155e3ce45b0830706121e24129813502c60b4c19680a3088e018a034c069034502de07b80f102ca3b94699408786760c1c153878280f30044004801312c601a618d88a8809f32bc65f866b13b500ae03c8001004226f4034899d034e0c3c075831913e6277405381e9153a13dc1628ced09b60d3c51f810110a2214c42b8ab70fd2230c23e812515f615941b1804f0a5e10ac19c802b0e4e0774037821a80570ce464587fd12c21c940ee802a80d326f45148a5712be01e4000802108da0a2c0438a85153a06d41628ced069e28fc428885310aa215c46587e9102a20dc4618539086201a453c8727016227cc18689dd04c6054c05b84e5022a3e3411f856103ca2b5c3178531045203340b940b7810e2a74684811b151d02c63938339038901a603c80010e920a2c54281b5010e2a7401089bd058a0d3c42b88c30862214c3f4853910aa20dc40a88511196213c563883b19da28fc514895f08da125439280b1016e27cc18689dd04c601a40a982e103ca2b5c0fe8229019a119c54787130236) (ReplayFast.packedGroup 6 0x26f400580fb02960d8c01380630072011454e806713ba075477d8add00be102c047846309861232033c60d058a025403281768073009c07d800b1b7e018c03e872715ba05c40bb803904063a4c01a81d7010e0baa031c3630086006c5478a0b154600bc4c089bd150a018c033846300d60e6c4ee406b83de19842b88da90dfe214446585b080cf010c00d8a85151e26045518a0b137a002c07d848d015e13244f9837f06ee0f1439f80770ae22772031c00b01f6117c24684bf006a05da013c04300362a3c4c08aa312c2282c4de800b01f6009c22f807d091a02bc54284bf13e624dc39f8a9d0ae2277477d805f01860e3c0e1812107d2026c12d40278086006c4b0800b0e4e03ec031801508c61234013856d037a15dc630877e80c7010c00d80e115ba25843938ad70816075c66382eb017a036a021c00b0e4e03ec56e875f008601ec03386730c7a18fc389891508be118c04080e100d600e4101801303ae0bac19f806318c101ae07d800b15ba01ec3af80670ce61c9c31e87130c7e2454040846308be010c3ae878700d630e2040c17102ee022c019808080cf1c9c033832c80f71c9c00580430eba1e1c3af80fb125e103c20b845f08c630e40bb806b816e01ba033c7270016010c3ae87870ebe2b747c480fb07ce11845d5868b199e00e413d806b02ed010e56e80fb0fae345403d8df080371c9c07d80431dce02b400d859903f2019c389845f08c20304050806901a502fe2e480bf0b8d01a61be8c2b00d1028607d872700161c4c230845f07060cb42e485c70cee02fc61587930efa1dfc67880a10aa903062cc87271752084c1cf81e3195617c41538256817f30e431587890dae1df2033c043003607e42cc8ee7015a0cf417181e304ae18fc5f9813c8037010c77380ad00ce1d8c05d8011001201344b18933191e24f445489e50646407439f885115961d3c734865d11b6313c00d40bb80161c9c07d80bb092212344a1837d07120d6c1c1813b163a138c0878547099102ee3938463044634ca056c76306722b744a580af0446323c054c1f906bd023e03e800b0e4e03ec05484911616023c01a80c302ea05dc7498149037a029c2bb856d0022028c71d82ea8153002c39380fb0ec6118c2308d33013a323c0a480a702e1010e021807d015202c40bf40a980fa1c9c07d8c2b06ee130c585846101520cb2021c0ad08be002c07d848d097e02c44db8043135502d615c823481633dd439b40af801603ec248876306722b74690894b191e00e457040ad815e002c07d8491091a13241bf8377078a02b403bc00b01f6124477d8add004e030c0b8817700ee09d448a825d0e4e1c4c05883ef02762b0c5f7816907d6239447e88ef116e27941cc89370d5e006a058c7270aaa052419680110c8231843c140af80161c9c07d846308c202b477d805f1a6601240258097013a331c0e18bd680cf019c50689c5062a278a056c0df0e661bdc38d8a7114e629ec4e989b30ae225da054c7370e6602ec2f98a1314e901a639385c90cd218ec3c98eb4805b384c196400b8a4a144c28d852709ca1c9c07d8add005a117c6678069001600440998017021e384c4a18b1d0e2602a410181670c7a1904322852f05020b343c98ef70efa0c8c39b8a0b13022a14551802f036a00da034c7270a4a2b74016845f199e144c1968e13128601a4058402d95ba03ec393802d013a0cfc05a818d032606540b78b1d05d600cc41e402d8a262b742928727065a00b411181f91286118c8188b5711c500b639385130a36155405a82e3067214941968add0a4e02a40168efb03b2076c06d80ad0d5a1ad477b8a750e6902b6323877b05ae1b942f48156805b00b405640a98e4e1494289832d0a36149c23180a90e261e4c320877a815b23ac45688b70182238a016c0fb15ba1494289851b0a4e1c9c0058009007207ec007802d006601a4056847f015e155405a833918c2036c7a380c7014e02ec1e440b58a26146c05a40af8e4e028419f8b75019205bc5e5819301960baa056c5130a361c9c07d8713004e1904322816f122a05247f681930f0501a62928513001e2b740198009001603ec28d872708be1c4c3208645122a01a463080ad05cd01a656e803901f6117c24784bf0016026407d8add0a4a144c28d85270e4e003c0198e130e2618a431e86410c8a24547a380c5018e029c37780688153149428980170e4e118c38986450c7a0054008800b01f62b74054820302ce02ba05bc0bf002a118c05b40bf81f630ac19f8339017e070c068849100c7022c03140d18e4e11fc56e8ccf004d02fe07d8c2b0926149c0b582e70f2602fc06383d10792188c1d1406f81a201ba05ac783016a1dfa068c0fb18561c9c0c48187031a0bac07587830efe02d407380d10f262b743af817503ae09ec3e540d181321abc37086df01a20f2c0068046816b149c29280b50f2503ae230851309c501be07380e101f630ac0e180bf018e0f2c037855508c2135c248406f8e4e01bc31387830dbe1dfa037c0c7017e01ba073c0e101f630ac1d180ed01ce37ec05b84611c0a1792073c3a301da039c02680fb1856062c19c8c61017203ac2938bab029205d2076cba903f208041ae40eb8176036a073cefb00be0d72070c1890225037e50089a70182281206dca0b137a26045428a8f13e62774551873f0ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x20a0ddc1bb010508d62a2808284671434041422f8a16020a116c4bd010508a62ba8082844f114404142258896020a111c54d0105087e2a38082843b1524041421b888a020a10cc5170105085e28e8082842b1e2404142138a36020a0dec1bd0105083e2908082841b159c04142078a32020a101c78b010507ae3c3808283d3130c04141e182122e920efc66f16e1077600c8017001e22920ebc1d712e5076e30a872e83af000452241d3883a10842e841c981fa40ba041ca8504422a1404189b5150a176454481c903a604dc07c8021007a25e4501800114ca05940e5871283ab189459b407187ea0dcc038843e83a70b3c54141d197a20e0a0e6c599032d072e23180090901059607680f502c907265bf8a36828b19d40a241c5813a1dea08dc4bf0235070e07f81c181ce1c4a0cec327033a0d320dcc77d0dda05f20c8c01504920c140c8401b81ce0baa004c009003502560048094836f0024205416b801205aa0d9c0090ee105960048164836300247e541ab80123a6a0d1c0091215067e004835a832f00241b0418b80120fb20c4c00906bd060e004894883030024150417d801231820bdc009059905ce0048b5281470024051404180822e4a0b7c4bf096100b6475800906be0f941f587330e2a1c64016416d8e2e000a088c5cd022102be2e681de80fb01f4057402d805a02ba037c06f015d029e05380ae811f173404740ed81da02ba0b5c2a5015d05a65d080ae82cf173416441659e3a02ba0b1cd4d015d05862e6901e82bf384c057415d8b9a29d20abc5cd1f1d05562f680ae82a73714057414d9bf602ba0a4c9ed015d05165ff80ae827b2d040574137989e02ba09acda3015d04ce50980ae826331d40574129987a02ba090cba9015d046e59f80ae8233084c0574117873a02ba08ac6b1015d044e35b80ae821b1ad405741098d5602ba07fc59d015d03e639180ae81ef1ca405740eb8b9a18a2073c72b015d037e31080ae81b7188c05740d38b9a085a068c5cd0aad032e2f880ae818b17ac057409f8bce02ba04ec6af015d025e2ee80ae809b1734561404b8b9a1682024c59b015d00f62ca80ae806317341d1402f8b9a0e82010c61f015d004e2e6862a802307f42cb8fba8013031406582ed013e0274025804900121d8c01840099266004c008800912c2008445a802f0f0a257430b8096805f004c004801111ca00f40178904807b24cc01089610026002400888b5009a03444ab80970be6185c631830b007a2572068c9610c22025e39b896080630d04175402f800224aa010c021129e2d5c4b0402192c6032c176809f013a025c026804b00260024024801105d600c4191896111ca0d040008a470042002c47e802f1189032e04f809d012e24e4024804b198e259c00980110012001447240c98e2a1cca062c9610e5602bc734893281873e845fb40c1858a369a05fc7850eb102f63128b708177197451840af940e02f454b80af152e26e405f872701762a044ac80c50182030c07e80f51ed6236a060c71108c6117c00d8a750181030e4a180c2818b130c5bf8a3a81871234247850b0705030639885f3166e3192057c0af137102fe3338a9681772a5c5d18a07153602ec05f8a9b12fa00045348a970e4e25644dc8d2f152a1cdc2f98c650c222a2c33a803d06fa04f45b88fcb1ba902fe5038a97153225f40008a690072002c4cc40bb940e02ec53489b9152e002c4cc897d00722a643c28d2f152900e601c802f805e411205dc0bb140d02f653480bb800225f205bcef91aed02ae40d8859069608a4117817b052a02aa059cacb119607bc01340af981a2a2a056c8cb15962f02054cba3141e1ccc38c871b140e28045bf873713f6184430b839d140a313c50440a78e46384a050c4fd00ed026e80286611d9502561bf83771ee1023e4d38a0b140e383c502408b8e22167c13b40878cc609c420085b281031a7410585d680fb1abc75d407b8c0e327203bc65d063e1d52038c861110d01be3948dfc80d31a542c74067835e0c641a8406387ce0fbc345405f87ce0fbc3474045857a0caa021c6131b8500e601c825d063a00bc6d3828d09fa2e8c0da87330e6e2d5c37b8c351d12247448d841f030a1ecc4618d250aca02cc36482cb0f921e9c5bf88b31106087201cc31d005e369c14684fd174606d401c82bf0e662d5c37e86f7186a3a24488891d083e061441d87b30ffe34943e48bb11166150c26982ff04be056a01cc31d005e369c14689cd063a00bc6d384fd036a1ccc39b8b57186a247448d87b3118615944d180b3044a08e403880e5024900be4288acb186a1cca013c661176d006e10080a88017010c00d89811452295c4b08a0b137a1c9c23680271dce02b405d89dd0b3207e415c871308a6117c13980c1152e29d4005836306fa28fc80f805b072a0edc43588751132206c2518809045a04040428205014a3184175400b804e3b9c05680430036258405d81f901f61c9c00585990e26117c06084610b9200bc05f8069014100be19e82e303c618fc12b402795ba010c00d800b01f6009c24884630736118422f8961005e00e461c80db067201ba01cc0fb0016010c00d8961004e124422f846308c200bc2498727185615b42bb80a70efd00be393817102ee3a4c019835f03ae331c175833f0291009e021801b151e282c551802f12c2) (ReplayFast.packedGroup 6 0xaa601e81c0849f11840e041f78406340a008c011011104be33c80888237226412740ff8c223dd408b8a7281af03fc38884bf023604bc06b401783ee0222007c019001e005c1ae42a7800225ea061c1b5058a030a132c225042a08e2105c2b30416099469342a589fa06bc67d42a382ca071c18942a18cc209aa0dcc22d15c9062e07c809d0371032e388870f08be118c23080090b8a17241c1837d0712062c1cf80130232032c64f429f81fe04640738135050d0a765168cc8853710e436a429989fa2cc214ac37f01fa123a11fc4df032608fa149c45f045a1232084c1e902110076000801c8197190c06541038e761cf408142919d26006a147c5cf1c110a361168e1684ff085409840898112272c4ee8b7f134503de0f58250811302244e889dd01ee0a3c38c871b13a6117c25f828c836706cc13f8492851f1ccc4ee40f79346277404489d112d603dc4c3800b02ad03de4d189df138a02244e8896b051e274c4ee8039052203dc69789da852339a44ee428f96ae2772146c0e7051a148c288815f139d0a360e181b285170e542b984a3049e05b40838e5a851314442308b44831f063c27140918122138a02fcbab00bd0a1e1cf80ca850b06dc24942838e0e1bfc17d428189ae08fa0c4c463031105f60be877e84ff118c1bf8188846f07a4112823684f3089437541f183e2330a13bc2070eb101c641b8abb0b6601c436a4275936229b46ac816f82de29b2132cac100f505be132816f12e909be10f81c482df29b44d8815702de09bc35f8b5714c509be4d88a67181a29b2135c3151561029e14c80a684cf0c9c6f742658e32399c4d8425f863a2fc212dc17b0de105be5bf8a3482af055c5d1816f0e661c6c39b8b7f14fa17cc3088a43097e045c1858a9282df2e8c12d8a6e821311841178aa881ef117c07b811702de036c08441578c0a055c39a4159825603940ac425b8002283a0e2c0f90389077e1be81df1756005a12ac37310c2040a129c16b00dd02ae3ce80d880eb01d4055423580ea30ea0eec07519f1021603a808483b701d455941d380ea0a7a0e8c075107d061e03a8fe6830301d4587416d80ea21fa0b2c0751101058e03a87a8826701d43e2412980ea1e9a081c07510f5036603a87a2814f01d45d840038006282a049c0170032003c016409189c21c4a044c96b0002271203ac16314ae01d40948a5b07ba0f6c1e980930122022420f87330dee1c5c52f800b0f863a244fe40758252296c03a8a5707ba0f6c1e9809301220224210841b13fa036452f821514a609540ed81330dee1c6438d810308be002c0b687c3014e0c7479e8a4c814f117c053803d03a104ce03a80d914be085452981db0e62295a06cc13314ae0f741ed83d30126024404489ad0c2203646bd4133972a295a03aca570266293403a86111359042611281e9046a045c0a48095078d01d603a81090e5d04ce03a8a57026628cc0aa8e69135904ce129810987ba0f6c1e980930122022438b871b0266297a03ac1811466059412a807514ae086c0848a5f030e07746d880f90e4a0934524418788c208bc11e848d018e138c07d8187037d060603a816504aa086c112837d0c4a08e45cd822f03b904265ca89ad01b3181430d8155146501d652b8a4d00ea162412a812907ba0f6c1e980930122022438c85f703a6236449280d914be0424519824d005e040c22f8e74821304a403a8719149a17dc2c481d311b2249406c8a5f11ae232c0b282550436296c1128239010608bc0ee86ad0f02060463989cd200a26b203ac12914b6059412a821b04b6036c1128a570472020c272822f03ba108c0a481090302292437587810e36192452f873900ea036212dca33149a09540b28a570c1e086c1ee83db07a6024c048808904b6040c07b825f04c7117c6ef425f82ca095410d822f03ba36c45ca8a5e8437086c10c823884b7096c52b4255845a07a452b8a4904aa28ca12dc71b1901095638d82538e5e186c4d6416594a6059452b8a490e36076c397415581be05520edc1db149a182452b41db83b617f452b41db8be605545198619135905560f4815483af037c01e8b7082cb294c0b289fc82db122c10c822f014e07720b2ca5708be059452f816d172a2c7c30a81d701ee05bc519416594ae08b43928ae502ca075e2fe8615022e28ca0b2c73714ad031e11e80c70471058e0eb89fc825326b452b87370252181452b4133843a040a094c25314be03e40998a3307ba0f6c1e980930122022420f8a5702c61c6c08189fd02ca291422f800b00de04a43e1803d03620b848078973045a26b40d3805b1eea1a7a0b1c1331466058c12a8ef30eb61d7428881dd0cd6076a12ac1331466094c52f8785166a294a0b1c25314be04cc51981630f0a076a0b1c3dd0112024c1e983db012204cc5198c811af6058c0edc1db14a504ce52b80e717e604cc129cba314ad05960b289fc826727f409981d682cb00044b941338266297a0aac165061504ce52b825307ba0f6c1e98093012202245ab8103022e117c0aa8ae5026606cc0d884d7012a123a129c4bf16ae2922128c2070eb901ae18d806a809f0f9c02740238636008a0cec30f0339093e3908f22849b1c845ea40818c020202124c31b1b51055e38e8156848b156c264423f8ab61552041c583010508f62bf8082847315ec04142378b0a)) (q (ReplayFast.packedGroup 6 0x45054195842a077c14b418f832a063a02cc059057606b20c1c45f045a07ac10b81d70305036e06d8278855708bc3f1426382fa1f8a12dc21d051102be10e825b015e0c1a12dc21d0251071622f825b04c5034614b80d1051501a61ca8899158e01a40e2424d859e02220dfc24d013905d612180a28297052c0df407f829601fa0a3c14b028d050e0a5814280e705d4039417182e201ca0ddc1bb00e506f60de8072841f083c03942a58a4e01ca078c0f100e50a862928072827704ec0394139827201ca094c78302510a5e3bd812885171dfc09442898efa04a2143c7810251088e1118128821b0434094427f8aa204a2137c33b025109a619e812884cb0cfc09442558a9e04a2089c1130251090e359812884831ab4094409d813a04a210fc7790251084e3c2812881f303e409441eb8e4a04a20efc7270251075e25f8aee83ab0d4c19041c58e420a2a0e0c31d0549050618c814081ab041406a41b18e420c0a00ec611003903fe30280fe822f00f408b41ab831206aa0c5c597038905be7ba81c082c31394109818b0ea9055601e8155050d055e10c809282a7087c0944137845e024a090cd390f5e0b14060860d1bea35ac03840bd8a460be2052c1eb0251011e0ab8121008e02940b0813700de0e7a052c0bd02de3ec2023c12102a61afc4c085f314521c34388803d0b32165c0d8860302c200dc027837d14f200c424884e51bba2a8c50581b504920c6c42888571596230c3aa85650ac219243298665085614c42e58fcd07960774052804682df0754818872711cd04860ab85f3153a05bc3008121039e00f407c811703ae40c40fe818901e624bc0ef894305b5054e2f9815305da0df40b041858d2a1a7465a414f830a053c120421d867204a20e8c05b17b6048c06781d0842b0854094404f821207a41be82250c4a400c5cd800f009e1c440b54217843a04a2059ca0b0636016c50f80b31025083616f848c840704a454e8eef04de3eca075ca9d013204a4777822701121bd4075809c82ef05dc03941f792f618344bf41e1a062327c47541cf8b3207e459b40d781ae01ba0e2c2d703fd070651f8613151d05be51f86191539055e0ab816f1415055e0b7815712d9062e18e807282fb144c039416f800a04a20b5c219175904f62c88ffc82631afc0018eee822b1bd437880eb0229023e047812901f72e8c00140bf8c0a301a054c5f70c0a26da047c08f0152085c05f40f7934e00044d840a981ee02a404940f7811e08cc05f408f811e02a4101867b01f604c44ff821f01ed03ee33d8675011e02a407d809304060a2409ac13504e903ee0548265012503de06380f6811f02a4047821f01f619ec04940fb811e083405f40f78e4e05f2047c0f70406071407d808e81ef03dc09ac001056903de07b8274826308cc10b89fe81f702a410181f706020bfa054c2031d6501f650580a9134d017e07d80728017002c1ea8128801726fc4d38969137a000401c800a806f117c25f8ece802f0df40848016801726c40058072803b182430785f7137626ac073801d137e2e8c094821500fa0ca401b89a5055e0a8448e8859137e389419182ab02fd007630489bb0c1e17dc2f985a30406007201bc22504fd00764d3801d056a0004584816e803b01cc05b89a701ce26ac00e816f0eb619ac33d8037065a144423081c1038605ac18f805f078600140988128806f039c4de866b0cf61b7419681350a220c7c616817e803b02dc18c80e71356007401b8129044a062c0e281e10cf6087c196403789ee073c094813d038a269c191852f035e00da0e7c01d134d066e109807282530c144c140e59bda3162022c2bd00ce215441b8853102a214446588290ff20c6400081ef0c1a19645118d6b010e16cc02282b704d233041b98297039e18dc42e879504aa207409480e509d6066c12143298bee182404e89ba862f0c5c55843218aca15841fa853104a906462308190863f03d407e802c85970c6c05940b785961d6a00bc017016d0c5607a82f286270414072811e860b2a940ab89c08607181c705424b8b3e092c32343018d02085c3ac42ff846627fa17ec1fd05921722153c2a714cd0bee16f8490832307240c8818885bf0b7417d82e080770b1401d41f585be07ec0fa8189201d074e083836503a50bee0fd8188854f0a9c502425d83ea06da12dc40f0826122a02fc25d00bd018e12e80628113096c04442f9964e02220ffc1ff011107260e4808883230644044415382a6022217bc25d15890afe15f808880f301e4044414184ba0502108c21101110bd656b808885e7300404442f199320222177c25d18490bb6642808885d3097467042e792de02220bdc17b01110b96645808885bb2d3c044424b8496022216dc25d0d1909ee13d808885b319cc04442d78ce20222169c25d0d1d095e12e825685a31a14044425984ba0962167c66d01110b3633f8088859719f404442c98d0602220fac1f5011107ee0fd8088855b01546a940d1855a034215fc59f1929035616d812b01ca117406a88a30945091e123808884fb09f404442658466087c13240b7816e022215bc2bd1c0d0ad64c08007800e1cca158cc6d01110aae10a821d0f0107f60fe8088822f080406f8bc4800f1cdc0038c2112fd001e38d89770e32001c08b89710c3625a2003c71713061c6409b800712f5) (ReplayFast.packedGroup 6 0xc440da8bb51852023415982c3123a245c19380d9103623346a385ad0f3a162411a81f080c7087409c83088067161c2c480f90e25009e4b48005181a260200fc219045e2f9a00ec01d137a001400f8215182e26ea00fc01d137a009c4b480f7000a305c4dd808902fd00760138005006602dc236801d056a069c041801f0632019405c800508da0ad40d3831900ca01d4047820704ee018c052845f045a07140458c48814b18446038a7680eb00143088a9f01120aba00fc083003a007c05282152059007e041801d016e009c1288d2f153e022453d8075048206fc058801e80eb007405b8251010634bc03a8a9e8173029410a8a9e8107007405b80719546029412840658cb2183415c81ef06ae0d4402a805b00a201c442a401d800a30340138033063a02dc00280b91302069c77780bf05722a7404481df003a17ec2c490051192234c563885906920c8c14486930482020a00ec0b7004e00cc00280b91dde2a74044831d017e260404e829f063e019417081e901b60bdc00e8284817f3bbc01380331302069c4af80b7000a2a740448a79017e162403a8693048202c42fd8a3f018e06c415982c311be23743d9883901c102c60f4822501620322070c05b072a3fec09181d3077101d60ef80750511031e7778a9d011229e44c081a7018e0c8c13282690692028c4278227158e01d43498241043e06c451f81e90193086c09b823880eb09a413280a3044e01d40a98194818f3bbc54e808903be26040d382890d26090404188df0f66206c04a8a3f051602c60a981570161025602d86c100f5020e0ae8a7903be2a7477781b10ba628fc10281e9044a0bac04a80f519de03841118082812b07a41558093012a086424940bf9dde2a740ef8203013a036c144826504d205ec07580a281730c743068655130239dc42888cb15960b2c5db831703ca27cc170821d015902de09a8032803f29043ad875d0466007a059c243016d02c611b8225031a052c0a980b900ea09040498095059a1062044c2170306117c116821b0112024c117818f047a031c0a540898482096a03ac24d0562024a01ac21d05e100ce0028c0d1415009e0028027134e25a407b819b00be0a4c4de89b30e360b5c0138969137a03dc0cd805f052626cc38d8005006a0982013c005181a02c45518075004e04c40d6898104ea066c0198065800a05bc0598a3e806708dc0dd81bd0146090c1694027941601d401382751302017c0cd831b000a198415c81ef00ca27cc0198199037606f41a880a310a209bc41487f3060d019618d866103de09ac48e891910b2048454e40338636001433082b903de05dc170806505ee00cc138882d005a20a439f81d910a227cc18383232039009e002800103ee009a01ac2150336017c106803505be07a411481bb037a10440ba8088816f09a41434075800a303405881ad00ea09d4098819b00be083401a82df03d208a40dd81bd08220452058c0a5041e1d7203ac005035a09d40cd8a0b00be083417082fb13022a7478281e903ca0d8c30682c50b66380451f4027863607bc15c807511a62474013407590b201d41a840af843a0b92054c23f015d00160028a04806b017c05f819b05f607a401a4049886a0a72002ca8f054e00144db8b7f14722d5c53984bf1cd2094a002c005045e08647d480c917460a5422f87130092321c320887d04b500164db80b109ca02dc4bd81af1fd2215c46180391522001439b856103be328c054852f04260ada058c0b712f60a9c4db8a8f01fe08ac272819b02fa0a840118e691f522a3439980b1029207ea115ca8f136e0a9c11580b10e6630b40fdc71b14e503fe4db8a8f054e2a4400282a50eba084c07f40b7951e02dc4db80ff9a5e2a3205bca8f054e02dc11582e103f60b7c4db82cf04c6123c75880950e661cdc38a87190e3617cc07f8168859f2a3c15382cf097e0a52167c9b7151e2dfc51c42bd9a52074208ac0a302f6045214acb5714e502de4bd8a8f016e00e44db82a7052a29cc15e8717037203fc39b42bd8e662a3a14acb57151d091e1378246816f2a4400280b7151a26dc6978a8e8457017c1534073827601ca05bc213016d022e22f84bf052a022c0d5410b82161e741ca8209027a08aa15dc62506fa0bb215bc09d052d039616080e51e75091e123830684f30a9402f8c2c84c31cc430489ba82e3162c2d840bf80be066c10640ad85e20c7a01ac03502ed026e09c8170803b00745d1809a80bb000413a401d84f2085412d82b70136104c32484e5011e0aec02e8a7b1ef229cc1678a0106361d5448b88cd1366007413080ac80bb0aec15e82cf01361c6c16d805d017e026a02ec215059e026c32484e5011e03e4144832305d218445488a050636017480e42e98e62026a16dc09b0e3626dc4d382d7803a1cc2169c1df04d20a2215ec41301250aee209866901250ade26b8194855f301c53d425b842e07ac14b40ad811e104c169863b042a192427280f9052e0a2410b832305d229cc0568851203a28020dcc21703d606e204dc41302620abc5f3863b0006026c0ef825a8137023c55182af1f66282c18d80031f622a3c2098be70c7604c432484e513e61cfc3a9891d10b226f404d82b901f20a241918349130206b40d3819b04e90abe00184d7032a09e631d8413012608bc13a81ad1746088404e41ad9302))) (q (q (ReplayFast.packedGroup 6 0x124438784910e2211840c480b1019601541964001801200040d68a6c8003002413a807d0002001a005c0f10135002600580e7007a0024028806b049e0cb2004c0d708c6029c004809c803302e405880bf017203043af819f09120b72005c00b013226fc5208b7f1545002e07d80dd00420264073803d01b6019408c81e30462037c0058a0b137a26040238a9d147e0184162865d00b6039407081a71cee2144429885510522b2c3f4883704da1d5436681510d26047406381010305002e01e80dd00ca046406f802101ce002c00c810d00de031a00cc119007a01940f180dd01ce00640448219051a031c0898257043a3d340a640e180be030a06fc2bf0125037601e824e81b70c7c170806701b5002e04c800b1eb61cda049c0890126015402440af85c2118c00440998132031405780db8312035a001c1cd0005036615d800281af0aa400140cd82d6000a065c18b0005013e0278002819307840014047808e000a063c155000503160e7800281873b7c00140c1862a000a01bc0370005005e00b8002817f0bf400140bd9f62000a05cc2c9000502de0fe8002816307fc00140118022000a014c02903e502be08b800281533dac00140a78196000a052c1090005028e0e58002813f2e6c001409d828a000a01ec03d0005026606f8002812f3cac00140098012000a048cfa50005023e6bb8002811b0c2c001406180c2000a045d031000502261c18002810f3c0c001408385e6000a03fce87000501e66e6800280eb340c0014073994a000a036c943000501ae337800280cf0804001406583f2000a031c62500050156168800280a31a04001404d8b82000a025c389000501262e48002808b172c00140438b6e000a01fc599000500ee2cb8002807304bc001403586fa000a010c00301f200f4010809d013e01bc389839f08c603b2019c153045e1184048402d800607f4015c05f05c100a62d18002804f033c077402582e604e4016401d835603f40d94005858e0a6a001c0051746000c002401b89fa0c743aa400d854205f40494005800a006c00682b501ee00944dd82130039009660b89bc803b227c3ad8ef3203500360068c0d0009003615a801b1416000413a800d004a00ac54e401583be3774019824104ca0a22006c2b5141600740da801b000a1834162800d03de196400a831900ce0d5c428803f119601141a985b2802b282c32c860d058a07bc02486bf000209d4152875f147e077c13c8027061a27cc10e801501520c22013c6590c1a0b140f78049036a00040134015843a320c183830905de0a42006ca0b058a001430686bf056a000413a801b003a00a405e803b04e629e462480390222010c3af82d900f2059c0268255002a003401a84e30286026416a807f04f9010e0ef84e50a223774057859f13e60c7c18782110186043c51f8b1d03ae064c0a3403b856a282c4af8a29000209d400d81df00520b14002860d003a06d401c803b0ebe192416c8079099a1184389804b05ba038c01a89f3061e2bc442988550fd220dc08f810710bd00ee4af8a29058a06d42728ddd0c5e02bc4f9830f15e22144429885510ae1fe43f488c302b203a455584fb1a7e15842b281db0a6e33341048185064a08ec3e940399416257c000827503be06d401c875f0c9201e423081c3063e0bec170836303ca16cc46988d1119a21643d988c311f20d441a786cd17220c3c0a780a6807337740af848305bd00ce6ee828104820a5a014c0bd054a017c17d875f05c20b6413d825d00e6024a012c2131539006e00e800b00360092013c0c1180a214402a80511052232c13885b3010e32ec0364025800a3034551401b804e0074002807d0052006c15c86610381006e0008275003a00e427e81b5000a0c7401d895f14522a740ef801b13e630dc48e891b10b2230c12f8d39033a349c1918025006617ec04e81290a5e06a2012c1330f7a30dc48e87ff063a13f4328865f030204b40ad8025142100ce0da84fd063a30dc48e87ff02b22164693803912be34e40ce80d9122e23345148d471b6e30dc48b88cd1a8e247442c819d063a34e4488873f007213f44af8a290b5a019438186f90e0a04ac0c3401b83be091c0e48191043a02bc38982f10612065c02581a301ba04fc04e8fb305ce006c0bd80a30892025c3774029804e01f40028c0d003a06d40008005006615c415c81ef0cc20c6c124806b0dfe33ec514885109f220a4465810304e2010c430802906e500ce000827500be001400e82df05c2077c0f282f500c627cc49b8a9d00ea17cc0b785fb0c26027401986490cbe020c272820d09220ef41bb83c302d203143778be705c604a413f817a80671cfc188895f145206d45da8c29011a0acc1618917064e23340b1803309ca13e4274849102ca0d8c0b840339852246c4618917119a24dc54e81b50002020c1ec803301ae16c453c836f03a901d61888005003a24dc17a80cd03ca0b7c4af8a2900ca194432f807501061394274849102da0d8c01985af11a621646948d271a7204ca041c73f0622257c0da8751123a246c42c88c31a52349c69c81631116348a03ac00503ca0334032865f0ca21cfc18881b5074a016c0fa8c05048a0acc1618495021e2c74093807511a6247472287510302139417d8267064e0d8c42785af10760a0a03ac1b510b21ecc15e40658e7e) (ReplayFast.packedGroup 5 0x26f430182b9002e2a8c00a8a9d1e76214c42a881510de20dc03d828f1779005603580fb0426019c6ee803b03be37f400a40178002016c03e800705720c640da84fd049230c4602885310ae079c0f687e9102a230c02c8bdf02f2021406780408023000403e8007001a0c640358a2912be06d407d803500222a741608f3b10a2214c42a885715961fa441b88c30042028427d8a7915460c4c55589bd008e03a400b80e301e6047c0e3810703b6193c42f401780d603ec5d5807f03be029c01e84908023000401a800d00d628a403e81b5000e1afc03180c5013e0c7c01b803114f226f40468047014612446ee8aa304922144429885715962054461801b05322aac32486530cca00aa006c00100fa001c0358025001a00445518a9d147e018432e85ff01c90046000806b00fa00945518007001a2a7432e82c100be28a44af8035006e057453c89bd008e0924011884f10aa13942748899106e124405d885f08a6157471b400d800201f4035802515460184514895f036a11b4003800d147e26f430182b90492016c4298c0518621fa40f381ed004e3a52006c00100be00d401b8063013e00c404680a30019001e000806b00fa03ec4c0895f1452017400c8aa300c200b44de81a7008e015c00b802f147e06e402d815d14f20e5404189f301aa001c54e8af1058a213c4298c05158e1fa409e80e90051001e07d806b130201f402e805703be02dc01c8007007e00cc04982410495001e02b807d00d6260402e831f00da004400f800680db000407d806b130201f402e8057002e28fc4de802f037229e40ef805b008e0d8c0258ffb031221ac0488713158e054c2c381b10d26065202bc06b00fa260402e808313e60064551802d137a011c0308a2912be015c51f80010416016c39f84fd034e30dc7448911123a246c56388590f661ffc40d88c309e60d441a6819d01d2048c0e881591c661274037800080af01ac03e898100ba0064551802d09fa26f403080b701b200d46c78a9d00222bc442888571596230c3aa81a90c9214bc0398056801f03ec0f5845f03720334036800e810703ec10e80ad010501d600088590f66206c1a48323012901be3ef810a80d708840004067842601d2006c00d0921005e05b8035014a07a400b8011063e37540494057800203ec068404d84820652022c08f063e0b82015c3a500c600d40ee804503ca0ab2012c05f054a0b843af80af009a1242005c02b0016019403381bd0049015611784e28017066c02f800b018602bc17081b7092101460d280568033006406081c9000500f60368ddc8043117c043803703d612fc5e4400983d2066c02f8096800f)) (q (ReplayFast.packedGroup 4 0x3ec006802f037229e41ca815d1452257c18d800f00b6077c00181a700ea30c460288df1202041c08281e703da020400280aa8007000407d806b001228fc006802f037229e400781df00161afc009805b0bfe001c32e807d05820e540ae8a290636066c001801708a6028c2498363076e3344435886d085e01a47624003801a03ec23081530066005402a804b0276000a005c00100d6002451f80fb001a00bc0dc8a7900fa001c18d8a9d001e011c15c805b03be002c079805f007e01940d3803300ea02f443a804506c63fea005c00101f601ac0048a3f001a00bc0dc8a79001e077c02d807d000e0ae40238eef153a0c6c00581a700ea21d446f8ffb06c6005405e8079008a022c02184630e2500560068461045e1242005c00101f6077c1ca800d00d6066c0058015017a005c388845308c6022c024836301120edc026886b0a5e046a00bc09109210056000800d033603ec0ef800700d60fbc23081530152124402a80b304b2012c09d80d30191003e03589bc801300040358a2912be01f4003831b001a013c00480a503d22a740d38141001e26f405a865d10a2214c42a8a79008e2b2c3f4883706261b340b0879f0eaa03a434a801d09e20a8a006c06b00fa0034008c05d1301003603589810002001c035807d1452003418c8011147e) (ReplayFast.packedGroup 2 0x1f40358011001a000403580fb00e1000603589810002001c03e831b001a01ac07d895f145200240178a3f037229e400582c10cba17fc00180e301e6017c0e381a706a22144429885515961fa441b879f00ee047c1898051024a1b34278810700a60682001c00100d6002451f800b0bfe001c32e807d0582))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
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
  intro h44 h58 h64 h90 h91 h92 h94 h122 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R Z4071 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1912 37),Z2654⟩,⟨⟨(R Z296 u69 69),Z3670,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1126 u94 94),Z4148,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2145,Z2796⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,Z1473,Z2347,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z722 7),(R (R Z3957 u76 76) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1754,Z2485,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z4092,Z982,Z982⟩,(R u37 (R u7 Z1974 7) 37),Z2676⟩,⟨⟨(R u71 Z330 71),Z3722,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z4164,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2193 u44 44),Z2817⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3881,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1525 u26 26),Z2371,(R u57 Z3013 57)⟩,⟨⟨Z765,Z3979,Z765,Z765⟩,Z1814,Z2537,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3604,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u5 5),Z4112,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2034,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),Z3761,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1197,Z2254,Z2860⟩,⟨⟨Z644,Z3912,Z644,Z644⟩,(R Z1603 u96 96),Z2406,(R u57 Z3116 57)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z3998 u84 84),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1852,Z2586,Z3380⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3635,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1087,Z4131,Z1087,Z1087⟩,(R u121 Z2096 121),Z2771⟩,⟨⟨(R Z436 u89 89),Z3799,(R Z436 u89 89),(R Z436 u89 89)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u101 Z2320 101),Z2893⟩,⟨⟨Z682,(R Z3934 u124 124),Z682,Z682⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2458 u44 44) u64 64),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u65 Z856 65),Z4016,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 Z1885 37),Z2632,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R Z4075 u96 96),Z921,Z921⟩,(R u101 Z1933 101),Z2658⟩,⟨⟨(R u7 Z306 7),Z3692,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z4152,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2161,Z2801⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2353,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z736 71),Z3964,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1758,(R u57 Z2490 57),Z3298⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R Z4097 u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 (R u71 Z2000 71) 101),(R (R Z2697 u84 84) u124 124)⟩,⟨⟨(R u7 Z338 7),Z3739,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1172 71),Z2203,Z2831⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,Z1557,Z2375,(R u121 Z3039 121)⟩,⟨⟨Z771,(R Z3986 u84 84),Z771,Z771⟩,Z1821,Z2560,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z4116,Z1054,Z1054⟩,Z2053,Z2753⟩,⟨⟨(R u71 Z370 71),Z3775,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1202,(R (R Z2274 u76 76) u124 124),Z2878⟩,⟨⟨(R Z651 u69 69),Z3920,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1627 u28 28),Z2414,Z3158⟩,⟨⟨(R u1 Z814 1),Z4004,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1866,(R Z2592 u122 122),Z3386⟩⟩,⟨⟨⟨Z264,Z3651,Z264,Z264⟩,⟨Z1098,Z4135,Z1098,Z1098⟩,(R u121 Z2109 121),Z2780⟩,⟨⟨Z451,Z3816,Z451,Z451⟩,(R u91 Z1384 91),Z2332,Z2903⟩,⟨⟨Z689,(R (R Z3940 u76 76) u84 84),Z689,Z689⟩,Z1727,Z2463,(R Z3232 u64 64)⟩,⟨⟨Z868,Z4055,Z868,Z868⟩,(R u101 Z1892 101),Z2642,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u27 27),Z4080,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u101 Z1938 101),Z2662⟩,⟨⟨(R u7 Z315 7),Z3710,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z4156,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2168 u122 122),Z2805⟩,⟨⟨(R u91 Z538 91),Z3873,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1504,Z2361,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z745 71),Z3969,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1763,(R u57 Z2503 57),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z4102,Z1023,Z1023⟩,Z2025,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z343 7),Z3753,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,Z2217,Z2839⟩,⟨⟨(R Z625 u5 5),(R Z3899 u84 84),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1569,Z2383,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z775,(R Z3990 u84 84),Z775,Z775⟩,Z1834,(R Z2566 u58 58),Z3337⟩⟩,⟨⟨⟨Z155,Z3615,Z155,Z155⟩,⟨Z1064,Z4123,Z1064,Z1064⟩,Z2057,Z2758⟩,⟨⟨(R u1 Z398 1),Z3782,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1229 u84 84) u96 96),(R u37 Z2290 37),(R Z2883 u64 64)⟩,⟨⟨Z670,Z3925,Z670,Z670⟩,(R (R Z1632 u28 28) u64 64),Z2424,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z825 1),Z4008,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1870,Z2615,Z3397⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3656,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1102,Z4140,Z1102,Z1102⟩,Z2126,Z2786⟩,⟨⟨(R u90 Z472 90),Z3824,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1449,Z2339,Z2909⟩,⟨⟨(R Z701 u94 94),(R Z3948 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1732,Z2473,(R Z3236 u64 64)⟩,⟨⟨Z880,Z4061,Z880,Z880⟩,(R u101 (R Z1904 u69 69) 101),Z2646,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3514,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z4088,Z971,Z971⟩,Z1957,Z2666⟩,⟨⟨(R u71 Z320 71),Z3716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z4160,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2185,Z2810⟩,⟨⟨Z551,Z3877,Z551,Z551⟩,Z1514,Z2367,(R u57 Z3001 57)⟩,⟨⟨Z758,Z3975,Z758,Z758⟩,Z1788,(R u121 Z2523 121),Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z4108,Z1032,Z1032⟩,Z2030,Z2722⟩,⟨⟨(R u71 Z362 71),Z3757,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1193,Z2221,Z2855⟩,⟨⟨Z631,Z3908,Z631,Z631⟩,(R u91 Z1592 91),Z2392,(R u57 Z3106 57)⟩,⟨⟨Z780,(R Z3994 u84 84),Z780,Z780⟩,(R Z1843 u44 44),Z2573,Z3359⟩⟩,⟨⟨⟨Z160,Z3619,Z160,Z160⟩,⟨(R Z1074 u69 69),(R Z4127 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u57 Z2074 57),Z2766⟩,⟨⟨(R u65 Z418 65),Z3787,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),(R u101 Z2307 101),Z2887⟩,⟨⟨Z675,Z3930,Z675,Z675⟩,(R u37 (R u1 Z1678 1) 37),Z2433,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z843 65),Z4012,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 Z1876 37),Z2620,Z3417⟩⟩,⟨⟨⟨Z288,Z3663,Z288,Z288⟩,⟨Z1112,(R Z4144 u124 124),Z1112,Z1112⟩,(R (R Z2141 u44 44) u58 58),Z2792⟩,⟨⟨Z484,Z3828,Z484,Z484⟩,Z1469,Z2343,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z710 7),(R Z3953 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1750,Z2481,Z3257⟩,⟨⟨(R u90 Z899 90),(R Z4066 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u37 Z1908 37),Z2650,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3477,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z4072 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u37 Z1913 37),Z2655⟩,⟨⟨(R u7 Z303 7),Z3689,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1127 u94 94),Z4149,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2150,Z2797⟩,⟨⟨Z494,Z3833,Z494,Z494⟩,Z1487,Z2348,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z723 7),(R Z3959 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1755,Z2486,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z4094,Z986,Z986⟩,(R u101 (R u71 Z1988 71) 101),Z2679⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3724,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),(R Z4165 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2194 u44 44),Z2821⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3882,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1553,Z2372,(R u121 Z3036 121)⟩,⟨⟨Z768,(R Z3980 u84 84),Z768,Z768⟩,Z1817,Z2541,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3608,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u5 5),Z4113,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2035,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z367 71),Z3762,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,Z2260,Z2862⟩,⟨⟨(R Z646 u69 69),Z3914,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1608,Z2408,(R u57 Z3117 57)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4001,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1855,(R Z2588 u122 122),Z3382⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3641,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1089,Z4132,Z1089,Z1089⟩,(R u121 Z2100 121),Z2772⟩,⟨⟨Z440,Z3801,Z440,Z440⟩,(R u92 (R u91 Z1372 91) 92),(R Z2325 u125 125),Z2894⟩,⟨⟨Z683,Z3936,Z683,Z683⟩,Z1712,(R (R Z2460 u44 44) u64 64),Z3211⟩,⟨⟨(R Z859 u89 89),(R Z4050 u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,(R u37 (R Z1888 u5 5) 37),Z2633,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R (R Z4076 u96 96) u124 124),Z924,Z924⟩,(R u101 Z1934 101),Z2659⟩,⟨⟨(R u7 Z311 7),Z3696,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1135 7),Z4153,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2164 u122 122),Z2802⟩,⟨⟨(R Z519 u27 27),Z3861,(R Z519 u27 27),(R Z519 u27 27)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2356,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z739 71),Z3966,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1759,(R u57 Z2493 57),Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z994 u28 28),(R Z4098 u124 124),(R Z994 u28 28),(R Z994 u28 28)⟩,Z2011,(R (R Z2698 u84 84) u124 124)⟩,⟨⟨(R u7 Z339 7),Z3746,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),Z2209,Z2833⟩,⟨⟨Z605,(R Z3896 u76 76),Z605,Z605⟩,Z1562,Z2376,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z772,(R Z3987 u84 84),Z772,Z772⟩,Z1824,(R Z2562 u58 58),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3612,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,Z4118,Z1056,Z1056⟩,Z2054,Z2754⟩,⟨⟨Z386,Z3776,Z386,Z386⟩,Z1205,(R (R Z2275 u76 76) u124 124),(R Z2880 u64 64)⟩,⟨⟨Z652,Z3922,Z652,Z652⟩,(R (R Z1628 u28 28) u64 64),Z2415,Z3178⟩,⟨⟨(R u1 Z817 1),Z4005,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1867,(R Z2593 u122 122),Z3388⟩⟩,⟨⟨⟨Z267,Z3652,Z267,Z267⟩,⟨Z1099,Z4136,Z1099,Z1099⟩,Z2112,Z2781⟩,⟨⟨Z453,Z3818,Z453,Z453⟩,(R u91 (R Z1393 u89 89) 91),Z2333,Z2906⟩,⟨⟨Z693,(R Z3941 u76 76),Z693,Z693⟩,Z1728,Z2464,(R Z3233 u64 64)⟩,⟨⟨Z871,Z4057,Z871,Z871⟩,(R u101 Z1898 101),Z2643,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3509,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),Z4083,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u101 Z1939 101),Z2663⟩,⟨⟨(R u7 Z316 7),Z3712,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z4157,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2169 u122 122),Z2806⟩,⟨⟨(R Z541 u76 76),Z3874,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1508,Z2362,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z746 71),Z3972,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1765,(R u57 Z2506 57),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,Z4103,Z1024,Z1024⟩,Z2026,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z344 7),Z3754,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1187,Z2218,Z2841⟩,⟨⟨Z626,(R Z3900 u84 84),Z626,Z626⟩,(R Z1579 u27 27),Z2385,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z776,(R Z3991 u84 84),Z776,Z776⟩,(R Z1839 u44 44),(R Z2567 u58 58),Z3339⟩⟩,⟨⟨⟨Z156,Z3616,Z156,Z156⟩,⟨Z1067,Z4124,Z1067,Z1067⟩,Z2064,Z2762⟩,⟨⟨(R u1 Z401 1),Z3783,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1230 u84 84) u96 96),(R u37 Z2291 37),(R Z2884 u64 64)⟩,⟨⟨Z671,Z3926,Z671,Z671⟩,(R u37 (R u1 Z1666 1) 37),Z2427,(R Z3183 u58 58)⟩,⟨⟨(R u1 Z828 1),Z4009,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u37 Z1873 37),Z2616,Z3403⟩⟩,⟨⟨⟨Z284,Z3658,Z284,Z284⟩,⟨Z1103,Z4141,Z1103,Z1103⟩,Z2135,Z2788⟩,⟨⟨Z473,Z3825,Z473,Z473⟩,Z1450,Z2340,Z2910⟩,⟨⟨(R Z702 u94 94),(R Z3949 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1734,Z2478,Z3245⟩,⟨⟨(R Z889 u26 26),(R Z4062 u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,Z1905,Z2647,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3515,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z4089,Z973,Z973⟩,(R u37 (R u7 Z1962 7) 37),Z2667⟩,⟨⟨(R u71 Z321 71),Z3718,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1151,Z4161,Z1151,Z1151⟩,Z2188,Z2811⟩,⟨⟨Z557,Z3878,Z557,Z557⟩,Z1515,Z2368,(R u57 Z3002 57)⟩,⟨⟨Z759,Z3976,Z759,Z759⟩,Z1791,(R u121 Z2525 121),Z3321⟩⟩,⟨⟨⟨Z87,Z3589,Z87,Z87⟩,⟨Z1034,Z4109,Z1034,Z1034⟩,Z2031,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z363 71),Z3758,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1194,Z2222,Z2856⟩,⟨⟨Z632,(R Z3909 u96 96),Z632,Z632⟩,Z1594,Z2394,(R u57 Z3110 57)⟩,⟨⟨Z788,(R Z3995 u84 84),Z788,Z788⟩,(R Z1844 u44 44),Z2574,Z3372⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨(R Z1075 u69 69),Z4128,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2076 57),Z2767⟩,⟨⟨(R u65 Z422 65),Z3789,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1254 57),(R u101 Z2311 101),Z2888⟩,⟨⟨Z676,Z3931,Z676,Z676⟩,(R u101 (R u65 Z1692 65) 101),Z2435,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u65 Z847 65),Z4013,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 Z1879 37),Z2621,Z3422⟩⟩,⟨⟨⟨Z290,Z3665,Z290,Z290⟩,⟨Z1121,Z4145,Z1121,Z1121⟩,(R Z2142 u58 58),Z2793⟩,⟨⟨(R u90 Z485 90),Z3829,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1470,Z2344,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z713 7),(R Z3954 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1751,Z2482,(R Z3258 u125 125)⟩,⟨⟨(R u90 Z907 90),(R Z4067 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u37 Z1909 37),Z2651,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3481,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z4073 u96 96),Z917,Z917⟩,(R u37 Z1915 37),Z2656⟩,⟨⟨(R u7 Z304 7),Z3690,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R Z4150 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2154,Z2798⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,(R (R Z1494 u89 89) u94 94),Z2349,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z725 7),(R Z3960 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1756,Z2487,Z3292⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z4095,Z989,Z989⟩,(R u101 (R u71 Z1997 71) 101),Z2685⟩,⟨⟨Z334,Z3733,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z4166 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2195 u44 44),Z2824⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3883,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1555,Z2373,(R u121 Z3037 121)⟩,⟨⟨Z769,(R Z3983 u84 84),Z769,Z769⟩,Z1818,Z2553,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3609,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,Z4114,Z1050,Z1050⟩,Z2051,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z368 71),Z3763,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1200,(R (R Z2272 u76 76) u124 124),Z2871⟩,⟨⟨(R Z647 u69 69),Z3916,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1609,Z2409,(R u57 Z3118 57)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4002 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1858,(R Z2589 u122 122),Z3384⟩⟩,⟨⟨⟨Z247,Z3642,Z247,Z247⟩,⟨Z1092,Z4133,Z1092,Z1092⟩,(R u121 Z2102 121),Z2773⟩,⟨⟨Z441,Z3809,Z441,Z441⟩,(R u92 (R u91 Z1373 91) 92),Z2329,Z2896⟩,⟨⟨Z685,Z3937,Z685,Z685⟩,Z1724,(R (R Z2461 u44 44) u64 64),Z3230⟩,⟨⟨Z864,Z4052,Z864,Z864⟩,(R u101 Z1890 101),Z2639,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),(R Z4077 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,(R u101 Z1936 101),Z2660⟩,⟨⟨(R u7 Z312 7),Z3707,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),Z4154,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2166 u122 122),Z2803⟩,⟨⟨(R u91 Z531 91),Z3866,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1502,Z2358,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z740 71),Z3967,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1760,(R u57 Z2497 57),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z995 u28 28),Z4100,(R Z995 u28 28),(R Z995 u28 28)⟩,Z2022,(R (R Z2699 u84 84) u124 124)⟩,⟨⟨(R u7 Z340 7),Z3750,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2211,Z2834⟩,⟨⟨Z609,Z3897,Z609,Z609⟩,Z1563,Z2377,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z773,(R Z3988 u84 84),Z773,Z773⟩,Z1830,(R Z2563 u58 58),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z4120,Z1058,Z1058⟩,Z2055,Z2755⟩,⟨⟨Z387,Z3778,Z387,Z387⟩,Z1212,Z2276,(R Z2881 u64 64)⟩,⟨⟨Z659,Z3923,Z659,Z659⟩,(R (R Z1629 u28 28) u64 64),Z2418,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z819 1),Z4006,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1868,Z2594,Z3390⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3653,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1100,(R Z4137 u124 124),Z1100,Z1100⟩,Z2117,Z2783⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,Z1447,Z2335,Z2907⟩,⟨⟨Z696,(R (R Z3945 u76 76) u96 96),Z696,Z696⟩,Z1729,Z2468,(R Z3234 u64 64)⟩,⟨⟨Z876,Z4059,Z876,Z876⟩,(R u101 Z1899 101),Z2644,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),Z4086,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u101 Z1940 101),Z2664⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3713,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z1146 7),Z4158,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2170,Z2807⟩,⟨⟨Z547,Z3875,Z547,Z547⟩,Z1509,Z2365,Z2999⟩,⟨⟨(R u71 Z749 71),Z3973,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1773,(R u121 Z2516 121),Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z4105,Z1025,Z1025⟩,Z2028,(R u37 Z2712 37)⟩,⟨⟨Z360,Z3755,Z360,Z360⟩,Z1189,Z2219,Z2843⟩,⟨⟨Z628,Z3901,Z628,Z628⟩,(R u91 Z1590 91),Z2388,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨Z777,(R Z3992 u84 84),Z777,Z777⟩,Z1841,Z2568,Z3351⟩⟩,⟨⟨⟨Z158,Z3617,Z158,Z158⟩,⟨(R Z1072 u69 69),Z4125,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u57 Z2067 57),Z2764⟩,⟨⟨Z410,Z3784,Z410,Z410⟩,(R (R Z1233 u84 84) u96 96),Z2299,(R Z2885 u64 64)⟩,⟨⟨Z673,Z3927,Z673,Z673⟩,(R u37 (R u1 Z1672 1) 37),Z2430,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z833,Z4010,Z833,Z833⟩,(R u37 Z1874 37),Z2618,Z3408⟩⟩,⟨⟨⟨Z285,Z3660,Z285,Z285⟩,⟨Z1108,Z4142,Z1108,Z1108⟩,(R (R Z2138 u44 44) u58 58),Z2790⟩,⟨⟨(R u90 Z476 90),Z3826,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1451,Z2341,Z2911⟩,⟨⟨(R Z703 u94 94),(R Z3951 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1735,Z2479,Z3246⟩,⟨⟨(R u90 Z895 90),Z4063,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u37 Z1906 37),Z2648,Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨Z976,Z4090,Z976,Z976⟩,(R u37 (R u7 Z1971 7) 37),Z2670⟩,⟨⟨(R u71 Z327 71),Z3719,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z4162 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2189,Z2813⟩,⟨⟨(R Z567 u28 28),Z3879,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1516,Z2369,(R u57 Z3010 57)⟩,⟨⟨Z761,(R Z3977 u124 124),Z761,Z761⟩,Z1799,(R u121 Z2529 121),Z3322⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z1038,Z4110,Z1038,Z1038⟩,Z2032,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z364 71),Z3759,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1195,Z2250,Z2858⟩,⟨⟨Z635,(R Z3910 u96 96),Z635,Z635⟩,(R u91 Z1597 91),Z2401,(R u57 Z3111 57)⟩,⟨⟨Z799,(R (R Z3996 u84 84) u124 124),Z799,Z799⟩,Z1846,Z2577,Z3373⟩⟩,⟨⟨⟨Z164,Z3632,Z164,Z164⟩,⟨Z1076,Z4129,Z1076,Z1076⟩,(R u57 Z2080 57),Z2768⟩,⟨⟨(R u65 Z424 65),Z3791,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1256 u26 26) u27 27),(R u101 Z2313 101),Z2889⟩,⟨⟨Z678,Z3932,Z678,Z678⟩,(R u101 (R u65 Z1698 65) 101),Z2437,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u65 Z849 65),(R Z4014 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 Z1880 37),Z2624,Z3424⟩⟩,⟨⟨⟨Z293,Z3666,Z293,Z293⟩,⟨(R Z1123 u94 94),Z4146,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2143 u44 44) u58 58),Z2794⟩,⟨⟨(R u90 Z486 90),Z3830,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1471,Z2345,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z716 7),(R Z3955 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1752,Z2483,(R Z3259 u125 125)⟩,⟨⟨(R u90 Z908 90),(R Z4068 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 Z1910 37),Z2652,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3485,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z918,(R Z4074 u96 96),Z918,Z918⟩,(R u101 Z1932 101),Z2657⟩,⟨⟨(R u7 Z305 7),Z3691,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,Z4151,Z1129,Z1129⟩,Z2156,Z2799⟩,⟨⟨Z500,Z3837,Z500,Z500⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2351,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z733 71),Z3961,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1757,Z2488,Z3293⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z991 u28 28),Z4096,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 (R u71 Z1999 71) 101),(R (R Z2695 u84 84) u124 124)⟩,⟨⟨(R u7 Z335 7),Z3735,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z4167,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2200,Z2829⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,Z1556,Z2374,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z770,(R (R Z3984 u84 84) u96 96),Z770,Z770⟩,Z1819,Z2557,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z4115,Z1051,Z1051⟩,Z2052,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z369 71),Z3764,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1201,(R (R Z2273 u76 76) u124 124),Z2872⟩,⟨⟨(R Z649 u69 69),Z3919,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1614,Z2411,(R u57 Z3123 57)⟩,⟨⟨Z811,Z4003,Z811,Z811⟩,Z1865,(R Z2591 u122 122),Z3385⟩⟩,⟨⟨⟨Z261,Z3645,Z261,Z261⟩,⟨Z1097,Z4134,Z1097,Z1097⟩,(R u121 Z2106 121),Z2776⟩,⟨⟨Z444,Z3813,Z444,Z444⟩,(R u92 (R u91 Z1375 91) 92),Z2330,Z2902⟩,⟨⟨Z687,Z3938,Z687,Z687⟩,Z1726,Z2462,Z3231⟩,⟨⟨Z865,Z4053,Z865,Z865⟩,(R u101 Z1891 101),Z2641,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R Z4078 u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u101 Z1937 101),Z2661⟩,⟨⟨(R u7 Z314 7),Z3708,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4155 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2167 u122 122),Z2804⟩,⟨⟨(R u91 Z535 91),Z3868,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1503,Z2359,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z742 71),Z3968,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1761,(R u57 Z2499 57),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z996 u28 28),Z4101,(R Z996 u28 28),(R Z996 u28 28)⟩,Z2023,Z2700⟩,⟨⟨(R u7 Z341 7),Z3752,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,Z2214,Z2837⟩,⟨⟨(R Z621 u5 5),Z3898,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,Z2382,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z774,(R Z3989 u84 84),Z774,Z774⟩,Z1831,(R Z2565 u58 58),Z3335⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1060,Z4121,Z1060,Z1060⟩,Z2056,Z2757⟩,⟨⟨(R u1 Z389 1),Z3780,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1224,(R u37 Z2278 37),Z2882⟩,⟨⟨Z664,Z3924,Z664,Z664⟩,(R (R Z1631 u28 28) u64 64),Z2420,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4007,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1869,Z2613,Z3395⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3654,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1101,Z4139,Z1101,Z1101⟩,Z2124,Z2784⟩,⟨⟨(R Z465 u26 26),Z3823,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1448,Z2336,Z2908⟩,⟨⟨(R Z699 u94 94),(R Z3947 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1731,Z2471,(R Z3235 u64 64)⟩,⟨⟨Z877,Z4060,Z877,Z877⟩,(R u101 Z1901 101),Z2645,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4087,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u101 Z1941 101),Z2665⟩,⟨⟨(R u71 Z319 71),Z3715,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z4159 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2183,Z2808⟩,⟨⟨Z548,Z3876,Z548,Z548⟩,Z1510,Z2366,(R u57 Z3000 57)⟩,⟨⟨(R u71 Z751 71),Z3974,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1787,(R u121 Z2519 121),Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z4107,Z1028,Z1028⟩,Z2029,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z361 71),Z3756,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1191,Z2220,Z2850⟩,⟨⟨Z629,Z3902,Z629,Z629⟩,(R u91 Z1591 91),Z2389,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z778,(R Z3993 u84 84),Z778,Z778⟩,(R Z1842 u44 44),Z2571,Z3352⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,⟨(R Z1073 u69 69),(R Z4126 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u57 Z2070 57),Z2765⟩,⟨⟨(R u65 Z415 65),Z3786,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1234 u84 84) u96 96),(R u101 Z2304 101),Z2886⟩,⟨⟨Z674,Z3928,Z674,Z674⟩,(R u37 (R u1 Z1677 1) 37),Z2432,Z3198⟩,⟨⟨(R u65 Z840 65),Z4011,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 Z1875 37),Z2619,Z3410⟩⟩,⟨⟨⟨Z287,Z3661,Z287,Z287⟩,⟨Z1109,Z4143,Z1109,Z1109⟩,(R (R Z2140 u44 44) u58 58),Z2791⟩,⟨⟨(R u90 Z483 90),Z3827,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1455,Z2342,(R u57 Z2919 57)⟩,⟨⟨(R Z704 u94 94),(R Z3952 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1749,Z2480,Z3247⟩,⟨⟨Z897,Z4064,Z897,Z897⟩,(R u37 Z1907 37),Z2649,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z4091,Z980,Z980⟩,(R u37 (R u7 Z1973 7) 37),Z2674⟩,⟨⟨(R u71 Z328 71),Z3721,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z4163,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2191 u44 44),Z2815⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3880,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1520,Z2370,(R u57 Z3011 57)⟩,⟨⟨Z764,Z3978,Z764,Z764⟩,Z1813,(R u121 Z2532 121),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3602,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z4111 u124 124),Z1041,Z1041⟩,Z2033,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3760,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1196,Z2251,Z2859⟩,⟨⟨Z637,Z3911,Z637,Z637⟩,(R u91 Z1598 91),Z2404,(R u57 Z3112 57)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z3997 u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1847,Z2579,Z3375⟩⟩,⟨⟨⟨Z180,Z3633,Z180,Z180⟩,⟨Z1079,Z4130,Z1079,Z1079⟩,(R u121 Z2093 121),Z2770⟩,⟨⟨(R u65 Z431 65),Z3792,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 (R u90 Z1328 90) 92),(R u101 Z2317 101),Z2890⟩,⟨⟨Z679,(R Z3933 u124 124),Z679,Z679⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2456 u44 44) u64 64),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u65 Z853 65),Z4015,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 Z1883 37),Z2627,Z3425⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3668,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1124 u94 94),Z4147,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2144,Z2795⟩,⟨⟨(R Z488 u76 76),Z3831,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1472,Z2346,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z719 7),(R Z3956 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1753,Z2484,(R Z3260 u125 125)⟩,⟨⟨Z909,(R Z4069 u96 96),Z909,Z909⟩,(R u37 Z1911 37),Z2653,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
