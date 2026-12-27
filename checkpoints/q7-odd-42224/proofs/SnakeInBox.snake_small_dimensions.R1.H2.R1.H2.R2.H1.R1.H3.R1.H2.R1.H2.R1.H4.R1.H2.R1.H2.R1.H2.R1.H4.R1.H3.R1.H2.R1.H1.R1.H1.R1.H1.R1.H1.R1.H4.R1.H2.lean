import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912539772) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 647185) (lf 139649520484396) (lf 647185) (lf 647185)) (lf 16040583343) (lf 14967070931) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 16912449615) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925142) (lf 125909316706469) (lf 3457321)) (node (lf 88521223381137) (lf 1581121) (lf 139104127639781) (lf 3211631))) (node (node (node (lf 1089541) (lf 15436284006) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 663631) (lf 1040503)) (node (node (lf 3288473609) (lf 13087752250) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 121510330736797) (lf 141304358904001)) (node (node (lf 828750302635262088) (lf 131956697071716) (lf 828750302635262088) (lf 828750302635262088)) (lf 12819325107) (lf 131407143297191) (lf 3359031)) (node (lf 8338730055520019054755) (lf 811075) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 837765199746654370) (lf 14430150867) (lf 8389615707)) (node (node (lf 1812127763) (lf 125357211287616) (lf 1812127763) (lf 1812127763)) (lf 8855301943827363070096) (lf 1004422578034032798) (lf 3514795)) (node (lf 18143888187405) (lf 1564735) (lf 16175145129) (lf 3227973)) (node (lf 95119098552453) (lf 8412670172895966150788) (lf 131407411994799) (lf 3473791))) (node (node (node (lf 10268778629) (lf 131952670539816) (lf 10268778629) (lf 10268778629)) (lf 3288719403) (lf 1108007568553951430) (lf 68727732019293)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 20669939732) (lf 15504023779) (lf 3211543)) (node (lf 14966595743) (lf 140200686117051) (lf 68726792478821) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 127557309071496) (lf 132507192107185) (lf 548871)))) (node (node (node (node (lf 286739) (lf 11275534376) (lf 286739) (lf 286739)) (lf 1333091880732508196) (lf 7315497029) (lf 2056439)) (node (node (lf 1302673) (lf 13087719478) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 8389369947) (lf 141304358756543)) (node (node (lf 7896026205551422750854) (lf 1753300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719529) (lf 1044961022799544484) (lf 3244331)) (node (lf 1335331) (lf 1441187619047604256) (lf 132507057823949) (lf 3375473))) (node (node (node (lf 1409392645) (lf 92369446043676) (lf 1409392645) (lf 1409392645)) (lf 32438613270563) (lf 1712335) (lf 8523800631)) (node (node (lf 10805715081) (lf 14362820666) (lf 10805715081) (lf 10805715081)) (lf 106114751766697) (lf 995415378645057692) (lf 141304291786944)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953542813) (lf 9076843046387410583718) (lf 3522871)) (node (lf 6778298403) (lf 1859779) (lf 62129856929895) (lf 3187075))) (node (node (node (lf 188423) (lf 94569274638376) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 14430134419) (lf 8523833403)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 417827) (lf 6376103969) (lf 3227913)) (node (lf 14832378013) (lf 69823350956091) (lf 7315742763) (lf 3342663)) (node (lf 774711505958748292) (lf 8486466157489704943750) (lf 9372026984762365821102) (lf 10469212167))) (node (node (node (lf 11342585993) (lf 102266124582956) (lf 11342585993) (lf 11342585993)) (lf 4228243499) (lf 1108007568553853078) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 15504007331) (lf 3244315)) (node (lf 12819095703) (lf 140200686117039) (lf 62129722662989) (lf 3375461)) (node (lf 100616656707747) (lf 876623) (lf 141303419363505) (lf 1695879)))) (node (node (node (node (lf 1335429) (lf 12886147136) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 14027432133) (lf 2056419)) (node (node (lf 1433735) (lf 14362787894) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 6241755165) (lf 9445881521099734106334)) (node (node (lf 88520954929289) (lf 16913170556) (lf 88520954929289) (lf 88520954929289)) (lf 105565532897448) (lf 61029808365607) (lf 3178801)) (node (lf 2886000675) (lf 141300197744817) (lf 132507057627309) (lf 3482023))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 96218878664867) (lf 1712209) (lf 17114783927)) (node (node (lf 14027071633) (lf 138550948364346) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 1826911) (lf 3227907)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (lf 16980074653) (lf 15638257893) (lf 3326271)) (node (lf 6778331173) (lf 15369609413) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 1237127) (lf 11274838056) (lf 1237127) (lf 1237127)) (lf 11068532859376786292772) (lf 117112149942421) (lf 16980599003)) (node (node (lf 12013756563) (lf 1736771) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 6241787937) (lf 3211535)) (node (lf 2214846491) (lf 69823350956079) (lf 15906726059) (lf 3342667)) (node (lf 1368103) (lf 15637995657) (lf 62129856716849) (lf 11543085063))) (node (node (node (lf 42334217805837) (lf 11543371820) (lf 42334217805837) (lf 42334217805837)) (lf 7449600047) (lf 6241869907) (lf 17249050845)) (node (node (lf 1252017190627065862) (lf 1753167) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 11437512780695877238806) (lf 59930162274341) (lf 3522845)) (node (lf 1318945) (lf 140200551866551) (lf 62129722466349) (lf 3539301)) (node (lf 127005875314855) (lf 1679555) (lf 9445818464107210014896) (lf 1753223)))) (node (node (node (node (lf 1335443) (lf 1695896) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 13758931085) (lf 1859763)) (node (node (lf 927837191354318982) (lf 138550679928886) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 139103053766869) (lf 9445881518900173848766)) (node (node (lf 720660063086346376) (lf 16107880560) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834533905444192282) (lf 13208400242012120989734) (lf 3424565)) (node (lf 11476983971) (lf 9445602264933327044768) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 13221568645) (lf 13892812828) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 14027432081) (lf 3080310)) (node (node (lf 1543675923) (lf 12885549120) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 140202699612375) (lf 3326211)) (node (lf 1286173) (lf 16979959965) (lf 15638257833) (lf 3440961)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 1188959098322862084) (lf 14228455464) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11611185293) (lf 117112082825364) (lf 17114816699)) (node (node (lf 1946329093) (lf 15301640259) (lf 1946329093) (lf 1946329093)) (lf 12550824099) (lf 6913040483) (lf 3326223)) (node (lf 4228112407) (lf 69823216672799) (lf 1941613) (lf 3211615)) (node (lf 56628003282983) (lf 114362498449544) (lf 1657386792661942320) (lf 12482723847))) (node (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 14967087323) (lf 69827243663455)) (node (node (lf 100615985504407) (lf 15435874383) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 13134568224772871192612) (lf 3227943)) (node (lf 4362346525) (lf 140200551833759) (lf 110016382146554406048989228) (lf 3539303)) (node (lf 127005875364007) (lf 1925327) (lf 9445818463007429755056) (lf 15436144742))))) (node (node (node (node (node (lf 155653) (lf 17046683655) (lf 155653) (lf 155653)) (lf 1384489) (lf 1679437) (lf 1007667)) (node (node (lf 647199) (lf 102266795671606) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 14967070875) (lf 14093884494345342271550)) (node (node (lf 118209782210711) (lf 16913129596) (lf 118209782210711) (lf 118209782210711)) (lf 9076626847213796245654) (lf 130307497435301) (lf 3522857)) (node (lf 106113677893785) (lf 35738356162593) (lf 130307900350637) (lf 3285391))) (node (node (node (lf 872488965) (lf 16107372656) (lf 872488965) (lf 872488965)) (lf 8560118009301034123400) (lf 647239) (lf 974951)) (node (node (lf 3288604689) (lf 12482895930) (lf 3288604689) (lf 3288604689)) (lf 106114751783081) (lf 139103053717661) (lf 141304224686273)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 12550824091) (lf 9076870068535266394310) (lf 3408183)) (node (lf 1351717) (lf 1614019) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 14698586323) (lf 8389615675)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 1144036915530023070) (lf 3547567)) (node (lf 10478164982626875818004) (lf 35738356244535) (lf 1080992019110461608) (lf 3211591)) (node (lf 125905692598437) (lf 1630279) (lf 140203773485231) (lf 3539327))) (node (node (node (lf 11342520453) (lf 138549740404776) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 999917328870719638) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (lf 169328146415636) (lf 15772459235) (lf 3227927)) (node (lf 10671579287) (lf 106115691372719) (lf 59930565189677) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 647245) (lf 141303419363561) (lf 1597575)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543969836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333088032240467976) (lf 7315628109) (lf 2023651)) (node (node (lf 1433745) (lf 12214460470) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 6241869853) (lf 140204578824415)) (node (node (lf 88520954929301) (lf 15302557796) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719513) (lf 1062975421309026468) (lf 3309867)) (node (lf 2617548835) (lf 1441187619047604256) (lf 132507057823917) (lf 3408241))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (lf 58827831877675) (lf 1695943) (lf 7986798647)) (node (node (lf 11879456905) (lf 125356808634426) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 1135028616763703452) (lf 141304157569216)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (lf 16980123835) (lf 9076870068535266164902) (lf 3359035)) (node (lf 3020234789) (lf 1613893) (lf 69826572574823) (lf 3219847))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 59926403964965) (lf 14698569875) (lf 8255135803)) (node (node (lf 14161191059) (lf 1695811) (lf 14161191059) (lf 14161191059)) (lf 417811) (lf 778321) (lf 3178765)) (node (lf 14832345237) (lf 35738356211759) (lf 7449960491) (lf 3195211)) (node (lf 1026915284316102818) (lf 14027382981) (lf 9372022478413690945710) (lf 10470088732))) (node (node (node (lf 11342651529) (lf 105564659515436) (lf 11342651529) (lf 11342651529)) (lf 7449468971) (lf 9076798001593970114710) (lf 208915598770268)) (node (node (lf 702645114753925252) (lf 17047249022) (lf 702645114753925252) (lf 702645114753925252)) (lf 11437260579116744491030) (lf 15772442787) (lf 3326235)) (node (lf 14966579351) (lf 140200686117023) (lf 62129722662957) (lf 3391845)) (node (lf 127004935774371) (lf 876635) (lf 141303419347177) (lf 1736711)))) (node (node (node (node (lf 1597573) (lf 1245251) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 14832771277) (lf 2056403)) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 35737416605713) (lf 8389369885) (lf 9445881521099734106302)) (node (node (lf 101715631349911) (lf 17047388286) (lf 101715631349911) (lf 101715631349911)) (lf 101717040758936) (lf 13208400242012121219142) (lf 3326257)) (node (lf 11208532131) (lf 12953526449) (lf 139104127590605) (lf 3539313))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (lf 102816082665643) (lf 7583965261) (lf 16577781975)) (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (lf 106114751733905) (lf 8523604059) (lf 3252619)) (node (lf 981871590655615122) (lf 12953428125) (lf 128108608659625) (lf 3350935)) (node (lf 3020201989) (lf 13758931077) (lf 110621361578709332567638062) (lf 3441021))) (node (node (node (lf 1368199) (lf 13087604776) (lf 1368199) (lf 1368199)) (lf 11068532859376786243596) (lf 121510330671253) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 1736899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 663585) (lf 3244303)) (node (lf 2214846487) (lf 69823350956063) (lf 16846282987) (lf 3539277)) (node (lf 30239321546787) (lf 15638077637) (lf 62129722499121) (lf 11543830572))) (node (node (node (lf 9887797112474236461060) (lf 13892943916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702699) (lf 6241869851) (lf 16980484317)) (node (node (lf 87421443301523) (lf 1753295) (lf 87421443301523) (lf 87421443301523)) (lf 11437512784544503480342) (lf 1603340847750594628) (lf 3178789)) (node (lf 35736342749213) (lf 140200551866543) (lf 68726792429645) (lf 3359079)) (node (lf 100617059360931) (lf 1794253) (lf 8892402629997261095088) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 1736856) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 15906611405) (lf 1728691)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 121510733455517) (lf 9408965512754617893054)) (node (node (lf 828750302635278484) (lf 16913186940) (lf 828750302635278484) (lf 828750302635278484)) (lf 11585104751532957909034) (lf 131407143526599) (lf 3473717)) (node (lf 12013854883) (lf 565315) (lf 9298240007368016167116) (lf 3375481))) (node (node (node (lf 11074117765) (lf 14228357148) (lf 11074117765) (lf 11074117765)) (lf 129204361715875) (lf 16174948497) (lf 2056315)) (node (node (lf 1812111379) (lf 13893107776) (lf 1812111379) (lf 1812111379)) (lf 7084346957107568115856) (lf 122610245099679) (lf 3350935)) (node (lf 18143888236565) (lf 105565599924380) (lf 16175145189) (lf 3522881)) (node (lf 95119098552483) (lf 125908377247941) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 14362673192) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 990909030104334484) (lf 16846250171)) (node (node (lf 1243008891726479364) (lf 15302418532) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12550824083) (lf 7181492323) (lf 3178773)) (node (lf 6375858207) (lf 96114251527134608856825886) (lf 62129722712165) (lf 3244383)) (node (lf 56628540153895) (lf 1044949476048404616) (lf 1657386792527724592) (lf 12483354682))) (node (node (node (lf 918820095555379332) (lf 126455380754476) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 14832853203) (lf 14093884496544902529118)) (node (node (lf 118208171548823) (lf 15436734566) (lf 118208171548823) (lf 118208171548823)) (lf 135801968320663) (lf 1603340847750348836) (lf 3309863)) (node (lf 4362346513) (lf 7084410014100092207262) (lf 132507057873125) (lf 3178861)) (node (lf 6715398561535624495238) (lf 1794243) (lf 1007735) (lf 16107044871))))) (node (node (node (node (node (lf 286725) (lf 17046757502) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 7315529805) (lf 811059)) (node (node (lf 647215) (lf 105565330604086) (lf 647215) (lf 647215)) (lf 1450033) (lf 9224371956933029675162) (lf 141304358985951)) (node (node (lf 6715326495144419672198) (lf 17046683727) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653869361651826838) (lf 1062977070778040516) (lf 3162411)) (node (lf 106113677861009) (lf 175926223028272) (lf 139104127639725) (lf 3309935))) (node (node (node (lf 1409359877) (lf 16912679036) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034107016) (lf 778319) (lf 974903)) (node (node (lf 5436088337) (lf 13893058618) (lf 5436088337) (lf 5436088337)) (lf 132503030849705) (lf 139103053652125) (lf 141304291885296)) (node (node (lf 32437539397651) (lf 139653278580836) (lf 32437539397651) (lf 32437539397651)) (lf 9224227823600260169882) (lf 9076870068535266394278) (lf 3424567)) (node (lf 2751766563) (lf 1630403) (lf 9298240007367613317292) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 138548935098396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944578930204834) (lf 14295916691) (lf 8523833451)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 450611) (lf 1144036915261587614) (lf 3178761)) (node (lf 10478164982626875817996) (lf 35738356244527) (lf 1925227) (lf 3227975)) (node (lf 125905424130181) (lf 1468216364241534982) (lf 140203773452463) (lf 1245191))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 1108007568553951382) (lf 208915598884972)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 169328146415636) (lf 15369789603) (lf 3277079)) (node (lf 12819095707) (lf 106115691372703) (lf 68726792478765) (lf 3309923)) (node (lf 88859811120685952352403462) (lf 876621) (lf 132507192074449) (lf 1695751)))) (node (node (node (node (lf 1106053) (lf 12215058486) (lf 1106053) (lf 1106053)) (lf 1333091880732508168) (lf 7315496973) (lf 2023635)) (node (node (lf 1695889) (lf 13893025846) (lf 1695889) (lf 1695889)) (lf 35737416605737) (lf 68725718605853) (lf 140204578693311)) (node (node (lf 84122774184073) (lf 15436775526) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 1062977070777794724) (lf 3457325)) (node (lf 2885984291) (lf 175926222913568) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 1827023) (lf 17114783975)) (node (node (lf 14026940553) (lf 126456320278586) (lf 14026940553) (lf 14026940553)) (lf 132503030833321) (lf 1135028616763637916) (lf 3162371)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (lf 12550774941) (lf 9076870067985174806694) (lf 3391803)) (node (lf 55528357437477) (lf 1459208065340948484) (lf 62129856897071) (lf 3375485))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 59926672416805) (lf 121510330785989) (lf 17114833147)) (node (node (lf 12013723795) (lf 1597519) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 778273) (lf 3195149)) (node (lf 8117288054694580748428) (lf 35738356211743) (lf 16040960235) (lf 3244363)) (node (lf 1026915284114751620) (lf 15637995717) (lf 1974385) (lf 11274616839))) (node (node (node (lf 6198790635083801870468) (lf 11543273516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 1794139) (lf 16980599021)) (node (node (lf 954848892909928580) (lf 1736783) (lf 954848892909928580) (lf 954848892909928580)) (lf 11437512784544503578662) (lf 1876069) (lf 3391773)) (node (lf 14966841503) (lf 105015911309487) (lf 68727060930637) (lf 3424613)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 132507057856721) (lf 1736839)))) (node (node (node (node (lf 1204359) (lf 1597592) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 15906513101) (lf 2056371)) (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 68725718491165) (lf 9445881521099733975230)) (node (node (lf 101715094462601) (lf 15302574180) (lf 101715094462601) (lf 101715094462601)) (lf 105565532782744) (lf 13208400242012121219110) (lf 3375413)) (node (lf 11476967587) (lf 12953526433) (lf 139104127590573) (lf 3359091))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 7583965201) (lf 16577781943)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 8523603999) (lf 3260675)) (node (lf 981886983952629915) (lf 16980123821) (lf 16175145191) (lf 3375425)) (node (lf 6778363941) (lf 15369674949) (lf 132507192090855) (lf 3473789))) (node (node (node (lf 1630343) (lf 11274936360) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 120960574963908) (lf 17114816747)) (node (node (lf 1220629) (lf 1753155) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 1585318752055590944) (lf 3260687)) (node (lf 4228128799) (lf 69823216705591) (lf 16040943787) (lf 3342675)) (node (lf 56627600613411) (lf 15637979273) (lf 1657386792662171728) (lf 12214255623))) (node (node (node (lf 86321394720901) (lf 14228488236) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 6376087635) (lf 1153060609606910172)) (node (node (lf 100615582834835) (lf 15301640271) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841255) (lf 1603340847750594596) (lf 3227941)) (node (lf 4362346527) (lf 140200551866527) (lf 68726792429613) (lf 3424615)) (node (lf 127005338427555) (lf 1925325) (lf 9445818464107209818288) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 1753240) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 1126035161941164210)) (node (node (lf 3288473613) (lf 105565599039546) (lf 3288473613) (lf 3288473613)) (lf 91880723694654925561987088) (lf 139103053766813) (lf 141304359002353)) (node (node (lf 828746454143238280) (lf 17047404670) (lf 828746454143238280) (lf 828746454143238280)) (lf 11585104751532957909018) (lf 127008828350631) (lf 3506485)) (node (lf 15235080355) (lf 581699) (lf 9298240007368016167084) (lf 3408249))) (node (node (node (lf 13221601413) (lf 14362574876) (lf 13221601413) (lf 13221601413)) (lf 129205167055019) (lf 1080978823360118928) (lf 8523849851)) (node (node (lf 3422724115) (lf 14228652096) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320616) (lf 140202699612319) (lf 3449251)) (node (lf 51129505521691) (lf 138550948757660) (lf 132506789388457) (lf 3547567)) (node (lf 125905424130211) (lf 117111747289221) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 9731907717) (lf 125355600674856) (lf 9731907717) (lf 9731907717)) (lf 8707655931444491223180) (lf 120960574849172) (lf 16846119099)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 837769598262853778) (lf 6913024035) (lf 3227925)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 68727060930667) (lf 3318163)) (node (lf 56628540137507) (lf 127556637982856) (lf 141303419363565) (lf 12885426183))) (node (node (node (lf 918828892453707908) (lf 131952938975276) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 16846135515) (lf 14093884496544902529086)) (node (node (lf 118209782161559) (lf 16107044943) (lf 118209782161559) (lf 118209782161559)) (lf 7010591510958326464662) (lf 130307497681093) (lf 3326247)) (node (lf 88521357631641) (lf 9371810785588751483038) (lf 139104396091627) (lf 3244397)) (node (lf 8486285992611741450374) (lf 1925315) (lf 974947) (lf 16107233392))))) (node (node (node (node (node (lf 548869) (lf 10470227996) (lf 548869) (lf 548869)) (lf 10920688686960707141640) (lf 6241755205) (lf 13651140118577370775602)) (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 1810525) (lf 141304358887647)) (node (node (lf 7895918115861830975622) (lf 17047347326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653868811560468630) (lf 1062977070778040484) (lf 3195179)) (node (lf 864779649745649808) (lf 175926223028256) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 2483101701) (lf 17046896766) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 909391) (lf 8523800679)) (node (node (lf 5436219409) (lf 14228602938) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 1135028616763703500) (lf 141304291885248)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (lf 12953542829) (lf 8781695141208057757862) (lf 3473719)) (node (lf 3020202019) (lf 1728707) (lf 1957999) (lf 3539321))) (node (node (node (lf 73735) (lf 139648446742556) (lf 73735) (lf 73735)) (lf 1417261) (lf 14698602707) (lf 8523833435)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 483379) (lf 778333) (lf 3211529)) (node (lf 10478164982626875768844) (lf 35738356244511) (lf 7449976939) (lf 3293511)) (node (lf 125905692565637) (lf 15503909063) (lf 8855513644349823500462) (lf 1245319))) (node (node (node (lf 10268844169) (lf 100067101294636) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 1108003719927611542) (lf 208915598884956)) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (lf 20669825044) (lf 15772475619) (lf 3326231)) (node (lf 14966579355) (lf 140200686117047) (lf 68727060930661) (lf 3342691)) (node (lf 96218610196643) (lf 745551) (lf 141303419363537) (lf 1105999)))) (node (node (node (node (lf 1204357) (lf 12483493946) (lf 1204357) (lf 1204357)) (lf 1333091880732491784) (lf 100344827939109294114897932) (lf 2023603)) (node (node (lf 1302663) (lf 14228570166) (lf 1302663) (lf 1302663)) (lf 26941055115281) (lf 8389369933) (lf 140203773386943)) (node (node (lf 101715094462613) (lf 16107864176) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 1892455) (lf 3522861)) (node (lf 6644080675) (lf 12953575601) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 4630683653) (lf 102265050841116) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318601250) (lf 1958095) (lf 17114783959)) (node (node (lf 11879587985) (lf 131953878499386) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 1135028616360984732) (lf 3195139)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 16980074669) (lf 132506789404901) (lf 3277119)) (node (lf 2751766533) (lf 14295867589) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 11068262641749675245580) (lf 121510330785941) (lf 16980599019)) (node (node (lf 14161207443) (lf 1695939) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 761889) (lf 3162383)) (node (lf 1302559) (lf 69823350956087) (lf 15906726115) (lf 3293515)) (node (lf 1026915284316102788) (lf 13356277897) (lf 62129856946225) (lf 11275395112))) (node (node (node (lf 24740957921293) (lf 13087637548) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 6376104027) (lf 16980599005)) (node (node (lf 1237015) (lf 1736911) (lf 1237015) (lf 1237015)) (lf 11437512784544503578646) (lf 59930162520101) (lf 3490077)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 68727060930605) (lf 3457381)) (node (lf 127005338443943) (lf 1695949) (lf 9445818464107210014928) (lf 1753095)))) (node (node (node (node (lf 1335431) (lf 1245263) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 14832738501) (lf 1859795)) (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 12839492372788972978204) (lf 9445881521099197104318)) (node (node (lf 6789122479188201341064) (lf 15436791910) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 13208400238163494748198) (lf 3391797)) (node (lf 12013838499) (lf 12953460897) (lf 130307497500845) (lf 3391859))) (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 129204227498147) (lf 16174948557) (lf 16577650871)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 12913288357382577569822) (lf 3293443)) (node (lf 981886983952621714) (lf 16980123805) (lf 132506789404841) (lf 3408193)) (node (lf 6778298373) (lf 14295801989) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 120960574963860) (lf 17114816731)) (node (node (lf 1946329107) (lf 1753283) (lf 1946329107) (lf 1946329107)) (lf 12282388627) (lf 1859683) (lf 3293455)) (node (lf 4228112411) (lf 69823216705583) (lf 9224444023324234498218) (lf 3244381)) (node (lf 30239724216359) (lf 127557309087940) (lf 1657386792662171696) (lf 12214919222))) (node (node (node (lf 95118293082253) (lf 14362705964) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 6376087579) (lf 2089087)) (node (node (lf 118207768879251) (lf 15302516836) (lf 118207768879251) (lf 118207768879251)) (lf 100617327796375) (lf 1603336999258325028) (lf 3211559)) (node (lf 35736342732817) (lf 140200551833775) (lf 68726792233005) (lf 3457383)) (node (lf 127005875298467) (lf 1794255) (lf 9445818464106941382832) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 15302066276) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 1695823) (lf 2023543)) (node (node (lf 2214731785) (lf 12482797626) (lf 2214731785) (lf 2214731785)) (lf 91882494582086001678942224) (lf 139103053717709) (lf 141304359002305)) (node (node (lf 828750302635278472) (lf 126459138850916) (lf 828750302635278472) (lf 828750302635278472)) (lf 11585104749883086422042) (lf 135805726941383) (lf 3522869)) (node (lf 15235113123) (lf 680003) (lf 8855504637150434525356) (lf 3424633))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 129205167022243) (lf 1522266157645053970) (lf 8389615723)) (node (node (lf 5570207763) (lf 14362869824) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 140202699579551) (lf 3482023)) (node (lf 15944730714125) (lf 138551351410844) (lf 15638241449) (lf 3178821)) (node (lf 125905692565667) (lf 125908377182341) (lf 140203773485287) (lf 3441023))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 122609976533143) (lf 2072701)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (lf 20669939748) (lf 106993846205060452603936802) (lf 3326229)) (node (lf 12819112095) (lf 106115691405495) (lf 62129722712109) (lf 3408225)) (node (lf 56628540203047) (lf 127557309087880) (lf 132507192107217) (lf 12886007872))) (node (node (node (lf 139271) (lf 138550008840236) (lf 139271) (lf 139271)) (lf 16040452263) (lf 14832853147) (lf 14093884496544902398014)) (node (node (lf 100615985488019) (lf 16107823216) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925158) (lf 130307497681061) (lf 3408169)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 132507057873069) (lf 3309933)) (node (lf 8486322021408760414342) (lf 1925339) (lf 974899) (lf 16912449543))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bb631e867e95d71ea4356800a8e831e643a047a180d6088a3cfc79f0f421e32364c7990d912ba631685b90a452b9e31684e90c392b963048ae38b1a19d24e1c30913852b862338469088e130a56fc92b0c56226a56ec64315b7124c33347518ea20fb256cc44108b12b5e4b4838695ab06c41074ad383a20c1a37fc4d9150e1bfc27a4ad1858a0bc2567c60d08a92b3625184569597126424249c586060c0413e89c49593185c2964ac78c0618143348ac58ede13d2561c06b07b9277616282de928b06c44eb4701928a1c024a0c941010d1dbe4ee876e9583159c3324abf8e6e0e1a368c6d1010d257e26c851292ab19344aa891285cb257c172413782ce04da35fc6bf0e012af607b80d2957707c417f4ab98a5e141a55bc10106052ad6312889a8e9b1d341f646ff937a1bfa559c0fd08cd2ac607e8300955f0d0417f4aad8c4624aa555c53f0a0d2aa607e830d06012a9e2998506954b27344ad4aa3856a17e2088c111043528662a085f892ab193447589071432193c3098954954303f44f54a9f83d20bfa54ec3bb0a152a6e49580ef13d52a660e8851694c3184c5304a978772142235ec7190e361af435f87b30ede19a430084f4952b0b1c4c04a9381fa0c0a548c4e10c660f1c2988528951f18ac0ed82ec951b012402582f0951713d4544c6010cc92a1e0ed82088ec70b143b141338c3a0c942218163026529fe52c872f92860b7a0e7c49914fd072e0e58011039d1b560c282b3061e0e621aec08706ba1b543c1872e950b251c3324a83838a0882540c161015e026236dc00b01b61ab43d486da94ff110c22d4a7d89c20ed4298850894f707141df850894f315f42f74a77888e118253ac0f9013129ce1a7838494e3110c22a4a6f854a0262536c57b14d7138c2824a69876a299e073845894cb01841db83dc94c716e40f8852492ab255453049f18c9a27c2530c3af08a9297e15c82a70131297621d809894b7188431c4a59900e18e430f86230c4a210441e882d14af20ec22080fd078e119a52ac4d909e9294e29c83c894a318f43324a4f8f421eca526c3c713d6185c2944a4b8c520d3c2d5893a8717028404f838a8d07059c24184c28d031a0c2fd86809493192418d4a478bfe180c33f4a4589ee290e4af82de948316f415285f6947f05740c34a3d8c520d541774a3b8c06199a51cc48708b528de1da8504946b16ac2ea4a33878e11aa518c12f13511bbe3a583ec8d831b043774a2f8c620c02516c37306ea0262515c8c10b0e2312514c0e5144f128c512c44108ad288e1b88300944307b41b682fc943f039408c4a1d849e094c2a4822e9437185c22b4a198c9e1944200447788ee11cc26a4a1793de275250ac36906d60262509c22303260892508c35f0601283e0f48302941b07b404c4a0b855a070c1124a09837a0882503c9af071928063128a00940b250c31c4a0389c21412500c6391286275a4ffc5950a0d1bb63d886ec93fb0e344d782e693f7161c28349f98c620de418049f783e208824fac5bd013127ce326867493e316e434949ef8ede18e435f87a293db196419249eb878e18cc23349e992ca0e324f3c63d13cb15d433249e381be111422c49e18e760e324efc6430ccd27763c887b493b70ed428449d983d20b5418149d7858a0b8a4eac4d909ed274e1b386310d25274600f83a3074a0f724e7c2e3139b257c27b49c383da270c1b189cb8c1e0c124e4c1e905aa0bf24e3c275138b057c04c49c386c60bf24e0c2a303da088a4a2c6bf0e351bc6214842b07bd1b0e36186f08e1b1e44386476b928a1daa4dfc2a301311e2e3c589bd8f621daa4ddc2250446064c0e649b98886115a4d5c61709ca26ac22c49b78c5e11924bdc63912ca0e2a39dc73b12f618e24dac3c70a5126ce2a082ad043d26c64d882a9055a23124d8c86b056a21f24d7c7170e6d26b606f811c8e0f1eac38348d391a6007a4d5c0df003d26a622280d28edb1e843b649a791421f6c00f49a582ce04ca4d1c08707da1b443d5874a93430ffc256496b8a0611623d7c97307191d8e1a7896b07091d863b187608ebf1ebc3d8875e933f1104233499d92e21e2a4c4c99b0f111ee64c487b88eeb1e843ba47298d861ca24cdc7bb0f7126663ba87a10f7d265e329861c932b1e843cf499389c214cc29249918ee61e6a4c7c44108c926363df87258f421c924c5c1db0a2926263dd87348e3f1b0c38f4987888211824c2c0df088a115a4a8c36712a11e563ca860693070ad40bf83988db318ac28a860505e11aee04386bb0db126060d582de80ef01dc05a497f836a0b7a4bec199040125ee36187a692a30c3c1b582b5013201944a8497983620b7a4bbc94f0f6525d616382e092e71cdc4b8c7b10f5d25be390879a92db112c30e47738f761dca4b5c2ed12d31cd4390c7bb0e41259e1c389658f3e1e8439c49638016021c35787ab0da11ace00586b18d661ac24b0c4f512bf1c6c4aec7910edd256e16382de92b30b1417049578d861cea4aac499093e10024a9c00b07da1ac43cc874c92a3088c11281930401253e35e8718929b190c332494b8cca252631c89478f5e25163d8879c92871e7438bc7b10e2d250636787a90e2124fe32a8657080124f629b81f104450ff61fe801e9277076c28a860505d924e60ef85ad0a2924de4848935876a1152499c2950709) (q (ReplayFast.packedGroup 6 0x2d9a5c3c52d11f52e0e4ba834917052e164d78384957b004c55e4b1d83562c72503ca0712e92e0e4d7838696ef2ddc23342e38c060b8a5c0c6d70e3527f60d589fc96ff0d441a986b696fb06b427a4b7b911a0074009801b0f212de627a878b8f16175a5bbc10309861182067c0cf0c392dd613e81fc96e719245b847b98c920d241c287b916e3189c2d5867c96df18ac0ed84d90a2d2b2e0098aca82cb05940b6848496db12cc25a89a295932b242354b6b90e621f42c6875380261d4a5b4c01b0ec92d9e00e801b00261e3a5b2c98d0cf92d8e39b871713012d8621989a296bf152c005c00b0e1608b23a9c01b003a1d4a5aec61708c12d6e14683849657007400d87969597007400d89a6957b007400d87668f9f00743e74a5381120afa4f6c62905d9254631685bf0a4523ae24981790285239e309845691c70a2c2ae89a291bf074417880ef042b046410a811a91b716fc273855691af03bc59548d385a608d40dd81e90342182c18182ff01f20db404c80650556086a467c0df01ea03cc08b8a2100ca0262466c2c50fc60b8445bc7170e452226271861c90df0b4c1b889ec90a70b6c16c83fa816b019c21d80b4906b037c55e481585920b2c35948018a161ff630b845881e70b6c22280f30262034a3fac66b0cca123424a863f0e991fb630984588fd3186c22d47e7905206c441f47e3858a0bba3e9c2c505d9149e293860b0a551f3e00d87b080f700f403d47cb95d61acc379874d0ae606e23e3c36912a1007e3fe801e8f3320043cc47978f8e1e5a3c8c7d70f211e3e3ef878e8f631fb446947838fe21e0a3bbc7f90eed1d9e3e587668ecb1fd43b2475d900a1d723aac7cf0ea91d4e3e987528f57194456547a98856294a200c7e908011cce3f38732874b01541d245cb80a6172a1e4c42b07911d1e3f48746878b108c1ce83c488031f8c200401d803a1002009c0130801006e00d8400803f238c00f479991ce007a3cbc815003d1e46444801e8f1f22dc00f478391ae007a3bbc8df003d1d9e41a801e8ecb236c00f475d91d6007a3aac853003d1d4e437801e8e8f233c00f4733919a007a1fdc3fb003d0e961d2801e874f0e9c00f43f187e2007a1d1c3a3003d0ea61d4801e8d731ccc35c47318e661cc2389c7330e251bf639986fc8dd71ccc37546e78e661b9a36fc7330dbd0fb63ae83ec810f1d74043400b8eba002a3a2c75d0e8d1ad63c186b48df31e6437c46f58f321bd2371c7990dc51b763cc86dc8e7b1e643a246ef8f561bba357c7ab0d5d1b363d586cc8d9f1ea436747058f521c12381c73d0e051c3e39e870e8c0f1ec4303472d8f621cb23a7c7910f1d1b5e3c887768c0f1e5c30344df8eca137a369c76709bd10fe3aa843e881f1d4c20743ed8e9e0fb2043c6d7010d1b3e36780868d6f1b4c043400b8d6e002a35ac6b500151ae635c800a941b0c3450649bf95fa26fa3b1c6290ec51d2e213874a93570ea44d54a4d8c6629325a8c6230c7124e6315893893070c3c4c14af18a822bc2565c4431595294e1d28a5294430b4c5104a3f816228fa51ec2cd1479282e29e8a0a93830c244e041e5809607920f0c04b03c1078e02581e2887f0e7c21f44df8742137a2d9c4270b6516c621385b0896f109425b43ad87360eb202cc04700b10f1602683c481e301240784a8186e22d424bec42d150101b6027806c887b10a421e410780a2041a084c0510211041602881048b9709dc4be41fd80a607f20fdc05303f508060298200898710b426145c9885e1722260c42d0981131621684c487930e941e44555885e172a0ffc05303fd09ee13d85548d0710b43414b5986ce1a841cc4b578b562d5626c851496a718cc1e3852295870f1c5614b518c62196434d49c785960b240d786b28d5f1abc005405b80b6086a3ddc4b10d351cae3dd872a815f02bc4e34b4f89ca06825a6c60509e92d2e08083008d5b002c0dc86ad0f521bca5a4c60505c51e563dd879480ef019c03b46e9846e0682358c12900161ac4374474b87da16c43a587ab0f012d1e4cd879a968b12c42304b438c6e040c1804b4188fa11e434a4b3f8cce25dc17345538aa61a540f6861505fd24fe452893e967b16dc3494b3b901206c440f4b3986ce0c1259bc1b112412cd62c5850c9667066c30e4b3186c21a5a597c1d104452cb635085b90be12cae06a81189653162c0e1850c964f169c2f844698b7e1a4a231c4630c1a11a2592c63d0ccd2c8e31983c708d12c8602b8118963f15643314ab58c422ad258ec1b110f12c6e1628a8e963318944484077887601da589c63d058a2bda4dfc9bf16250f061d183c0962f14d42dc85f6962b16dc2bf85f4941b0c0417f80f914191c6631e8718962717dc2fc841b0a9a100223dc47b08f21182556c62115592c4620b8b0f88260f5a586c61b08c92c2e1b2836301312c26194882c960f06d40d5885c960b0b144c049bf87460e941eb45c7856626fa2a9c6310d2e1a5421786150aa60bfc0f885c696070ddc1bc8098960303f408f4aff80ca02d234cc1b5103d1a5e34c86090d2d2bf621784290bed2bee2ba856f12412be62708522895f14ec28244ab895e0fcc2554a8380c62a0a57bc71905c1293e2708ae8927f1f6c04c48a18cb2228449f47198e32293c3334af5896211922aac55504852bce11a81a095e30adc577c0690445) (ReplayFast.packedGroup 6 0x31163d9899518892cb633586670ab218f459688b298b32b144f3493f8c5a24fa622c6390c463162246c48d188930d617382df01ae036430182c914761acc332848d092a30d2646c1b50aea0b7c30186649903203c640884c94eb18d453a4c8b8b6e274a640cc8b19012d2622a8457075603545a484f6990318e45a888ad1902229a645c1b10fb2227c3d3879d0e3e26f463982e705be13d427b80d701b20b24204873f95d61cfc1d64c87928e294262bca3b05bd24fe2e283690d25228645387d9113e315c0d181b1035206dc4268c87115a14e4407806b190227dc44182c519160b8406a80d70d6605e431c89f7110622943ec88a30f361e9c3908957180a0e1c1c68341069e0d2c14288b30d6e087c316809b053607bc46f893f115e05842dc88a10d35322e6408a0499131e7431c49f7861a27da643c62318ae06c442681b70352068c3ec889f114605e45a8879b0f4e1c844ab871f070e0e341a08265050a203c03588a918ea220c1628c0505c2035c35986b50d6e1b9414d80f1115e0bc4642c54103a2087a63ac06b061a03f408e89ad1392039c4d34c5798ea1c5c3ce8c5716a222b262bc7170f3a315a641c30d01f2047a640c625115231544414c7f8242057408e4c7d861a07c41118121023a05745374c7598ea1f6444f82df05ce0b2416580d915d61cfc2ff86390f3a26f427b84f508120eb24e6c45708aa03541d589cd05cd31ee06b86b298f320546354c7784ce098c28a4c7589b222b463a853918e6213263ac4d9115a135c639884d114e22a44078633078e14a44cf8a6503d603dc4d349f18d3a18b44f84c738bfa18140d88c718e5e18e2637c06b07bd31b60d481b7102a1abc635c0d705c131a616f860509ed31960d88c6498cf06a43594c65836a0a7a631c52f140531860d884fa98bf16d42738b5298bb16d4273852498b7138454886eb16a5297658b88e314b9293e2978a4e98b322b44538c578c72189444188a9101e31561e38bf2989b1e744b885650f4e255c62a879d12e22654333866b0c7e15dc6264c558912123c62048e38b7218b4348816d0d251c461a5834d0d761b3c38888e30912123c6178751053e159631f85650cc9238e36787110cce19ac31f864111c6268c2bb829e965f2cbc178476f8ede2942629c29b11c715b447141d78912123c37741d383ae074c4b14c3985c230e43334c518e421dcc178851701de0f0c2334c4f937a13ca102c2c512ae1c7c394820507092d9631485290a4607442d38b650fa5313639c87b3188a3102625c0e508b931263068458988f1224622c6410ccd310e3338665081612243a6420585da081416f4bf589922bb2450cbf5114131061c2838d180a0d2c61fc17b1345308e4de8c22987b0a5c0bd838c987718042794c3981aa121c22b4c37969a0b7a61ac5610e9930ce0d88208986303541734c2d8aba30b2617c28b11c6268c616c63f0cc9271e17389c705c130ae01a803f044130a6232830304fa05b41be4c278c4e16ac4af4c258c2e182c5594c23875613ca610c2d50c6a07dc183410588ce11840b580c50209307e231846715c2186c0b68b428d971b3c3658072973306c4455455b8ab62e625b6c44108a919162d58b710d0219145b64c1d81de118a60dc4e70c39306607384590072047260bc49908ad191e323867a94cf0edc5334b61886a2d8260ac1b114a9304e0bc84d4982315ac2eb4c0f858a25e2606c1bf038e0ff2605c4e10a51302630d8456980f25545de49fb8a7a27ea602c34d180705d41c34c0185e20bb435a81590dca03c25ffc11f023a06040764a6f856e29ba5fec2c5069e0bba508c2d314212f560d78bd497f70f1439e874c97f328141704bf7819a04225fac7ed082e239a53ac30b16160bfc18081f914e92fce31b80fd133d2fc616a82d707451bfe0d682910ad61bfa5f7c3b50ffa14223d7c7af0cd52fb62e18692933b29444ce85d697d72f842ba895d0f6a19925f4c665133a17525f3c56703622f96332897705bd2f8e4bb89de97c315d45be46eb84fe07ea094c31b063a152409486eb0ea12f7e080844913d505461a3838702a20c723a5c2670e952f76271850a97b70a241a8838497b314d45ebc63509d207dc2924bd58da22f4e0d286ae97a30d24576477f8af20fb43bf4a2f86ce28ba5e7ca8d0fa92f3627085310a0d2f2e4b283849793111c30e4a338c6628ca5e3c2cd05dd2f16272850a978701e40224bc1841e062c10641e583ca08323ccc903003a004c00d8798977f0a641c247cf91de1f3a595c6510c9e20640098b2a977b161c33a4b6997722da25ddcb670b1a23122ccc58f0b322eda5dcc5870b262ede47f801d0026006c00f4b69924223dc2c6801d00262da25d3c58f174d2ed643e858710f12ece4218587107d2ec6148829910d52b4e1a08ad296572064327865116552ebe163831c975b05e41c340278412009c1064bab86922d6a5d4cb9b059a221a5d3c59512412e961d383a90c392e8e482869f11712e86144834507092e7e5cf88c90d3a23125cfc69f0d4624ba288c51104192e7621384250cf52e6e1cf83a10f292e5642b8b94973315a43a64b97869219fa5cac013003a006c3aa4b9386922dca5c8c74f0e352e3e2d586270cf512be1d884ae971b0ec42988504971726bc16f47cf80261f3a5c4c5d70682169c3494b679176))) (q (q (ReplayFast.packedGroup 6 0x34da69fc06b0de1325614989a295fb148c31988f293db23ec0f8888c89ff23fc214842f09fe22ec15a87638a8217da27fc8ff09fe1d8c47b853d15fa084c378476390e615641fc83ef09da168c3b18907192a18b46a588fa8ec706d40e886210ed623ec29b81f115fa223414287628a070b141a789ec89ff21cc47f83f907de35342d18d3f09fe140a6aac3410686332434d4d3f87f20fbc2d18d550a7a10ac21688f308c2185c69f4d558c16140e29e842b08520f5c2818d3e9a9b23fc6a688fb07ee0fe46a58b68992b193434e8c949aa718dc4794d518e3e256a683cd070e35353e3ce8b509a9b14dc2ce4d4b8ab2352631186390f3a26f40da8a549a8f34dc42b4d458d36350e31788f29a8329cc4b98a509a7f276c4774d3d8e820eb269dc7b31a7326545a84b31885a10bc5984d378de201ac40c4ac98c662b2269ac96f0c7134ce0d88a4318292a165428b508d2f1a7c34b4d318d3e3252697c62313de33023c5c2950ad61e2c6604d2d8f3e175a695c9af12b10bce0d8891e85d70bcc2ff82ea9a531c6c4a7895d0f662a2a693c63503ee308408782fe9a4b18142fe82ec9a4708143d34af383d62bca397ccbf058a1cba643cc8714b5348639d8384966f2cdc430496592ca2efa3b5c6390ed6295254ec1bf0b2e2a7268fc5830b2e007268ec3b701d2116268dc4870cd134661aa89ec9a2f1c5c4b88a3b05c126861fa89a09a2b126424f8b7a9a270e341c382e705be0a5c5bf8d1181b22052687c61518c534361df87e89a1717dc20a85f09a1314ec6774d0792ba2952682c2c70f361e9c3ce872b0e3e25c418f82df04961992681c94f0f66279a3c2c0870f092cf632a8b3c9a0315ec2834cff8ae633f6247866a99f705a417f81a104f20df267cc1af034a1aca67bc62d0a4e148c30884e913a624fc0fd4cf586160c02579c2d909d206ec5794bfd8c522ff2679c2390afe16d42ab4cf18cb615441924cef8c2e1412676c7fd0a0933ae51b83b50ff933a64aa8ce7893219d2672c1b51101233e00a88ce97f70e745fd48d3802e234a664c6590caa195c20c45a580a60154293459d885610bc29342c18b3a0fd42d242bd857a022c1604c2f853630ba649cc95192531f629b8c7c96c310845b041d38096074a49dc62b1275233e18688ce995307146544c9f8612327a5fdc42517f5331630b8cc481ff005407f473f87361cfa5bbc63716ed234e18688d2938b32dc4e24abd8a662af265fc6250c71316e2988c5a99630aac66442f78c1e0bda656c53f1961327629f8cac98c71a8464e4ab38c6e2aca55cc4e115712e362708b8c895f16242574835889220d25b5c59916d52ade31b8ab698bf18dc65f4bb98a6a317a5dac58718c516662c28598974f16045dc4acb974e2ed246dc65511b5254627389508ea721cc3a94419914a2b2a079c0df01e501ee20c807a8f5301543d443c980aa0f22671c385071a0d140bd86b6999f241c0098cce99c306640fe4cdf8532082266ec2090e020b7a66dc0250db53366056806c99af10340a24bd385c20b7c06c8bd295af2b5c3e94cd58ab219aa669c9770cd533461da8458999f241c00e801b0eb93336305850699970e6419586a4995314fc1dc8cb1195214321c1c2b30705016e159805a9993070402d4c9f8a7218d40f883c7193e14a415982a31991327e0f88539193e26d25fdc4b317f52a0e29f8a82993f186430581f10a72327a605c53f0a0929ae1da853f14d511ae2998c0a85ef186c17b846a999318645858b430131331e16981ed06da0bfa662c45508ae010406283a899870bfc30d8460998306d42b58a54997f1124080846a997b2cb46214169860605a417f4cbb8c7a19ea65cc65906e21a4a172c56b036a0b9452a4cb780a2014c1814cb5843a00dc1114a9f85aa2a7a659c61708b532c603183b907b532be0d386b2993f327c17f822300d22c2a2d7c62706a216bc33e4cad80c632ae0e282249953105421e4ca78ace2672652c8bf052a21da64cc8c3052a21ea3b7c5670ede3262651c3c707b9328635d85610ae61d4264fc04f00a6088a64ec369193716f43494c998ace295264bc62716ad03fe16b8b0b01fe026264ac42f085a1a42649c099142a0e640b086948aab15342aa40ff81fe0c02648c06b04490e0e034822484c305ec1c1831b031a09844b14c8f85aa07dc1814c81823600d408f403980720f0263ac2d50749311631e8ada956f0b5c55b4abd89c207140de83a50a5119a638b897105be180c33449cb90722af217ec9cb05f914ae3198539078e14aa5e4c6570c5e2f2259cc01d1671112e22580c709092ce600d801308020b745d24b2d8c7e15843324ac783a2086a450c3ab08b91f1e2d585148d7b3204450889d0d7a189444183090f8e203a35ec6bd101d0c1618782b305462c2c04c80f906091af6450889d19020c3c35e8c75110527d607a89ac8d7b228444e86390f4e1c7c35e88b1058a0b7c0da833510d11f1e30f86230c4222b445488b303e203f459c46bd9902228444e84930f8e0ad415488af10d2159c0da86bd158e0b7a3e3c4930f8e22bc2b38c450cd51f1e64088a1113a203c2a087c68fb706a40db80d70f951f1e5968493188a22943ed866b0cce156431e88b30d421f1c2f886d5130627d263ac8a50fb622a407e88a700d631d408f818516152cb62498537165a) (ReplayFast.packedGroup 6 0xc0a1c5c4e90c2e0f1c4f5898716ee014423c8cc4811b02344f68818811b23bc046842b085a23cc4c3862f14b6241a04bc295012b0d0c1c2408d812e229404a88bb0716240c04687a712ae0cc4197883910e60a54214c1790719074e37c8b7e812f10a41a0809511760e2c48180970692074c4464429811a0e2c48187a712ae025445d893310e62eb419c8838883f18dc1698aa886ff1cf41e242f782f60a6c1c641d391fe241a04bc09511761e9c38f897512b602344ab879b0e420d0c1c2829b0516107a04ac38b12060254483864d1a8634c204ac2f706821e6c4cd81d3011a025c04a8677085222941bf8b730b3a23ea214c2f711e60d043cd8721085610b41af888d183a1f8a17bc42f120e0bdc6a98428885f0e2c481842d085e1a5a214c88d0f36266c390838b120602343a388a50c1210a451e8b7303a203bc47d8ac911e51d1e1c5832b12050bde1c5890305ee0cac45242f790320e2c48182f7111a18243d3871f0f361c840e987e301de256406a806b03a60c3c08e44298716240c166860905d90bde214881911e610ac21680fd05ee33d2214c1d30612215c47d8a9f0f3a26f4215842905fe0b5c3a38af9195a23da57cc38b12060234660833510e5215e0e9842b085e07c417f86190a590e2e42b838b120d27b60e989ed0c46189447d88f3111a03f4564485791de23cc220863d10ae22341628a5b15ab1e9c3ce871f12e230e242bc8f308562bf20e9c1d310ad2a06395895712e20c741c281510cce11cc617499d852a15bc4ce459d83e214e42ce49638c0e13740dc48cb92ae0e1a3f2ca0512b1107e01688cb0fca107c1c387e30fa602e40a986f18316258a20cc739132a32fa1fcc56d19f9074e046809504061064598888d0c4a18e43d389570e3e1c0c0e988bb05320c445df838d12b229cc0b880d5120e355440c862d0c5e23ec08481db170e045a1fbc22d063d0fbe3218ad483a7074c0468b31111a189431c879d12e21e9c38f83f707f20fbc1628c2d12b20b7c4c081af034a21cc199832713962294378849513bd1bc60e988cb0fca107c2468c7a883330cc05b808d03a60fdc1fc83ef0c721e9c3ce89570e0625c461686f108322a04439832d064e272c45d848d05322efc1c6815502ee2be462fc56d092a19aa57cc8cb0fca107c3a689a319f209b410446f1811a074c61986390f3a25c461687a70e3e02dc46587e5083e190c1638af913be252c16f84730ada1bc2619c42b085a189462f888c970f015c1064a8183a602342b78a8095f31e744b887a70e3e1e6c39581d30c86023446587e5058e34144ba831f063a30b416f802d031a09a40054a8183a610b421781ab190e241c540872f11192b562b78664959310ac216842f15911826216842f06820d5434b890683a72cc444681d31176240c046832b066a2294439829103562a5438d87170d7e1e741048a5b03b6182448388fb0c5a34c20e9c1d31a8125ee68882e691ff10b4217864d0c621a6a3b5c79b0c710e2e479862f1a7d074e31286390f361c8416281d3120e0d3c57c41d383a623dc31286390f361c8466482c50c4a10ac2178b1b05da23ec0e884e10c5a14b20e9c08d0c4a18e43d38703053206c454388fb03a6241c3168d3e83a7023431286390f4e1c7c4a2870305322b540128c3312ae1e6c39088cb083e0d3c5fe897b071602e40ba81d28de333e43a645eb890e2c9227fc445074d07ee0cc81fa811b206469b8903085e10a427f88ff170e17cc215842d0bd6358c439808d11760ad442b8d3f0c1623cc3788b5308c623bc0868ceb11ee15d43b54d3f885610b46b0408d812e02341c08d3f0575358e47f8b8709fe10a421785f30bde34dc215842d055e1a9c6a18d6191e6261c4774af995f223ca6aac42d07de10bc6aa4d5f81ea0c0a6aec1ab05cd34de5c384ff11fe10a421785f30bde1a8c34e890711760a141fb8097011a0fe41f78d5d08320cbc69b82ba9abb10ac2168349070a1cd439088f31032118c2f580ef147a2232558c6371561356e1a18bac9ab3016436486b698bf317c4794d45805e20525aecb5d0a59332621683ef085e0d041a18cc91a89352e4ab83849a832cc44464b8791fe35042a088568c131824308842b085e07440ed8b869a330b3468c4d419a822cc444686250c721e6c39088f30c4a10ac21682c5183a0bc26a0c8ff166222340ed8d4095f310ac216842f151e0bb417788fb03a203bc56445eb88562be227fc8ff0bd614ec27f4d418a6a23ea3b5c88d0c4a06b43b588fa89ff2cc444686250c72156427f8d410bd614d447f4d4191ee1e744de8c1511f52cc62158b3095fb2fcc40c45eb89fe1564215842d0bd623bc6a088fb15fa18d44c388f295fb1674101842b012e10bc0fd819d15f9350647b81b111ee3136311876a9663206457cc8ef17e623ca2f5c4ff0ab223fc21583f7085e162c5d3887312062cc445d828d0bd6241c31e8d41150a223447d863515f117ae14688cb0fca10ac20f8a4f11f62a145a885eb189a2232598cd4b1ab2241c3508b31114a190c4a54d599a96355e31e894a9a8f06c41054c7b98f61d322f5c3f707f210b41f7842f0c8618f420c8a81120d13fe47f84ff10ae0ab4214842f0ec623fc2f58d4693db188c31289ec9a9b02e417844ff89fe215a6a5c42b0c42188c4838a4f11f513fe47f84ff0bd6)) (q (ReplayFast.packedGroup 6 0x2ba410186250bf617fc5878bb51126223c44c81b105be29144a783ab0f662aa43338c2b1aa92ed655a83c717e6309448589110e8e328c4874b0f95ee1a145748203156a18942ff8b0f1126223c0d88a2905be355440c894f02f20a6439c8387195a225a587c0fd156a17f42ff83c715422c8c5f98c25088e242c0d882df0e36257427a8559161e27cc5da8139103212a414c841319b2243a5dac5ff121606c416f871b12ba080c55a8d550672330443a853510ae243a587cab50c3e1a74343890f0a5a074466e4af78d0a2ba448a8909036217ec2ff8af712360b7c522894f07561ecc5548667185620f257bc1b1156a17fc16f8a45129e0eac39c82b1107a05e440c838705320d044f88918949f13841e38c5b0a622a444a8819b03262f245e685930039017607e83c715422f7c2988a9116462544223805303f207dc25f83a701320174009468d83020462342cae9156a189430f868d117e221434288bc8d1b2ba4587868d0c4a223c55a83c7154214c4548895103ee1052346cae90c4a187c55a86850d1a2bdc44c468d8c4a187c55a8685145220b43468a4f112d1a3614c8819034629f2342c44114d2138407e8bf308ca31d430e86550d0a1a346d28c211b312c3e4848b0f176a31f2587cae9161e31f661c891a961f0a6453e83b503460ac440c883c95d3206c63e8625101a207455a861f088235cc4118d93020216e42208c1f078e2ee45ec8535130e1e5c57484b9076e004c5878cc49b2727ac40e4d73903a1104408881f04062cec2e682991ae6206440384a310e531f6408881b09c2207455a8c7d104616e46c94c7d853220741018c7d14fa201c0d188189857121c6254ab58c42244c310891d104e315455a446b861a07c4615846b18ea0c0a6d3c30d03e20bf258bc43b162d0c160f883049adf195c6b74da588b2115c5a08d3e88d319542344253897e0262038c57100e2094a6d1c2b90bf136860f8830504452b1656286649b3f195c25c869a9b3b0efc6cdc1c70a15366606f83a49b2f06140bf8098942303f45084d958cae12e43484d938a5e2d4a5e1c0e3178527fe0e189fe9b23006c3cb4d8f8236048407d8065013136361a5828b0709362e0c080989b1302ec36d48db8026006c00e8764847308e446d4d87893634fa66ec5ff03620a6466e493d93da24f26c2c1f1061a282404c86191b0717146b64d81876e1162158c4a3189501de158818100ed02ce2f780b30be135fe0fb8528941332dc4e2890280eb07a45044045838a01d40224d7d8116061a57bc5fb0bfe110449a83b515ed29162fe85ff148935ee65b89c505fe0c040fc80f9013135e60338d7484c305d41304d7780ce02626bac181024135ce404882510461d1c40f4adf95be189c3148894903305e440c4c2b80be0c340f882fd060622ec61580af022d35c602f8c81023a02bc01f821a95a70e1456982068e97151c3a54d6f89721a526b6c52d0f5214926b5c5810a1535a63118916917718640f88529196a31d2345c1f108822f7c1e385390a56307c230852912a212e4345861909d22e9445d801294bb14cc2708a7b1aca18722d2c5370b72169458c891b0c9a1a744f888e306ee27b452e4d6786e20b4c1834d6583e231d42354d63885e16724dacd3f0a110e2e1c589b4999f127c24c8cce98eb0b5c63a4d618026006c00e87829aab1f9c53f4a398f3a25c43d3871f0c2625d44ef80d51471354e00981c8882b2a4402983c70a6213842238449074e1f3c1dc8b8d082a142401b83da9a872c6469489189a8300743bb4d3f877e0eec69bc4011a63006c00e83a29a531a842dc89d29a3f006c00e80130eed347624f859313e52ed61da84e10a622ed451b8919174e110424c89349a23139430e4d058776165c2864cf78d420f1c2dc853519ed288e1698a2299e734a416f4cc99992243266cc5b90a6a17ba664c909121e293e1e38a4e9983242441d83c7094a12744a887ce995b0d044f84ca38a6a2ba264fc3b708b931ee32c8c7a98fb11041da8531078e0f741eb8d1d19b131ee169861c95ef116424380d515ed30e62fd85ff0a62138453e8a37034615645f24bbb918a15f45dd4c338b1a10dc2f74c1f80a201542334c1d938a1a5434984bf0b7a02625c5c05100a60bf25c3c2d70f612ce61d58ae0966313840e18508963b16e42924b0b866a219a581c91110ea2bf619c883a95f3127c5b34ae1890e117256dcb07163a2122564c617089a142a554c5fb15b529d62208934811b023464f45c7811a171a537c08d1a3d0c16046830494bf023459c40ff811a03fa52ec08d14b928b60468c1e942b023463e4a0d811a29d24f6c08d14dd004e04680128037023400d48cf811a233a469c08d11a50076046801c939f023458540af811a02ba4e2c08d160525860468a2c920f023450a4903811a283247fc08d138923ee0468ae091ef023452f4099811a0262479c4e10b1628da477c96105bd22ee03183b3194510e6341846480bb01741d9843907c1228645084f8808311540208456914b02b4059822290e717f42ff845510e6115a38cc71905bd2236273865b19e521ce06a83ab139d215e2fe856b16f920e6565887f0b1624b240cc5ff0f332e2c1c647478bf617fc5f3469780aa2742304c3b508b9167648888450942126c3cc442f8946126424f89ca885b0d241c3442b85a6) (ReplayFast.packedGroup 6 0x23ec353c28d0356260410782e705920b2c0238cda8d1b2d443ce89710f4e1c7c4ab868d15a61a9c593883d16a21e9c4ab871f0f3a25c45868b2782f20e1c1c68297188a240447287ff1a262dfc0d78c790e892c3631b8b510f3a25c43d389570f36266c41d8845133e18f45428b250786156424384cf098e2c3422e838d1976210c1e68285164d2f7e3d389570f36266c576838702f22112569c68d16a21e9c4ab8703096a1c7c5698909107a23c43f788d502f2344c1c681a303620a6448a89190a762fba5e4c42f10752b4e197882b10ea1f44438886d02f211046898459076a2b6a346cb510f4e255c38184b50f3a25c43cd877306621a3447dc32d10ed1a361698637065a1a3443f8875060e2c944cf844103a2121c1e189350a2e136443c468d8c6e0dbc346805511f512d614681ab13fa12d410746ed851a06ac4fe8ad3096b05c4590436d9aba21a20a3c2970d6d00ae0bc834106de0db41c380990e6a1cdc04d899b0dda1c5c0a382e105ce00ac3018a47102a16bc25a86b6899b1e6c3d3899b12ae19fc26683868d1b0dbc1b68099009e1a325dac61b18ea2aca30fc61f08592c362d586370ee6266c28985190c0207445b8867b068212c4586830697571e042d94b978376086c15082ab0131057e0af8d7d06f92e160f6821a808b0ee40228ca913da32725bcc36f13912dd602f80e31632045c0be809884c300b416383490c921e6c3d3872b12ae0c74216826107092c660328181022d2c560be8d8a8cf3180433c8514961719245cb44c989920e1a57bc2d308562dd41804ae784ee338255ac565187e27f253bc28d152a2d6c0d589fd041205d40bd81d906b929163a2897a946320f443b8a0f82f227f2027c04f1aed281e2ca8bc493fb0a341c6497b852e2dfa49fc17302ee1ada3a2ccf910ad1bee3a286fa90e70d4c601485792f60b7a40cc34917ea10b23a3c74710b1000600080da8e8f23b446887eb114e0b1c3248349085a256c4ba831d070a06bc13045fd81ca17f2345c635191d187e4d7895a8bff037407187828bfb037407187b08bf70b4c07a8a308b4b0a344fe44398356256c4d78baa877b0b5c22481010872034a182c64f18350bce2748d7e80b7016c6b486230c4a225441080fd155a187c1798367061633d430d82d705aa2c3c48642f380b635a43118625112a208430f82f3121a0c0e18680fd17e601ac4d6811d01ce31d4507877685e7188c02d890d00b6188c42f8303123e0bcc4618305124e20842fd85ff077a24a416f8a45129e0eac3d98aa90cce30ac42043bd80b635a4556861f0c462084312889501fa110423284b9183e1934514869d10e6210460e849f103210ec5228285051a0eac43d8459162a037c0738d408607016c31188c3121a016c3118305124e217c4108d690c3e11041818a69183e0a341da853b10f626ac2c58504860b016c311885f104235a414c890d0606247c1798747103224a451488408607188c312805b112a20845568d690c3e11045348c1f076a11644d580d501ca31ec42088ad02f2281a02dc62500b61692055c12f01a5016e05581f100b6187c34580fd061a0c0a055cae700b702ac1de8ab50bf6187c40e891b10b60c340f885fd06ce369c54f8b8b05fe03d407c8d85060a186430a8a830f06061402d8d6d1a86245401d85a70ace2bfc2188be88bfb0ef442d881d156a22fc42b881d077a216c1868ab50c3e17f46d38b8b123203e46c28065127902ae31280ab0b4b187c55a8b19101a0ef42d2884a84a7094c34a45a5878e01ac29c8ac312a20f7c2088b7b097229da055cab50c9a0ef430f868b0b4a1a7c1b38d29061624fc5c583351b2e0e6418282bf01562c0442d45a58d16187c2d280fd16160c340f8830395ee0c0a587c0fd17e630641d24a8383e22a0c6b24b0b8b4a2b9e34583bd149f315442c45a58d16197c1de8ab5117e216c2d289190bfa215e1a08371115207c4186806b0a7227dc11181a3050a2e144ad45fd877a216c0f8830d156a17f430f8da717160bfc54f80f501f218643c18d851ada2a0c65885a7122a329443b856b036a2de2130c0bb04c11a2e40d8ab5077a202440e861f0d151a1624f8ae8877b215c3428203156a18941de8b191132223c61c88930e8e293a1decae70d0a2ad430f8367077a03f467a8af78c362a821decab50d0a0d9c573830b1716187c57b86150caa195c67a82ff1ac203d40fb83f112120ef407387ec95ef242442b891b0bf617fc3428ab51a862f9c61c891495cf215c3428203156a20744128ae7103e1d1c67b882295cf30e440d4a4f99ee225a42bc68504062ad431285ff15ce2bdc5878a4f112606c416f871b12ba33dc44b88571615293e55a8203149d2c3e55a86850d3e193430f836701fa0c2c4e98cf505fa186c2908ab295ef2b9c55a864d0d0a18942ff880d1a520cd4411880b03560a444c0871b0d7e2574104885703a22a4440f4ae9802600746c84ae7956a1a1434f864d127e080c2ff861f1632350c40e8367061634a434a8b8b1b2e0cd41cc8877057e2604044871b0982257423c848110ae24dc48a468595d217ec2ff868515ee23040d88ae7118e0b7c522894f07561ecc3338487092622f4625883095cf1a1457b88c10362189444288bf15d22ad452283ab117a19342208bf308b2039c06f83a518ea2b9a57bcaf70d0a)))) (q (q (q (ReplayFast.packedGroup 6 0xc3403580fd023e014c280815f015e0df464e89ad18491406186806b01fa047c18082fd0c362ed40f6846512fa32721bec53f061a01ac07e811f05a6194c20f88ff015e02c464e822507c203b428080cb0c390116087830d00a601ac47d8045122a024618680fd06da16944ec80e307490116186806b11f614fc03a89d10d2e038c1e48c7f0089014e0288053011e02445c5842b06f923ee07a80dd02391a5e1b685a501c6037434b48ef8c06180447747b989c6155a3aacaf5171d1a9e14c87b88b4b03f4516451d9862116221cc49915f1043e21c810f1186147462a88be8a3b10e445e44c9988a1edc0cec9570e3e067221cc10f0992217c21c80d50a3a218c42c80e501ce037c414875502f2124c16a8d271a2e0d0455f451d8992043c42f86350872035442c80e501ce037c414875502f20b542748b83109a265c220885a899310e4087851d099218e447d8a5701ca1d1a264c63905a61e9c3ce88fb12ae1c7c4b885a501ca039c06f8845149e1d9c5928d27068213245ef45a591f620ec3ce89710f4e255c3f588d111da24445288b25065a2f6c439840b09121a9a28ec6390a3a25ec21c80d50f4e255c38f89751212228c3ec889f01ca067441e451d8c7225ec21c810f0f4e1694072851d1079293e3fb88dd11f20674420497b88720354087863701fa169407280e701be267c2208bb5074a1194258897b149e2ad452c8bad0e6a1cdc4cd8717148e0b8255ac7a714ae255c5d64a4f86820d2469388ac92f7265c27488410a3a20663d386388b4b18e43a3810f0f4e1474198883a887310e442d8439021e293c42f42618f4e1c7c13044398c721e9c38f89570b4a10e40bc8bad071a21cc5ed8349052e228c3ec889f077a1ada21cc79d12e21e9c4ab879b1336169452b897b103216944bd890917ea10e4454497b8b4a043c4bd87470f36266c31b80fd088211942588c5512522f44456497b945225ea52bc7a70e3e20bc41987c9106e09864ba826112b525ee2d287468d4f2ad443a45a5821e169431c86a711f71e744b887a70e3e255c59346a78f4e147638f895702f20e1c1a086a711f6147447887ef11aa067228ec63505a603f4183899f088214744cb48fb8e3e255c47687eb11a20672353c71f12ae1fdc46e88f90339169631c810f0b4a210441e863514ad1696198879d12e21e9c4ab85a511e21fbc46a891b14a22c944398bdb0912102c55a88fa8b4b1e744b887a705a618dc07e85a50d4e2c942438a250dd91d1663984f68ddb0cb443a46a7865a21fa2d2c70312ae1bb20cec19d077b1d141658c6a833b2f6c49f838712f60e32087c19d117e0ef40ce810f0b4a03545a887a70e3e30aa2d2c0fd0c6e1f7c28782d308562bdc1808019002207cc1b78099009e047c0c0883101aa03b46128b51118e1e742498d16877b067408788bf06db18dc07e8a2d134e30e408e419d833a0db408783bd01aa039407385a5107a05e45c188a88b4b18dc07e8441176a30a418043bd833a307c0ce836d18361a9a0cec36d077a0394087850f0b4a06745ffcd3b17fd0676169863701fa1104215830115ee11940ce836f0986316e32e861c8b4b0db41de80df01ce039406a810f184a216c41e81790b4a0cbc43b4c258ca60b4c31b80fd088210ac65b8ba5033a265a5f0c4d917c12ffe48d8c4510790db66128bff121203f41b64c3f8c7a1336266863897ff143c087890905a618dc07e8cb715ee10ac1808019002207cc1b78099009e2ffa612cc250e8e2d4261cc06118e9309608782d31212269e31b80fd023a046c05488fe821f043c42788bd16a21e9c3ce871f12e2269c06a80e501ce037c418878f1856309462288c6985725d444e4c2581aa2d443d3871f117e0b5431b8441132e139446081b105cd269e08788bd183622fa346c53b19d512d6204873e821f1a3425a810f06db03541b6884d10b22e0c072817910510db606a8b510f4e1e743a389570e3e25c407280e701be25d44d3882f0d7a0db41738b271156068c45484e5140e16542838637079a267a25ac68d096a307e5a88747183e306e07e8c1a983f1e744b887a712ae1e6c4cd881992362c9440c88a8983b06c44ad44b58d1a12d407e86a790b62d443d3874712ae1c7c3818c1d02722fd421c889f0d4d12d625a88591836216a25ac68d16a21e9c4ab8703096a1d1c5fa8c1b183b20f40bc842d1151306e31b899f0882119422b845908f20f3c261816102312fd6514833910ed1d1e3d3871f12ae1e6c39587469463259c5a8468d85a61a3442c83bd01aa043c07280e701be20a43aa817910b618dc2208a31132e218c586c49315a7345c6444a31833a0c1c5a8834112cd0ef63468859146220a442d80fd077a218c522c94918890ef616986530c6e0ef44cf844100aa115c232861d08b20ebc1db8479075213ac5ca4a318d1a2164198886310b60cb44248d3b08822c944f38487126a2172346cb510f4e1e744ab871f0e0625c434680d5146229145ed8873164e0b8417388330f9220dc16482cb035e1abc61e86d0948b2d443d3871f0e0628c44ab80d505ce06ac5698179070e0cbc1708871071a21b43e882cb14892b4e197882a946304e407288d1065a1a9c43a468d96a21e744b887a70e3e255c34680fd15a628c4593883c94632d443d38957065e28c2569cb510f4e1c0c38f813911aa) (ReplayFast.packedGroup 6 0xa06281802b099a1a0c0158503157e2ad41a78c3f0501287e0778171143d0a0648087ff11ca0a04072844108b20ed44918acd14ee22c2566c32d14fe21fa55fc899157e29144164abf8c7a11040728cd1112630fc0a7832d10ce15d44a549fb80d60482281c50313f61a0c55a828105620ce41da8877122a29fe0da872e8a071a0c51489fb069e2abc140c2c50f9220cc52c8a7f0f361e9c390871f0a062ff44ac80b9050127ee34184c9005622442208a29105a05e4533897b06a60d440a7832f10ce20643eb888b110e1f544ab871f071a0a4c14a86b70f16225c42b8893034627ec1da89aa8f171b4435b8c6d10ad1a0e0158683111e1e2c45e4ab780be0472341c8bd0d0623b446887eb156a20ec1988a77114d2ad61a78aaf88322eb253bc261197d295e0de87b0949f068c4ee46818386333233cc34f0cf21a02525ca4b16a11a5e46380e50d2e124c418469781aa2c4a1bec0df06f913de275893a8993132427b869710622914463469789921a5c45f42eb85d623364ea88c28d2f1a5c220802b0992213c44288cd06aa227452780d501be039c3c789590e2e1e745a888c30c662632466c02b110a110452b80d512b2233438a80ef0e4227ac58d88c294af1104527c459076a23045028c0e949725bc58d44f789921a5c4cb88bf118e039422084f6945b0bac4614997945222fa4c8c8e50c7a2e6a014c0290db52636274893b85b2265a266c891099a246a175c9eb078e0baa3e0c0e50daf110466844f788ae121c4a48b248993132442d84c9127600ac44844c980561a5c3e084c91096133443144c98882132427b898d069e1b5c10287b7098e2c924c6c92312db06c439744f7869e13dc668817901aa28b227bc34f19a203946918a5889931f54443888b113218f4264882d01ca334444981b118e618e44a587a70f3a158438f89bd12e2310c16f82e71a8a13da3e0c697005628a43e0884b132220a23e0c02b0d2e28a43e0893b869e081440c47c18faa221c445882d033a206233cc6790f82180c54747c18b562dc433c899912751c9e3248d19131a19fa392c2db12d91b5e1a782050f862bb233cc7250f7e1c9c36b81db0cf22dc2340c34f0b561a043e187c10e521b5c52546978d2e22f2523c1db16a928b669583868d2f1a5c3418991869e25ee0bc896792ce18e234bc697107523ee02183dc8f172444266c63d069e1332376c99b0e421bb23a3c02700b11bb61e38b2305d703bc175469790b21a0c34b863885d718cc17582ef03a2180c523867d0962169c5ae4697869e1e9c4ab874716b61bb2029c06100a51a0e015888e8157037405545a59a7e116a055c2db01ee02aa280cb6316b50dfe294852302bf064c375414f869e0d2444140ab889202aa015c02b02be053c1b6c91d00d60c3431b80fd17e60db44ec842a850300b40c586da83af075c368414f829e00ac0af8c55123909e6164823385961b6a0a7c02b1192057c48e82e910ca200c482892b16a21e9c38f870312ae29dc44088e90c6e03f422084650d0609e44238179071a0e1c1de829705120d0435b814f068e130c459865d05a60c94183823319c109e60728c1a82bf00ac489410f92ea22cc1968d5d110102be0da82e681232e845ea40538772071c5e140458f36266c5b9402b815e043c186802b0c6a014c1bf8281121218d418680e5012203e403585391af227dc0908099034605c4663861f115100ae022802b02be2ffc48b415f808a00ac1e4810f061a242448d80e500d61a5c31e88fb023a31fc48a805104f22464058c56712950246072830d023a046c58c805f11fe186c5f884588057043c186863701fa0db42d2809100a6276406a83c300d6047c0b880b103a210ac48687eb11a223b441d891102be124c5c1890b114e00ac280442b935a039c1d24045808a02be08780af117d0df6073878e815f0c3431b80fd00d627641be88bc808b02bc215804489f707c431a8533157a27da215c10f061a18d4029837f050307c431a830d107a05e431c88d50fde23c43d3826112ae22a41c382d3155d02be0878045061a18d4029837f03e218d4186890901ca128c0578a1b0c3635b40b482ff050202640328d7486ff07c431a830d01fa169455b8da713b235c41d24091861a0db406e809084f301ac13c42fb8b561e2a13cc54113da2994215404584f20dfc02286370c1a043c18688f10fde235441e81790c721e9c130895711520e1c1c68341050a01ac27d82fb0446150448c832f194913ee1868c1909f5232e0358697876a14fc1ee44fb861a04744e480df0f0509e613c804486ff011430680af04f318dc48440af81ca2b32022c10f061a0114057827900a6245c18684d916a21e6c3d3877312ae23c43f788d5107a09840bc86bd070e0b4c1a082ff1206074404d851706fe2dfa215ca1313a109e6087830d015e03f4035811f0162074402289d906fa16941e1815f921a136431c89910a2d02c6215815f05f902be087806b008a0c3402988fb0122242407284a3056235e463f812108ae239c50d83b7075e02640b8861b08862e940f68cc71206007467d834104f20a040d185570ab20ac41d584fb11961dc2022c10f061a014c02280af07922454035830d0a7e01d41ef83dd077227445f880f5023e02c447f40af80d60c3407e836d13b202bc485837d81fa11044d68b0e815f)) (q (ReplayFast.packedGroup 6 0x1f3a5a5c2d7169533960c686b299c315040e183b5166925ce1a18add12e62eb2618cd3f1861337e4ef897712e933760de821c99b71d343208c4299a706d44ee4969870e25a43f14c67836e319a5b5ca6f0a1516662cc8b6b0afa21f2662c4470972119264dc09912c2326a660c5b90a6e27b445285f6943310ec50c4c958c6202644e285c50d2504b6317833113e632542be8a5f16ae111c25c84850b7a1a54096837a996f0b14163888296d32e9c5b4857d124132b60d181ab166a21ea654c8ad194f0cb443d4ca386e20bfa64fc343113132562c684a513e5323e200801b1749059e0b38483098131f64788c7c934b120c4d24c7d91aa1fbc4d14c7b8c622a7a63cc5770cd52a2e2b38a8a85a32e7431e890084530b441148a4898db1acc40a81a705bd1d2e1d8874a8e8b188414a8d20808b188433b83810089050e0d887448247048c0a14c6b8c0a13e262cc04108aa0ebc69b40ad865a219a01bc3b507ba0f5c056806d006e00d45f74c41852a21824d7c9af13f930fe419832d10d930e606a895897d3184c327865117d11d2e2c4850c88df2944592840b08de1d2a614c1b5185130c62c4850489b7136c2894c2b88ae115402080e1074530a62ba8c58984b138c6804c1f876a14fc34bc9db0d2e2fba60dc1f305f9305e0738c9e98230efc6084297852e2afa608c0e708b90bce270852f157214141798bff80860e8a5fec71f18612fd62218d3f08ba039c1d38a9d00392fa669f845497bf303c45b8b1a97ab039c00f478781c203a43cb41d38c4e074a094c40b025116c6026804b0a2d064616687210e56266c68c8a490cfa09bc2a581910b621bf43c34ba9913e19245d44ba5802600745d24191859a19240c88d18828b048c0a249ff8a6627fa37dc6fb07891056220841497a318d45e847278c521c9a235c63508d519e63138678948f18ac5234a098c622822561c5391585281e0df8a06942318dc508496d996e25b25e8c3091b412b5e02d8ad6840b016c102472786aa1c9a5e1c00d1ae1297631a8a5c961f1104587446b8a6611aa5bac00d16e92e5e00b8b9694130c345044bc18c6a35ea45dc60f11750c0e31b83028bf703842fd4a838c1e2a0a508c30b14212e2e3188c7a966314cc59848f38a5e23ca54ec4e515392d960288cc48fc7016c3f147d380b61f4a5b1c05b0c71040631b810096bb18bc6cf4b578c5e3652593c6311acd288e3188a2288d318b423442f38c6a0bca41cc4ed107107ee13b81fa93ff13844ff4b2380ca086a589c04700961f3414c820c82070144081809895f30a6c55fc17707192a4e3cd87a70e42255c38f8bfd070e256455f89dc94d318d417f476f8c6e2a4a175c9570e3e0e141c3829b05160baa0e9c5ab0ace18f4528876f14d22fa43d6829b051610843b9899b16ae19f4025818b069e074a57bc5930ea52bd62ac8a5083cb2f040f24191863606440f14ad387360e842794acd808e012c106407980f2053255fc1530991074e0e981e0957701940904ab5852a3042557c55914a92a661e18a9895370e741d0851294ef031c1924a698b56329a50fc63515750406224810108c925b60b489ed043525061d0839b09f223623edc26d0a291bc60d881ab0efd140e4a0829e88ff138c2834045903600ae23f8045119200ac44d8503126224144748803058a1f6c249848f0912211c48e84cf0de211044928a6906960d0c459832d110225fc4a787390f6620123edc2c5120a23a4401891d0de224944b68a2d1a6a2194440806b143e0d0c459832d108e18e41628a2d12da1e9c3ce871f12e2345c4ee866b165a12343ed4a1f8882287a534c3870e6a1ce439089950fc62d4454d4a1f8fc6287c077873913d626545a8892a943f2abc1c387e3143e211a516c97f0aea334a378c6f10fbe21922d2c6130cba196c2d24805980a159464a8c408fbf201448e844114d214fc1da89ab08b2142406f81bd0eb9132601687e301721322378c7df0de225b449247df890e124c42380e5144a2472378c91d08820ed422c80d515a51bb60d5872e8d7328dc675869781ce26aa33fc1db19bd140e0158045113623244898503108e2abc48e83431166110433f86838e2e1e7465f467f93ba256406a8459076a24941978ce48a070114266c91314522472264c385070e1f4c05182630de1051e4ab871f071a0ef40a3447f808a244a175c1730f150a060dd81eb043d030e2718d6a808b00ac14088850d06011434b82c5117e030c1a0835505d6227223ecd0312fd0bae22087df08b2115c53383b5075e121c46082eb065a12b423f847d10a620d4192823507450bae463886b036a1c62061c8c7117e110434b863d0fba22d422c845707560ed41d7848711821324266832d113a277c17587ad036e06a4390899b018628b2266c8c7117e18f43ee88b5106212b462282eb08f21eb40db81a90dda030c46144c990d606d417540458502011445f44758886305a022c02b0502221402280d50fc901160158281110a1a0c22082c50992116422b83ab0932127c5b383b5118201141aa889d065e21ac21fc1b518e101163ee88b505d606dc0d481b510d60cbc44e8649008a030c4618633078e139c5b240c3858a136431c879b0e42266c3ca87e30cfe030c23a86b9087d011629c85410c72230c02288c485d70b1416f87150e361c844cd895d05d5) (ReplayFast.packedGroup 6 0xc3c410407b987a024203bc381155a24ac5b187a70e3e01ec44a8821122e243407e8303088226dc03b80d501ca037c4ba89a510de22b203bc09d16c61e9c38f879d12e2245c03d8895121a2084181885f024621ec47c88dd0fee01dc420842902f22eb41448341028e0d1c4568659065e04f44948d831af901de04e8b630f4e1c7c3ce8971122e01ec44a890d10420c0c42f812310f61e6c46e87f90fee289c5fc8077125236144e28ca9027a34046c1891e8247243448b828d035627f44c0842905ce133c51d884101aa289c494409d80b61cea03dc09d083201ea04ec381155901ee17483811256243403d864d0d3a027442084a3025a245a04ec07b0d3a19344868179175a0d041a188ad065e21ec4fe885f0ff2208448b862f16d6150403586950b6e12e468f8d311a8901ee4868c05058a23e446e87f90fee24a44b588410852124c0bc8bad104201ec4fe8293145a217c388891f0f6e307c38f8a4e80f71fdc47c8929025221040bc891706960d044108493115a196416282e90b9a21ec09e846d0246360c03d8d7d0346217c28182df038206ec04e871d0eee1b0416d81451069048e06a80e701be0b843bb871d05b208d43608123064901ee43d89291082208414285cd11f21fdc6c18d7d10be140c2a0806b0136087c2e5825d00f60f8422e8437095925ae4108129115a243447c88dd0fee0394653896b1b32247c66989771b29366639781ab10be14f45f7496b858a23e446e87f703460b7c4a787b3122e11046ca891f12d6360a6caccfb058a15d45168d8b091e2012617c79d12e21e9c4ab8c2e9b271a744f94d918a7628da6c5c6410912198a6bdc6430c7a22b41b0892a96d718bc3494451888611445b54aad8cee2ab2650c85f124e0a6402d86390f4e255c38f8429108232844ad83311159328642f81ab067221ea591c30d05aa07a45918a0899330c3407a82d7163228222eec8c30532217c64c829b051623e446e87f90fee24341818895197e1e9c4ab871f180a1e2c6bd891e88db19643178341124e12e45ae86950bc6179c34e8929121a249c1a08b5d0b7a11b4123862f11f223743fc87f7198a03f407d88950132013c1a6834b013601dc1f08841076a124c0bc891f1afa140c65087ae827b18bc2bf85911a3e12e45ae85dd0d2904a647c88dd018332fc3218343059a18943cd87a70f3a1c84395895712e20bbc18e8151070e252c33380c108e604f40944d878ace23ba556caad005620826c2c6570caa347a158c3b50561134631c87a30e9e1e744b8856f0cd613442ed4bc58af616240094a6f94de2f125b5c617088a2dac1d34d838d1a24326becd7d1aff1ecc4ca8b629afb247c2468b2d11f223743fb8493155219ac31c85730f4e1d3438f83bc9af7070c60f4d7788e2181a4a3c9470cd52fe625083af18951f065fc88c1117a20443e088be9aab016c0d5856f05be180c4a54bf98362231c02d86390f4e1c7c6aa88ef0aea0cb44354aa780d614e41104a4989c22a9a45dc66b0aea199c31f848d00b606dc0d486390f961e7406b8d16885701ac186863701fa2fcc4ec842b0239120e02d844708c212e40154137890604da2a5c5371176287a224c44901ee119a1c5c2c704d7016c5fc40f185e20bb40ac80f0831b0e2c410400b84d600b4524831d0cfa152c0c680bb00152d7e135802d06aa28f468c8a490cfa02e40c58b5e9a7b00c469e4c2f9b1a317c55f834d1a6d2afe616848d18be268c6178abe9aeb32dc16f4d738c36323a698c3b7075e34c25f6c65517d935c660f853f119629ec0de83a49ad707443e94cf3876a016c28581a31a451006200801d0026006c1d183a708a92b163068c8e91df33cc47786051589359e2d681d90a3135960d58208997316e465c4d5592b622726a2c43707c1350e4bb897e9a8318fc2b0866296ef10ec2fb4b49865a202a450c2e705be035430288a088df18f4310879b0f4e1e744cd895712e22bb433e838514a2173c2374a9388ae117422283b70f2d13fe2708a7d126a29ec0de84fe871718841c5880d0c720d3c310881710261f14549438b903619dc5a4853903e20e2c40e4b498c6a3504310881b0cee20744c3844116ee11e453a881f167618e43d3879d0e3e26f45a44d41878e20721c5c635071529a61698a68994718c4651468589321a1226dc5a909b534de2468385070e05cc6174cfd858e25fa659ccb30a1531ae2ba89e70f6e1ecc38f876d18d60b7a573c79d12e21e9c38f879b10261f146468d011016203c5738a3b092634aa573c7c510261e744b8879b0f4e1c7c680880f191a202c596881705be0b840d881b703522b9c3208d3712a61f2c67e4d3781ae34ae196880695cf32f43328ae70d65340602d82c70c86256c4ba8add0cca06dc0d486db15cf13bc680486f90de2b9c593435781aa068c17387170f3a2d8a135c357063609ac33e4b1d8c5a2c72693c5970b06006a691ca0505cd168e1f983ff0b453486015881099871dcc4cd8c97184e2dc45c781d107860d042588cc2972f07a45cb4a638c6214dc5314c4183de360a0aec28d1881041e0ae8106919b23344604a818c8618e43cd87a715021e72689c193032e0bfa681cd9700551e1621387850b65340605f8794833f00640cf89a5064933ee1a58287070933de22c8d8708ad11fe2c1847e94ef0b6c53b4ceb8b6e))) (q (q (ReplayFast.packedGroup 6 0x29766608076949f325403b42f385e601da50fca1f00ed27fe4ff807685030a0403b498d931a01da27dc4fb00ed0dfe1bf8076949b315403b468b8d1601da182c30500ed28ce5e0807680bb017403b4a158a1e35a24c9c99300ed28365418076847308e403b4a03962e01da49ec93d00ed27de2878ade93e3369c03b4415882a01da234c46900ed27ae66c807693cb297403b49b79a5201da4d2cb3100ed2686561807692d72f4403b446b88d601da4a8cd6d00ed23ce4798076811b023403b488d911a01da495ca3300ed24a65798076924f2a8403b452b8a5601da48fcabd00ed245e5a98076921b280c03b48f9984201da471ca1500ed23765dc80769187317403b48bb957201da456c9f100ed22564fb807690f7238c03b485f941a01da420cb8d00ed20d65e6807690432f6403b47f997ae01da3fbc95100ed1fc653e80768fcb293403b47d7952201da3dcc9eb00ed07d60fa807683f307e403b41ef83de01da290c52100ed07ae0f5807683ef07dc03b43c7878e01da2ddc5bb00ed17162e280768b7f16fc03b45b58b6a01da28dc51b00ed17062e0807689d313a403b41f183e201da316c62d00ed18ce31980768a6f14dc03b45338a6601da29cc53900ed18d631a80768a6314c403b45358a6a01da2e5c50f0b9507f628781fc8403143c100452d8a5a01da293c52700ed149629280768a5314a403b45238a4601da2dcc5b900ed147e28f807689cf139c03b44e189c201da1e4c50f079107fe28781fe8a87143c2a1452f8a5e01da047c57b0f710156162897f036a341a028c153070d005e626803109e500363eb808f00aa014400687f1133e118c31784c308f2289400ac0d50aa9003600b800d002a1ec23ebc7d70fe2005c00a800d0f620154028899e8faf1f5c31b87f08bbb2d8c4a18d548b3706d463542ab965a12344ac89dd01b2035c45d81a9092a254a0e0c7a70f3a1c7c4de876a824701ac07e8b011386365a085c6310c9a0d9c34f869480ef0aac085848700ee016c31c879d12e207044618123115a277c6508928824701dc493805b0556217c31c87a712ae070446186b91082048c65341c180ee249c02d82ab10be18e43ce89710f4e1c7c085848711f223743fb81c1125235543358c2d0cce21ec2b6864106661d341de884088db19245af41c180b60aac42f86390f4e1c7c0e08895058a26043f241c180b60aac42f86390f4e1c7c410833510f62a540e088ac85570aac486400b8c92002a155c2ab1252042c251884108da230c03b892700b6208431c87a712ae10a42ee891688db0aac494859b08da247a3f2c33510f51dae4bf81b50ad62d322cdc2ab1252042c4868499093e347c255c58114d50aae15588ad0216129e2438d7f13bd0aae155810b090e01dc493887b0ade35fc33542ab8cbe208408580770ff21dac155841b065a26842558c1f0b350aae19388c3094e0aac1968821061a225403b892700b623e446e87f7108230bc31c44a780d62082155c3270ed6016c410802b00ee197c3f286ab0a7e042c3fc8ccd044a14341558417076a25845a084a68fcb016c03b89270216121c48f87778ace1b023b5c077124e068c0e18d87123d137e0c1830f13f5042e486810b09bd1b064a4866a89bf115c220891687db016c16389df0c86256c2478489185a1e541f6818f09bd075e1a3834503ae277a35cc2990851048e02d86390f3a25c43d3871f12ae048a085c10b12191a5e035830f044919a6633874c8217042c45682c703230354135410b9042064443d80d5021622542aac05b0fc9042e07380df0eee035403b87f90aaa217c186810a8aab016c0d58d2282170b6402d81e9194600ac1af89c901f2042c2e38cca83230cb442080d501220cbc494409180b62c3203bc077115a0b1c048819110be06c423ec05b18e101de03b88c308fa0ccc43d8555066224a22aac0910322217c28ec1b10aea23ba23ec077118621041958327125221ec0488575092602440c8885f0362016c3348c8884a718bc483825283230644494807711860244236c05b06560cd4456887b04b3281467e419190420964420819100ee230c15a8091061e060c6bf8399066635ec4f2887a84b3096444a82c500ee230c0488493145a21ec6bf8add08d9064612c8895058a080c04880771186173402d86a30d4224a4495863d08fa21ec18f819108db0c9c456419186aa064218fc05b0ed5096612c8820860710ec04585410bee155450c42598ff201dc4618309056a0244276806b0a82089450989c11b2e096405a8c830131096612c803b0399097618482b50d422d6431886d51b2e343c50441c19422245a0a2c05f195504f60f48cdc812324340488841123e20840728d83122e15ec2208cf6825b0b1c18f4091923e2084486853b0ff20ed404885870d71024629d809110be0ed465681390ff224a424981290d1a116422e8589088612b2094c0d501ce0b9c4d5894f0a0a1ecc66a409d876a1a5a048c07711861fe404886a30d4224a4495863d0926199c41087b7121a307c48b871f076a11040d1851c812301dc46182b50a761fe4048882100d6027416282c7112a22b44e0835f1b2e0e6204ec53b00ee230c15a8091104201ac11181d1193a284c3bb82250346016c16f87150e42027444a82f101de26b4486409d80d61fe44e080f51b2e047a048c0771186) (ReplayFast.packedGroup 6 0x6c427a402b8d3a00aa140c23910aa108c213842100b60a0429a863911fa1e8c3a785d905220cd4438428188460a0427387e50dd623d23f2c581146d1bae11c88550846016c0d886390f4e1c7c4ad88a3102e23c43198a4d0a52245c220898d0dd50a0602d873311ea18e43cd899b10821f9424f84990501210621284270c76193433d89048fcb016c11c88550c721e744de81b10fca13d633a855918e613d23f2c05b0472215431c87a70e3e1e6c4cd81b107022e8c5ce860305bd1cce11c842309c213fc3f883b5146e0a040d181cf0b2a194422180d5007e07245f88a01111513fe2c98840847308e421184e1102e13fc47683b51682127c24c890d003513fe211823911da14e427f4281803a006c00987328473108c29c889511160a0445c823911460d0c3f28d5b106e205c4788a2911d91f9621187350e421f4c3f181d10fc908e602d86390502205c211802b0c5a23d43d3879d0f461c7c4de874f12d6280c47e876b10e208e447888ed078e26842418b52940722b434e8a0312c125ae2138421050a176447e88ad06ea27b2140c2810656228a140c05b0c7223d421185390f4e1c7c67e88710552205c478806b0d2e18cc4d08c1f05022d3244ac4230a7222544b58816912b016c57388a30c72108c29c87a70e3e256c0d1881700d62252573c02b08460dc41698a83102d1f9607787e511e11e7e3cf85d48a5318cc1e3852890e7070c52444d7981e2e04523442391da2b9c482887309b223d4300860509ae109c211842100b60ed45af88fd16a21e6c3d387a30ee61c7c3a785190bb217542ac8c0b0a1621540d1829103b621c444581c7037e1ccc4ad84451716228a5afcd91192a15642c381a317ca2402573c05b10e618045ce8d390f7d04ae09584bf01f605ba3d0c2b50f4121ce02d88730ee60c7a513c53b195228da439c423084e144a11cc5850471052e5af89308057016c015881100b600ac0a58825104e011440e8441144e201c43983b514ea116434280d50b02138c6794873831a205c3e28813103e2d443d3826112ae1c7c4078873175a10a4132878b05260cbc4054a2780b600ac4138045103a11040a58825144e128c06a8935103e02bc19c880a8297016c0158cab195a209c0c680450296207c5738b508297207422083b514ea052c22c4cad80b63482334c6690efd32ae02d802b104e20444038c451a760632650c3cb08b127ae3ce89710f4e1c7c6504037886e27aa01ac53b076a36441ee803719da00d4654c3b51355329e00c801101d532860d88c34963f121c58f4b5f8ace2abe0d888ee82232b7c0f681111385286650c8aaf1405041631983c702091c66163864300b6277c66f87190f5a1c84395899b16bd0bbe4a5860304d50146162805b0c721cbc135879b0f4e1c844ab805105dd0aae4ee81a9005a0aac36d4c9d81ea288a648c5411921326e16b8d5e992b14ec4ed4c938c72252c3ce8601137a25c427984f518be34f43fa4a978a7e2a5a644c185157531b658a8116985313646144c6b8a7225aa5f5cc7317d525ae035896a98bb0c34035893c98ab15d40da88ee95e309b4103454b83e20c2415a8af1139e152a2d9c2710b65105e20b841307c131361da806b161a232c0de81c50792274422080df08b1000e02c800301e131062ba80548f430c3c3d04a7d8a5e138453e4c2b8c5a16e43494c2189c2187260fc3c70891303630b850a97ff2ae430e490d8b0214cc4864bf58c9e139c2da855695c71a8c5714bf189d218d416a861c81e716dc2a0806b0be209d44f6860b0c1a03cc2ab8a67047e2742057c05b140a02ba5ecc4d900b618e43cd87a70ee6255c38f81730f160d1463b838497af1e9c3ce871f137a22820c7c5a70316063c28a4173868e05cc1c34b8984d2093a43dc295171224ca1bdc8ad10f625844f68a0284eb1a4c34885f1016605b44b08275138a0dea5e8c9cf073109761b3825c8d9b0c2c5ac407380b201cc36686c6979b0a446b24391861e0e442e38bc181f20bf25dccb470c712a0e1868a1e8e030c340f88a82899303e404c405180a2132233fc1ab160a1c0433f4b1b8e3e33f2050c1db058a016c1788b1b02b22a1c6a382650142356257fc2b315fd0b0612382c0974b1104319861c8247127c24c8bb6801b00340914253801a094a12ec00d04b904a60068128813b003404e4451801a11425c6c00d1a0513fe00684fe96a700346984b15801a2c525a6c00d17fd2d060068d709663003464d4a5d801a2972527c00d149d2c760068ba4962f00346154b0d801a307a579c00d17e90bce00682f295bf00346cb4ac3801a363a49ec00d127925ae006896a88d70034235408d801a02322e3c00d0b8d2af60068c9291c700344714ab9801a2fc2556c00d1819217e006885e93db00344f64853801a214a1d1c00d07450ea600683a887f700341fd49d1801a27421fec00d07f90e9e00683a687e300341f849cf801a273a4e2c00d138925860068960920f00344834903801a240a47bc00d11ed25f6006897c935700344d54099801a0262553c7a70f3a1c7c4b889dd12b21fd40d980d718d929a65da80fd06163202287c2910bad0c0e287830280ef29a403b44ff89fe01da550ccb900ed2a4662080769493292403b486f8a1e21ba541caa700ed152e2a5807694c7298c03b48cd8a1e233253ecb1d00ed)) (q (ReplayFast.packedGroup 6 0xd2403a8051111d01d61868075028a088c3d885fd03da03d4636418f903601ac29e883b031e0d0c44786b1061a01d40e287b10bfa32620c7c81b00d614f441d818f12b61c544a787210e720e1c0b882490bfa06f4591821f1ad6223a124c12102320c3407787e3111d063e40d806b0a7a1fac46881a3043e1ac40e8888f0fa62b5c39187210e2e1cb44b8873512ea0e140c78b03099e277a0c7c02d058e09240d38d89063105de02d87eb11a218e43d3871f12b6068c358888f026f0d0c02840a593da0a94142881b162a01ac641888f0686025439a87370e421c5c3f188d712e9021e02d873b00f2229c02d8a05010d025e123833a810f2eb44ba80d71036256c01681a302e60b1c1a48343068a244c447808702ee0a5c1c68859050a0c34648408783461fac468878b0cc6242c5e986af10b2069c29e8875055a1ac203cc8a7058e016c3f588d1121e18e4135879b0f4e1e8c39587731336255c38f874f1726256c489802d00f2244432680971216021c06b8173026e2be40524137805a0e141c3828b02761dfc6728318814b016c3f588d106820d0c1a2888f0cc618c4357818f0d25021e488808712b6068c41d8b03094a127454a87cf10b2138c2c08aaa812f243c453805b0c7201e448887a70e3e256c4ab81b510ea025c57c8afc812f229c02d86390f4e1c7c4ad81b510ea01e448887eb11a223b457e40878c9a27cc2ac859510ea025c43d8631111d01e645382c7121e09ac02d86390f4e1c7c4ad802d0f3a25c44ab879b0e561fac468864307de277c4a68ac102a2102c3fa834500f20a6414d842309b611c4379896280f3229c3f5890f058e016c46886390f3a25c44a689df08161fd41a1888f068a0d0440284870f4e255c3cd872b0c86054461683ef04d61c7c4ad899b1726244c3d1874f0e0627840b8883b10ea00b406a890f114e0b1c02d87eb11a2206c03c8859034a1b6c05f80bb0c0e04b4116870b010e029404f85110bb101e6318830d1932154c54f813700f21ec256ec17913c1134626889e0937f1e9c3d187030e9e08242eb81a30ab220d2208c505082217ba181c2b70605262639d89fc84eb150415a89be824f28d44c48b72824b049409387ca806f16e429a803704ea195c32a87ce902f0d1c60148058c4618e43d3879d12ae25c40b98817068a201255fcb5712112a9e31983c708f52a263108aec9503011445e4a7982be2ef24a4c6211291294e02289128d5300ac35445918b2215fc3e7490392922b72358c63116460c34112805f00ca1ec44e282d71205152601681a50de21524096831b02ae02ec3584a0380d2087a4f5cc2d1b162d824dac9dd0e36253c4ae87b3151213e24d1c05b18ce13bc1658795017e0b821f4c63507d11b3e20585470d9d263631e896b97722dc232dc4e10b6a3094536857b0cb6155c4468421032a2d3211dc0990476155a4a9cc25136924fe3198441131924162478901875a1d0425b48fd85320e3247ac6b3084d017602e8cda8cd3017433448f180ba27aa060c05d0181014602e80508557017415548b980ba22e2476c05d17b1028602e80a09117017461743ed80ba0fb241bc05d154d075e02e81d680f7017403d455b80ba156a40bc05d157d201602e8d368feb017454047cb80ba254a175c05d05d51e2e02e878a8a07017428146f180ba1bc23dec05d1009051e02e8146833b01740ce426180ba09823bfc05d127d1d6e02e8ce28eb3017465e475180ba30d2322c05d0c891d3602e8c428d970174365471180ba1c42377c05d16fd1b4602e89a28d9f01743bf46bb80ba1bba35bc05d0ea119be02e86ba8cc70174368408780ba021a26dc05d0d9d12de02e874c884f017435b442580ba1f2a211c05d18a50f8e02e87f486bb01741ae42d18e2e353a0afc2d10346057c32983e30e2e1e7452d895487c70f8c16f4421801e00640e443e983e2264a1f3c9cf19e90f8e16388a68763024c52942d185a218442c983b10a150b460af86510c9e1f3a11cc13901d5057e3378be8810b2cac3428a60810700746a94081896e01743ad87590e7a1bbc1e284da80bb23b41f483e707c60214041808100ba188c3128c7d12d6222a02ec8f100ba057c21088fd0c2e116422a86190c22182c2118a0309ce0f1c3dc85350f3e2c440628b1c82bf017430b860b084613a427383c70f7210945b2405d80ba23d411c890105a2057c47e42d187d20204042808307c60f9c1688c7c884b11ec5a942d1884614d448b82d10b722412210c05d11ea08e4480815f8ace108202ec23912021094213842309c214c41da85050ab20174482863d19761ef44b88663090e124c40b8c4b106d01761da84230fe214c427083e907ce0f8c0428083010231f440b8529122e268402e815e8f3f11e4240845485a308e41688b4714b5108621384210f3e2d8a52ec53109c228da501c441084618cc4c6c3c708c125ae5268816921b0f7c1ee8411002511b6314846c9173159c64948a38c862f9a44ac08914b921c61f98c3082230c3c08847a18a821e8242ac30f191121060c28afe801b0c2c006473381162e32375c53d165100ae351802a850316d453c423991da108c11c88f509c214c43f28732847323b414088b90472215402d86390f4e1c7c60e88a306620cbc41b8871051a016c31c828111721e9c4ab842889eb016c31c879d137a) (ReplayFast.packedGroup 6 0x84c08f439181be039c3c14213881204441c8830d00ca084c5e842a3881207b41c882a288130e44186840905f3171c1c78bc0854703e417c86d50131044615181108e770c341cc8c830b8d0e461c881ed09922b7c0f4830d00d6047c07a80fd0f06039c48444c995be0c3442a84c902350e46186839100d6086a26dc919123a2dcc454447d88f21302204c30d043604440328bd08493003448c4141881224b447087fb04922d8c3d389571046050426d887d0672210c0bc8429175a099429f8861028e205c23e44db904605045b187a70e061c7c4ab82490a7e136a0a0c409125a243c0a088431452246226dc8e10ff621840ae8c3d13fa26045ad81ab1aba083c104817505920b2c012826d11e905065b187a70492243c04e81a30e761cbc43e889700f20502124c05b0c722484204892d0f4e1c7c1248cfd115e136c198884289b724843d3871f0492334c44b8cfd115e255c5d681410682208c20f891884931024496887d049211f619788ae84931e9c4ab892108fa2eb42148265050a092444b871f121e23843fd826102e630744ad8823125e140c43081a3061a2c8c04d8a0905ae2c3c48c447d90fa102449683391085102647087fb081224845b187a70f3a1c7c4b8847d191a180c321887d05be22bc1968843092611ac335447d8ff6238420489210eb2199c3328741091e11f402d86390f361e744d184da88fb00c41d6440988fa0b1444b890f0812218403c882288fb11f40d1840910c21fd4487440980b6281410184091172016c40c81ab05be0b2c16482e70406057447087fb0e06050436d8025041d102602d88e10ff6248459b87510c7223bc20487a70f3a158438f897105be00c440a805c917321f4487805b076a235c24388b91086126c2508bb709c6160c28581a30c720cb43d38d51115d22e648783b5104622e45a887a70f3a1c7c4b88d17119603543fe48d7921e29d448c48cb91c21fec1de83e30ab2235c28547519242016c430814393de050a03cc06b0856232c1e48078894b016c31c87a70e3e1d440db81a90949258e38287fc91af243c0d181bf18ae1c1457048b98fe214c439d48a191e218e239dc73b037e071c44ac445074d0506387871f12ae23843fd886102ba2d6c4fe81ab1aba0ef40a08b890efd20164ad8817034e1acc3ad87c185260a1c2134249921e1cbc47087fb049204dc457424990fa0cb40d187c10d0623843fd8843049220144304249877a09243f8487b8efe051a402c7c103461fd658688228f831a0c43e82c511c21fec4908137115e1f0449682df035206dc1968843094b11ac25247c18ff6238409b88af065e21f23bdc4e903d614a239dc09d076a06fc396c70508b11c2e077833a8e0b037c5ea46fd8d661dfa379c53f17dd1b4e4078b49100d1ac63e0883085470a8c56f46a981de0472303c1c5152d16461a780508a2327a452c44fb958e0bc226dc9bd18d1135e56f812086db00fc22c433b80b62b42155c02b0556128c48942ab980e2494489833706760aac251884686771aa44aa805b0cea15641b68881067618e21b6c36d0672211a19dc79d137a1e9c38f81b511410aae19d88c9122605e402d86390f4e255c38f8bad05560d0444089fd19a6219444d8827083e247219dc91302720cec1b6c05b140a0aae155832f104e22cc19a88c9183a219402d86390f4e255c6ad836d1135108e401842311de06a40db84a580b618e44a5879d0c0618044de897104d613cc33580d7080e1cfa211cc5500b623a440185670ac215cc211805b11d2200c24e42ab80b624c4474880318aa2204155846b093b18e4239c7a70f3a1c7c4b8875088d715cc2b0856700b6108e31c879d12e2123433482cb01ae09aa155c93100b623a447788b9125e06c44328931048e209c02d86390f3a25c43d3871f11020ab42a088e9100601ac155889b061a089450581a30ea22492155c05b0c721e744b887a70e3e220410188e91006256448980d719c20aac49243ef8a7e276a1f6cb0101fa1ccc47f43eb8d762eaa018c031005e0b9a18cc1b518d109265a887a712ae063e6028c3d084e0a241a5838482ef0b5416b875c814b244c05288a70cb2223c48984d717be169c1a08b6b121102960d8805b012b28144ad407589121b4201bc8a700ea011448980a510b2016c01b890f0c721e9c38f8c1d12b606940d7829912ae0e141a382c7130202545d0879d12e21c0c3cd838b13c21fac468817715f2027c58186db03ca190c61680bf0dfa1b4c3ca41778fd623442138cf9077a02fc1f68b02814b18b402d881b014a0d041a1888f03e20c3454189f1153e185416b8a0d01f21ec44858a4f196218e443a8b1b0f4d02965b187a712ae1c7c1c2895b050a068c052888f03e20c34591821b00ca017c5c38a08814b1fac468805080f311ac07a84fa806f294c03c888f006e206a03cc7eb11a204da01bc05b00f2216401b8875010f281454a40378b720e0401b8abf0b2100de316803680f3298c0f8830d0c322254519407580f2173445382c70fd62344043807516a209ac3cd87a70f3a1cac4ab871f12e22e844ad8981183a0694581864313be2534205854907d611cc2bc812d0ef61c141164075810e01e4453885900ea229c485805b0c721e9c38f8cfd10ea0ab42a0881b008a05dc48940759076029429e87eb11a2206c035818f1226))))) (q (q (q (ReplayFast.packedGroup 6 0x255c0bd88fc804f21ac02d82850c721e9c4ab8bbf11fa1c7c43687d1013e009c37786c9138e009402c402790d6016c14286390f461d3c5d887a712ae2efc47e809f02aa0ba43e882f506ba09c42eb85590e0609b410481a50346009c38f82a310f221b402c86c70d5e0b2c170887501aa0ed440042f58fa221ac142805b0c721e9c4ab88fd013e2efc0aa871f1742256c21381af0d920162151c28500b618e43d3871f0f3a26f40d887d1050d0a860e88b5503e109be35787430dee0f14289851704de0782143c2df18d230dc16482cb006212d2142c84904fb003c405425f868a1e2a12ec3b5088229d422c848701aa337a12cc1f709d214d429442498a721dea10cc4e507dd084e185800d15be07f4366812711ed084622083c70f72261c0b584c283d3076c19d41bb8b022bda0d9c49914e105a607a8876827b003440541358c4e041e130863881eb03f45f98637088230642328c7515621dbc1f6827d02da013a069c61b0c1a11142208107060102f60b1848481530c241b289cf0b8e2bba03cc1cf0b4501de1568c90801f003c18680bd0ede07c4054807902e20d045188076817b01e400780fd061a0bd45e18bb48153003c07e830d00d6047a03cc00f01fa27c418682fd03a22ac430d807909b2188c31c879b0ee6145c1e18ab280f3003c215830d156218645da8607121501de007830d0c6e03f44ec800d00ee01e43c780e7117901e60078077001a037c45e4077861a18dc07e89d9001a01dc3c782d7134d01de07e830d156d003e03b8631061a01e448a80d30756003c00c82d503d202f465188a90152136407a896d03462a9207ac079122a02a4186800d117e01dc069800f03d218c416a84d9027a21dc54f83410756246414a856b09e61dc43b689570f1a0e2426985da8153003c16a81e9027a21dc03b830d0c6205a454f8079122a003445f8c5d09d2246414a81ba801f034c00783a3076e2422007c0d300f201dc18682d701ea32740548a0913f2019400783f3026a2424098c0df1351003e00789f50781034e09880d30a822462069c079122a034c43b856b1a9200340698877117e01e448a80770c620c340f881b3194622a402d825883770d044a885a7156a352c3c941b383e2186416989511152169c67e8b911569034e03b8631061a034c0f88c9b027a186416a8a910f0632c44e2809901f227c209ec077061a18c464d80bd141205a46588b970f05034e2e6813100d61ea418683d901a620f448480e517f235e421e40d3801a22fc03c89150c4618e43d3895705ee01dc46a87ef061a04e447688a91212288c0698a3f13f502a60548076826301dc0988a090c360b5c16a878314ce2422098c06b061a04c40f888a507c104c603583c907b902a62ff8c9880ef01dc48a807980f2242203bc077107a003445f891d0c4223543f7863904c222a4196887718aa0cc448d4077921201dc03c891480ef003445f891d0c4223543f7830d02620504054863903e21e9c09d82eb11520d0403b4131921204c406a80d3071622a2098c00d117e01ac05488e281a7034c07c82d3001a22fc186839101ca04340f488d3107a328c43b891d026201dc49e83410e8a0502098c00d015222fa069c30d1446288448e862101a60e444e4836f01320194399811e81a704c4006830d023a046c03280d3030e2de40dd4131861a28842fd80e516322dd404c8b790f0502a648e805b0c7204ec4548909061a04c407a80df119e047405480d28263247402d8639027622a43d3871f12ae2424186813101f204f43c1839100be04840b8873313c2026414281ed198e086c5a68c48827b016c31c813b11521e9c38f89570f36266c46a87ef001a0c344698877036627841c38285194a0a4c143835302821e2c48a853d027906ce0c481710422035417082e70c060b2c0d985af0df9084618689fa82771e9c38f89570f361cac2168193027625d2098c30d037627241a0838702e2047c08d806501aa25d409888a883771e0c1c88ab6817b017c03280bd0f0504c6510836f0131034e16b8a2102620264069836f0c1a0c020c9c64906922eba098c13114420262088c2a1170902f616a8a08808706d431180af142e00bc31186390f3a26f43d3871f036a02bc4bf831914aa0b2405e84b4801b01ac186800d13822b7c0c9804302221ec407a811e822300344e08111007e13220c9c111061a064c17c8a12824f0d945e0404398d610ac1e4821313822b7c1868a65190627442e38a12801b31ac088830d042200342a0853f0792010c15189f504320f64218825d04be1e0c08881a318d606ec1d7834106be0f4c0938915049215ac43b412794aa2494490812711550f4e3b4899b09b50ebe18686d5153e1a943388ace84bf273c21e83f108262b3c54f425d861a0d9c31882fd153e03e41fe83fb07e20e9c12e840108b21a7c07284ac84330c344fa853f0a820444108821907562d341e983af031206540dd825f06ce31ea12fc00d18d604440d182e9040610240c28adf139e097c14185a7122a188c26c89d50ed21dcc28985150df60782204c00d18d60c344fd80d501ca01f442089cf0e761a941958249122a21dc45482e5858e0b92151c00d1211010e1e48043007e242460b885507b2104c21e425d8c620d9c12e830d0982154a109c0f501be0c344e18adf022d044618681110546) (q (ReplayFast.packedGroup 6 0x216c404882914522162136c2710fb5078613681e08453192418e822902490d5e1e983b5081210e4061835708b1102600a845a880719c420188c114ea22fa201c671004e00ac1f688c487e7213c1f8c00f11090fb62b581b500b62f5c31c43d3888222fa1d7c651080106f60de821886b3289445f42118b560f143a4873d042228d42eb80a7086619bc1ac86448423157c2b88bfb0c8e12da0ddc63702d1009e0138874827b2a9c09e412b8b9a26c404fc5410be1009e0958881004e219c162809f10d61894108887f0d3e0ebc1da8d1d0c7215543d380d50e3e073c16f81bb0ea6068c5ee43af813e21ac0138867058a189431c85550f361e9c06a87210e3e202c16f81a315b60c3c0358c7f023a171c07784fa8423009c43382c50c4a084443c83af0c7215543d3879d01aa1c7c4b882df15b60f4c2b383ef167219aa1e9c09f10d621f44d885410d2e202a1d7c02710ce0c061628625060108460138867058a18941088301834631c2108c02710ce084424380150c1108460138867002a1fc41da860908b22b245a88559128d04f63198210825704ac43f802710ce0b1404f886b0c4a21b43e886390aaa1e6c3d387210e56266c38f82df08da04f2095c02710ce0b14312812b10f2296c6ab87a70f3a156438f897105be2c940d18487076a303422a412b804e219c162862510da1f4405fc31f0c7a296c6ab87a70f3a15842b9871f12e20b7c59289a309de35dc25b409f804e219c43687d1013e1644440409f860221e404f887f075e21a401388670702189443687d10cb20fb405f8877069a0d2c095887d0d5618e42b38b6b0f3a1e8c2d389710e9e27ac2ea412b875e21a41e9880b10ee0fb409c830110f2009c433862510da1f4431c85550e5e1e6c01681a315b606a4390854100d61b6c15881d1043e0a944f68b1502550fbe31c85670f3a252c4de8c3a87db0d0405fc027017e219a1e9c7d1004e219c1808879013e21fc436882b0c4a18e43ce897109490c0643a8877076a1104180845887831dcc390893903be0d2c69240f38e8e083204fc875013e03cc015887c81e721d4079809f10ee19c453a40f3804e219c43c8cbf0f4e0ebc434886d0fa20cc4175882a813f0ebc434802710ce21b43e883311056027c1e083af10d2194c079802710ce027c198882b02f219d424c849f0ea61894535884905322782079c09f075e21a4198882b004e219c43687d101e606ec1e0c87906f732fc3d382eb8e3e255c1758af91b1a0d343c540f3813e17341f983ff0932110c49a859e813f009c433809f11020d3c05fc86d0fa2014204fc87d075e21a4329867706f633a404f83af10d2194c1c0802710ce02fc3978adb01e6202a1bdc3af10d221f432985591596166433984f5088621241bd8b5109b21e746118454875f009c4338419004e219c1d7887f10da03021d7c02710ce356c4158875101628a443b43898c720dbe3d3879d0e3e26f4143435f83b62d444b7833a86a7139416c861c868b035c2124319805629e2180c027002a219a167c63f0c8212da105c025005a082a158c2cf1a990a8e312898a84fb057c610421395be067e0278b00815307c429c80a8817f29e429d83b5093e12645368752804f21d405f802682d30b546884027804e016c405830b02d104f61958868817f09f409e80bf10fa009c43a886d0fa221240cf8869065621fc5b187a70f3a1c7c4b883291056042e62f810a833f21f442482c704260a8c43f88a310f20ed40cf42a3858e009c1b3869f08d22d443d3871f05be068c56d83b50185084e3188677004e1d4c221865704261a7c24c8ce90b3e115427e83bf17fd084e22182c710fe190c56a8b62827b21d41f983f5027a193432c887f10d209f4109413d804e04f401382a310d20cac43f80bf00b621f431c879d12e21e9c38f840310da1f44424810b065220aa151c87507ea0fcc013827d1092084c43f869f093e347427a88788427016c31c87a70e3e256c56d8d3f033f190c02d8b631296156417c410b891a0ef461684b6817f21d4151802705ea1d4c085887f0d420d9c05f88791a7e16241588c2b033e21a417c8b50833f16246c8802706520b4c350863118c60d9c6158695033e084c40542f98f3a25c43d3871f12b625d44ef81a301aa121c65942b180b619644348a390c7102fe201810b10fe009c35085cd0c620ac44db8aa10c2221a4531884918e602fa17ac6a10caa322a158c4d9021621fc2e6840305ea196415842f5804e016c31c810b10fe0d9c43687d105ea20ac40588f1001a212217ac4030d4230ac26c887f0b9a0ca4158c869017f190c163805b10da1f4431c826b12961e6c3d3879d0ac21e5438f8971017e256c4ef84710cd10a8e01386a10c620d9c32b82a30d29042e01386a10b9a193408589d30b6e027c151c4b910ed027e2cc8753093e19d2013c875004e21f41518879013e21fc41c802b14f2127c24c8753050b138c6c8409f804e21f415188791016027c29d83b5013a29b40d181290d1a11642c484430ea5027e405802710fa0a8c43c84870a760ed449a8c1714da26ac22188710ea5009e142886b00b618e43d387031762009c10781a312ae2efc106826d11fa05543ce89710e3e0a8c43c886d0fa2202c04f8427077a271c41580d510ea0ed4158860908b221fc2438cd51591027e02d86390f4e) (ReplayFast.packedGroup 6 0x31243f68583040d044616282df12b206bc08842a185420a8a159c61714ce32a2151c50b1b3a06fc44a872c8543160c2cb8bb68143076c52381b10ef21c7c39487030142251214ec4ed118e23145158d90841706c4050c20b0141084626d87730546189410881db0db2181428c83c50e921b9c07880b904d508463128d3483db242c48a8923145220fa0e6c971021505a610582b10db504461588c00820718c403140ff80c618dc40e40d389b216ac314879b0f461dcc4cd874f184e24e41e983c504221d2439e87130ab617542eb843505390236042881080c7206c0b4808d004e018c408805b10120cac043880e811b05a419a881080c719c40b488110656203c184881f039a209c32482a1139e2a7c046811103a207b407f879700c60edc0818823056a1a8c2a08399044a034c1b64103992e20743ba844102061efc3aa4111939e0c2454f82ff05fa186c16b879700c60edc1598823103a0b9422c8103004e00fc08842b3856a150465a408d811a2072150c16910220c241598069054207c429c8222854305a440881cd05ea208c03482b30656203c4138649103e0c2402d881d19861da43c482a10ad61092150c5ab14aa17540d184cb043619ec4cc82a085eb1a8c181854a839b05a4408881f066a009c1b3832b101e073441182e586122a7c40e808d08822d2c172879701aa36020e6c30906ce2a7c19a869f0c9a0ad417a8c630a822d643428abd0706034c0e6803f08ad05a60b4880f062a0cc44034315862a208c0b4880f00b605e44f0829508d90c56042882702d2203c1b8864d0d3a1a4c2db8315103e29e4342881a862b021441383710d26169c34a8aa105a60e0402d8b5109b21e6c3ce8773137a14540e88b27194605ac18a89ed1662150450c81a3140505a60b4881a85170bdc40b875b0516109a0b4c08500b60d1c40384a30c721e9c38f895b0672208c0b4881f07da0ea20b4c05b068e02141a888270c9a05a4220881c86a3201c3c386390f4e1c7c1d4895b034606d454a881f0de6202219cc8270d3a0ce46038699004d0d1e1638085104e193402d87c5102605e41a8863913c2259c135879b0f4e1e941a08265068e036406b877312ae1c7c3b0895b100a009c20888230d3a163c3498ce90bf616dc5744411804e080c0bc8085104e19343e2881305361e2c337881f0d5a27fc26e818b0a2a169c2e885a90d3612c426a848b09221ada1a8c1790f8a204c404863913c2259c3d38289068e051a12fc34112cd074e14a89e0815302a4289417382e6097a0e1c48f0a9106362978589082104d629a8916815f1e6c4cd863d0b5e0d44237408583a6070c411802b1036021409a818d0d0a2a4c18c867501aa207c2c780af004d02163278084831b206c40e844103a6070c411818d0f8a04d4342831908ae207c65383390086009a09ac1d30386208c09a818d10361f14409857d14d6207c5a8804304c2009c197880e88ab0d3c4b341359012074c0c687c5102604d4334880f0f4e0cc40ce880683a7209431086390f3a25c431e8665031a074c22a846b103e188431c879d137a1e9c38f87c509e20a1a235c81f0c422cec50b4455904a063431086390f3a25c431e81c31046206c5428b250ab2121c1da8d0908a9074e412863d03a6207c0e1882310360ed440e8b6d0a7a29b4375838108d61624574849b067d11ae29e881d0a1a33bc22c8b6d034603542438b3e85f70ed428641d3990e15cc31087c5102618e405f87a705960b2438f81d300621cfa0e9c7c50c42204c0c680bf058e203c2ba8027142e11ac69541c3831a16ac17d88250386207c2b386790406074a33cc809053234b45b142fb8cf2063417d880f069218844b542fb831a070c40f832f05f6009a0e1c5cd038519e62e686790386207a33cc18d14b61e8c3a7863d104a192440785ab156a11b210cc445112a247c10c41c38386208c40d88090d02057c0c6881d0cf21a9c220880d101e24d4169863711121a12340c809053218843e28813104a18e403acc8713c21e9c3ce856d0aba05ec0ba895712e22f6c03a8b248387208c3408825103606342d5899d076a14fc01381c30a1a1a962ac8c868d03206c338c81d088224d4342867314d519a65a8818c8b17162c013464790a61872322c2950852201a2ffc62312bd17ee24f8d928bb714f434045a38a7e070c34b440d8ade2f921d4c339004d09a60df8026840f3344304861b088a110c20d8b1c80e70074009801b0749011e5f1895a804713a41d44007851a255c1c68175187a0e14381871f152a06ac0028b05040e012c1ae4005800a0a341c68c3d070a10a40d58269000e1ed438d82df099e28ea003c1ab0e1a01ca002cc3d051a0e340ba8047084e1b240d583850cc61c1c02c8047000e0014012802305ce1c6c4a7870d0f6628742b281d680e7093c1288023081a01ca001c003040d167e3158c508b33070c013455394260802289ca0d143d13f667d84fb8f7a123c63c44db8f3632fa264c65912c21a6a0eac4dd03aa1f1a25acb35004d12ce6cd8026855f0abc0134485893e2b8a193c327004d11c62498c1288db0cbc0134433892605e43d7442d926a2c7c51b442b84f6090413b8524884b0cd4013441988322114321883f15821ecc4ca8a58883320fc52c87a70e3e102619a8cfd004d0f4e2598646863b05d40bd866284e3))) (q (q (ReplayFast.packedGroup 6 0x20a42d0882f05b213a40c48a590f4e1c3c38f88330f92168c0d58d5d13020a3458282cb105a07dc0d082270052093a2d1c5951052168441782d909d229643d3871f046a06840fb882d13ba1f9c2c588ba8b4329643d3871f12b6068c41d8c1d0b2f1fc441f4595849220f22c7c00f100d16165d2883c8b070a345e58a588aff11043dc442b855210aa2a9c53900d6092460f89d088d330ac23486571395152601185228a8718cc41e45198cce28ec335863f0de20b7a026c04d16de1fca087c0d5021d070e163894d0c86277c0e1895a8a270b9c4ba850d83560c9c4594503988e0b1c321895b12ea277c0e1894c89e30d341a582c50a06350c38844eb858a2c2465b44db8eb233fc16744b58b1612d42828ced007e26aa24ecb4d0a09088e2a982228923065c43042a380b618e43d3895709b20e144b38c77014631920f0c5b303c21452013c2a3004d0a8615080268917176c013442b8b46009a123c247085501e612380788807091c201407780ee009a23fcd9d004d0ec612383b08107091c0414421848e1082237c873004d11ae4d2802688a3114401344639252009a21ac88d004d10b647980268827349c01342e385c6009a208c47f004d0fb6670802687d72bcc01343d993fe009a029c053004d0f56503802687a3341401343cd953a009a15ec24705790e56556802684f7091c13d4383848e26ea118c231004d095612a802680fb091c03e4237846e009a1b6c2470b410d1e2c28026868b160c0134235846a009a154c2a9004d072612381c88577091c15d42bf848e0afa121c247048509061238240867f165c01341cb848e072a122c24704890cf6123833c866b15fc01343338b1e009a197c595004d096e12d8026838f071c013425784ae009a156c2ad004d0cb6199802684df0cb4013419b848e0cfa0cbc823065e066c4968141118a0cac0cb41bf906e18e20cdc26f1086080c47087fb037e208c490823b121d065e1058197068a225a0cbc20b0336016c457826f1086065c481892c832f0d1c41188af058e016c0cb892f0c7209ac3cd80d50e4201ac3548a3c832f208c1058335004e19344878197115e08ec48c8921088218bc0da8cfd09b2187438d89cd12ba048c4ea84eb0756258a1a3c823065f0cbc4874197921e082c0cb8347019a208c187806b1359065e105819703370c3c4114197832e066c105882300d6086c2e3817f023e03ec48c434785ba082c1a2c00d10450ce6312834312cd0cbe181891885c713ac374426f904609bc187820a84df09bc072890e84df0504462818313f5082e0a088c483bf0c3c049817f158501062208b6d130a01041d1413d8e5e06dc02d86390f3a25c44de84d9165a04f433584f31b162b4c482413d80b618e43ce89710e5e2cb40db81a90346310401380ad058a1e6c3908a8d0f4e1c7c3b985670ae604f436d80bf00ba0ac439e89a303be0f1432083eb0bfd04f6428881305ca238403581d11365043636f80da815b0b1402d879b0e422a343d387030e3e076c1058944809f2034448888f0882299c02788870faa223c406805b021a212c09e88990476224c62a86390f361e9c3ce871f12e206fc4168d01015a220a0dfc05b0c721e744b88c55092606fc6a08d170cd612340d481b7068908ee29f8c4c837f016c24e413d821a212c027888f11221f54406805b145204f468a84ab112618e43d3879d0e3e26f4143805b0c721e6c3b984d9105a221c3ea81b5035206dc013832f196e09ac06b826e827b016c53a8b6d144a224c1d580d50c72285c3d381b50e3e009c1978cb705c104364068891111e043409e88990476224c0d8804f08822d440df87a717fa116211dc2b314ea1f9468a413d809e223c4488441101a2d443d3879d0e3e25c419c88930566334404e842d01aa068c171410d8406223c448880d021a04f43c880f701be04644d68395062104f6027888f112204f4317889b16a21e9c3ce871f12e206fc624823b01aa22646ae80270672281c44941bf80b606fa11dc5eb159d04f6086804f111e2244220813d079a08ec53a8cd1090e03545a887a70f3a1c7c6ae8027140e345c44c423b912606c402d86390faa0dba09ec04f111e016c09e81bf87560ed444981b1142d04f6448880d111e267c07d8203009e11041ec813d19a21ff422e87ed0a8611ec209843b0bca17b411d801c827b2244406888f08820354072813d08f6104c00e84ad09d624ec65b826a827b223c5b68890821b223c448880d07a20f540df8791027a2b3c22e810d133d06fe06f8c49089104f61ea804f07a2223c448880d027a312406a810d08c62d4423c87a70e3e35740138339112606fc53743398f3a26f43d3871f0faa050e0d88286827b0f541e8888f11221104406899f021a1162027c88f1122110440683c70c661ee460f80fb14ce1e440118143021a013c0fa85290a5a0f542e2813d08b9050e4068891111e0c0c42587d500b6050c2988893062b18e40d8836e82872034448888f0606212c1e3805b07ba0eac1da814311250c0e3198c1f078e01ac29c824914ca274217fc00f10b2216c22080fd183203d45da8a2e82231894088863885eb20c44cb88bc822318940ed879b0ee60b9416682e90e422f3c3d3871f02210b961ce83a10a2d0a3e148828f0f0904461628111034a0b7a151c3b505be25640d180d50a16) (ReplayFast.packedGroup 6 0x31c67e85dd105e0cac42240c7802e05a401480bf0fce20fc03c8d87108502fe03c8843005220fc52c87a70e3e005c20c882f100e00344168cd3064d01e605f882f00f2211c014883f14b21e744b8801706560c9c4f38844817f00a441f8a590f4e1c7c00b80bf0812211205fc7c9106600a441f8079108e188416380be80f320f400b8a590f361c8441d844100f220a4063834106c20d9c417882d0c4a0b340e58a8f01de1ee2063c1a1005220fc52c80170d4230ac3178b3d03c2272c03c88290f3a26f43d3871f10761f9c60a85590bf621145f0895b018d068632688450cb220bc00b86a10c5e2cf40f08a5910762d4c51c40798c5e005c350883b00f2068431181cb167a07844e581b9086e024c044827514c2094a0f0c62f1add068603c8017056a18bc35085b90a6e2d5c0d08d0b03e211a44168625039729643cd8721002e0d041b08367105e2f1c41640798c5e20ec22080ef08ca005c350862f01de01e459e883b097212fc4e581b98a822d4c21b8a4107c201a404c4079802e0ad4350883b120e01e434781948343005c15a85371a16230c4e541958a822dda03cc62f131d00a60148845107606542178078832b00a44228195107629643d3871f002e12ac4148a95065620ba0cac017005205a62128844818f0c9c4174029907629643ce883d076a110453a8459090e035468b4019912a116200bc029107e006400b87c9008502be20383ad12021d043ab8565092d005e014883f003213643118831106629643cd87a70f3a1dcc38f8971018e02bc59684db188e33fc37c86b70d761c4c3c08017164a28ec33582df0ace06c40d482a3027a078200bc7c9106629643ce8029107e25c467f8c4709b626f43d3871f0f36005c33080eb93460a1a00bc029107e29643ce8971165a26f400c84d91066005c48084f2818f211423680c7105a29643d3871f005220fc4178c1d0b1e20a2063c8450f9220c44198194815f29643ce89710f4e1c7c014883f10661f2413582e7165a180c1658c670e9900a600c8623005205a406a80af0ab20cbc1778844815f02bc4168a590f4e1c7c61c8168815f031c423816901aa00a4418883b09da006431188330f9229643cd87a70f3a09844cd89570e3e25c4417846d108a294431e8b25015e210c07583ed105103ae20589c70efa15e42a3867d187a1bba063c16901aa00a441d801901d618442728a590f4e1c7c4ba882f018e1d9c0738806818f0dc441d8a77018e031412b8a23164e21bc10b82fa81d7035441d847f14b21e9c38f8975105e2e2c2228451072a111422783eb01d505a641d86d71079056e311895913ba076c0d28168815f29643ce89710f4e255c3cd899b005220c400c862310661f24423846d108a30b4528863d015e2c944c6856d171e12240ad80db85ee1b42004c1b90012036a0aac623052a1342014c029108613b441d8155090e06844228d6317660a120d0c83114b21e744b887a70e3e255c3cd87730032188c41987c90aca311c3338a3b0cd6180416f8577049a1aec1c2851104da0c720aac83b00f329d441e402990620a5400c8a590f461d3c03c85d90b5600a203cc831052a134c2884029906229643d3895705ee191449982950a22055400c871f0f9216b401488290cfe2a541ae4029847620ea00cc83b003200a403c81a3036a165a03cc54314b21e744de87a70e3e20ec41987c912b60b7c173882f0586181416482cb01aa06844228653039620fc3b58843005601e433a8bc9060a1b6c010889480f320fc41d85590b1a15f427c89cb075601e20e5ca590f4e1c7c4ad882f0342211432982df058620ec2708584834329643d3871f05ce035416f86030586256c41785430f3a25c441d8c8d1476199441f84870ab215bc27085a51086187429788bb088a1272014ca590f4e1c7c014895b105e072c0d0883f14b21e9c38f802900321e744b8883b05be0b9c51d80d5090e115c41d88330f922254010881509b5068652c87a70e3e00a44ad882f0a8600643ce897110761384236884505be0b9c16186031476035433284870b4a156430e847f1129065609b846d105d00a60d0882d106220cc3e48029039604dc4174029906229643d3871f12b200a441481a30f3a25c43cd872100b620cc3e4819500a220fc1a581a90412136a0d0c0291052068c0f881a1108614dc156821d061a201a0d0c0291052068c00c8195107e06dc414805b1076068442281cb105e003c1a842098df2319c0f182b0839711b442241a194b21e744b8805b1066159c5608b2d07de19ac32084071201065600c8a590f3a25c402d883b09c214cc23783d9082229ec1e88559108a272c44a8d570cca2534423863b105e18b432340298346080c3f387f1107500664188a590f4e1c0c38f883b10661f240c484e90b2a20a42d0882f05b200644218299005204cc11a81a103a208243f887e6826706ac6ae89810266083a014c8310b2a20a400c88430532062452c87a70e061c7c41987c90346083c0148d5d130204ce01282328053068c2ca88290032210c2d0882f04d220fc2368a590f3a25c44de8a8b1089006652c879d137a1e9c38f87c90052068c00c8269050e20fa00cc029032a20c42ca88290b4220bc16c84e9003229643d3871f1076072c2c18b050a5e196c1a0882d10e223e431a80830cba04ca014c8310b2a)) (q (ReplayFast.packedGroup 6 0x216414a803718aa244201bc045004e1a7445680370dda0dc444742959216054c3f58042849b242c0a987eb0086206c1c08279049a243a142c00f103509e60a9890b0383016c0e0863884eb05e40e9426182f2016c4f0415382a62164130890a84c71e9c3db8aa90c7109863f5825980b60c5212bc2e704f20b7a0c5c62f013212fc26441539216206c0c5862302a623443f58639026e1e74453897104de005c252825388da24420c5c81b1216054c0c5890f197e1e9c46887eb026e0bac11888a683170e041264153801e223a051c63d069e028c3db87c30cce131c54440a3869e255c38f872914e60e1c4ac89dd0fc61f4c05180b9005a054c131818b11e909360d08908848b016c32182c7173508f602d863d0f2a0c7a0dfc00d1126242c0df80e5802e060c07241bf95f6016c3f988d9037d039618780e513f508d6035800d11260c3c15a87a10a8232440e881a30706277401f871504670474390870a846309bc00b42278876368a10cc4990631085e60788b71a3108361a2847e83f707ec2ab4209854e09dc2f983cb0a4d07fe1698c5a83e7126c00b41e1876a12bc2218a6d1ac1073631a83c704b2307c49383a7088e2f1417941cb827212b20e1c1f90a4906e61dc84b2835f16ec2f8414d848a0a0a071c959111d02be0ce87a716a1029618589a6807b00dc45e403b814a2162010c2db05b200841d1861b0f6217f422c402183720cc41c0803b04de0b4c30a860f0272070c022802706421a5434d86ab0bc6179c010804f007a01841dc83e08077186c53382d304de0cc40108139111e00ec01ec2c31222234448581b512fe15d451689b5129e1ecc6c580ae807709bc19881b90c3200ec0a089110bba181c42c403b85a606e41c0888f035e038c30c803b0646053423c8bc507721864180850a807700cc01d803d0242142429e831083730ca430d81ca835f09bc198861b035e06e416981b518aa1cbc44c41cb94ce22f20dcca67121506be30c86070662060c09c81cb035e05c407182c3037209bc0e68d0d0942126c00941cd90b226bc4c041b983720b0c0b8826f02ba0e3439b8717160e0b7a0dcc2d302e207cc13741af962a060c0b886150c3204e41ff823d035e155c0dc8331039a2f140f081cb05a610d40f9c5cd00b627844b3828d0526212c43188510f9a13c442e41e18c1e18640f785370a49073619881b9162a08f430a8619035e155c30781e103de264c0e641e183060cc458a823d0c2a18640d78557030205c430781390d5607341a281e1004e18840e5815d13c107864b08bec839b0b0413741cb8d62213a0dccb15047a185430c81af0aae15640c0818302e20b64169860f0396009c4b08bed039a1a742c0834703c2065c0dc862b03a634bc46041cd962a08f40c081cb004e25840a480e302fa0ffc30781af099213045128bed0c2a18642ab8183039907860ff82bd050507362ac83ff0d560cd45e281cd1a92248a0e6cc551215072e0c18a810387186c53341b99a92224a0d7cb1503060b4c2e085c3029227dc0138331035e0b4c161888f16a21e6c3908991151a164445e41af8c360b6458b41a180d6150446e8633078e043c241890c82ef121c249845d01eb039400b4053865a005a013c827122603d4432805316c61e9c38f8c0f124a2c1416282b3004d05a61dc89a082970ed44f18b40821f18cc2a940f581ea2d8c3d3871f12ae043c4988053058a25fc0a588c90752005c2368d5b1165052e08784251261043e07a8423002e244c072810f09be2322087c10f01ea014c211801711d203040b4410f98aa03d649287df1225014e413805310ca003c44d40b78a6607c4270863513ca29ec10c405380a6209a03cc2c70c861032029c0f500f2226c087814b124a005c029829900b618e44f08171075224c448980e5016e09bc459879d12e225344898559077e0be205bc017016e05a613788b2816f016c31c87a702ee1c7c474880312b60e2c0d781a502d21d7405b86da82d3016c02986390f4e1c7c4ad81a312ae0a645df834102d21c0c0d0809901f2247431b830703a22c8410641a183e608c45a7416980b618e43ce89710f4e255c00b88e91006026c13788b307522efc4988c2d03ad052e087807900a6005c1d4814a80a723a44018b630f4e1e7438f89bd00a624940d88c6905ce0b7c018827880a7005c497858b00a6289c489410f80f2005c0b48931034224bc5b187a70f3a1c7c4b889131302043c6468603124a19942ac868c83431774498416980f2133400b40f580f2005c46480f512620cdc46440f5802e2d8c3cd87a70f3a1cac38f8971188e03d42ee832c81eb005c28988e91006070c19488b2818f1c5c0e6407981ea24bc0b48925018e24c45b187a70e3e00a403c846c82d3031c49880f5125e161c18c8913050a333a07ac89b01ea042c46440f580b6244c48e8827061603d2085c05b0c721e9c4ab86b880e30a440d58070818f23a44018b630f4e1e7438f89710216124c06388c916c61e744b887a70e3e315c4ef850c818f2d8c3d38957018e0a2421440c796c61e9c4ab82970f3a25c447488030e3e0ef41f1848d0d861dfc213838702ae02fc2498518817f125466b407980f2147449840798556005c02d86390f4e255c38f80290656283c4644029983a1af200bc029107e01e44218a590f4e1c7c00b80bf1052) (ReplayFast.packedGroup 6 0x4541408209194209040cc852686c32ae442f4331864214d44848633078e11ec588833080730f5c01c83de86af13a4599433b80b62c1c63842bb878e2422139c57f067624fa12ac32b0d7a0c82102c5371545072e29a8b7682871a8c53c40b3902201060a180b3118e01040e58205118213844628d910205081602d88b50fba22820e5c14301661ac2020c1430166231c02d8559008218ec4a540418082106c0a180b30d62072c55388be808315640a180b3118e231410288c10b1616242bd81ab16ce1ac42498103117e011c221863306c20102102c0b3155e231a059c8c5005602cc53c88c1036213d402d8653012a2272059c103118a00ac101849908722eec08a85b50a6a02cc2f8825504e60aea0a1c10300b618e43ce89bd0f4e1c7c3ee820502862302102c05b0c721e9c38f823706e2035410284390b022972102c15f08ea261422b8c0908ba081469f895b0b02227433a840308d908de02d86390f3a22d43ee88c7018e1ac2102c1a3036206ac460820518220d5c3c7888503ee08dc5a7437180b6348c45f805b116a1f741b888c70c721e740638d170206121c07a8a2486e306c446081ab03460cbc41a436b8362290c630436983e626e21b3c28b06010d861a9889c80d30f741eb806908790d7e0b3802686a311042bf893f020a05ac23a831c868f2b6445f4343852a0ca467e889c867b119c19dc16b06390cde4f68762866b0aac180419b8556026209cc1390335025e09c8096830f04e40c34331827212a20bec139067903b609c80ec80fb04e403e401782fa005a0a4c149002d03a607480168303060400b41838306005a196c4a3002d0ca6198801686470ca400b4321866e005a06ec0dd002d03860708016863f128400b412f825e005a18ec67709850c5e33b84c4862319dc2e440278d36009a184c691004d0c1634a802686031a4c01342ff8b7e009a17dc4bd004d0be62e1802685e70dcc01342ef86ea009a176c36b004d0bae1b4802685c30ddc01342db86f2009a16cc4b9004d0b362e2802685830d8401342bd86ce009a15bc689004d0aae2de8026854716dc01342978b72009a147c68f004d0a2e1b8802685131a8401342858d3a009a137c69f004d099e316802684a7195c01342518caa009a127c62f004d0926318802684871964013423f902e1d6a117c30b05fd078630b81e08427099c147420d8a5e196a102c44507d50116166804483ab0e6c480418d89c206320cac62703a9063e185821283171974392415b856e0652054c3090151052e27187e4828f138c10641278616049a099c633183d04562be8bf4821318dc5a54103804222f2067c10917ee033a06dc2b30295002616389570e3e0a2c17082df0dba1bd40168008817f02fc0428026817f11b43e28813101e040c09b880c8007000c013834f197e08143d34003800602fc39781b111b21fcc65f81370f4e22ac4ab871f031e0ef411840bf84062c1c3974003858a18941748a7d03a210b414681ab13021e6438a871b129e05ec39086bf0e722f3c0c786c90dc6000a05cc0d901ae1f2a055c4c102ce024c1218324811f0fd4438407b8cc61c1c50e807b0d960f94117407b84a2093c2b886ca80930124025833b0fa9017e03d8b98808b0d0c176403d8c422c2a010c7eb11a200f44478021026e229a01bc6231311008605f8021121e0cc401e888f04922d443ce89710f4e255c3cd83c111a21fac48883f9185a311c60280da804302fc1378037017e0cc4099803d111e244405c88590492011401388d10fd6242440d80210156054c02f8037007a223c05c88590a7a1d2a02fc1470c5e14f432c888f011e172c10f821d00be04543d88cc5047e0072047c53d011e074410f8b4f00be1ec20a9c7230e4225c439a8c4709f9023e31787d306760d04077808f198a33aa099c81b121202fc01b826f015604cc42c81c514ad02fe1248623017e2062047cb5d011e1f3a0a3c62f0cb20a944f682b706ea12fc0c585e90d2902fe3f588d1007a223c00b89570e3e10a4602895913ba035c06c80bf195e1f0205fc03d111e32fc3cd8773002e1c7c4ee895901b2035c4ab8bad08521fac468824902f202fc02280270cb2188c01b84ed0d5a13740ee85150b4e094c3d287610f3a25c41a0885902f200f44478037008a009c46887eb0926222c388866b121e029c2ac84d509161eea05fca4b197e0d341a581470f4d00f61248623008a23443f582e9050a21640ad803d062e09bc31c80170f4e1e7423689570e3e1b0c4b88911188e30f40a9849302f210a45d685190cd60a2405f815706b900f6124828510b2188c46887eb0702229c01e829712221aac31c89030b9a1e6c3d3879d0e561c7c4b88502852f0e0401e8045004e1a741428859121e0a640ad82490c4627840bc82958752005a0adc28510b204ce14682490c4623443f5863913c21e9c0bc871f0e06260416481328173092431188d10fd618e4525872f06be15543cd87a7069a0d2c05c87210e3e1c0c67c887b02b5093614684d08493242401b8531049a138402280270c5a0e043eb83c7122e33240e887f70b4e0a5442c860704921ec420a861d05b6033401e868712550a5602d8299137e18e213cc68b0f61093601b84e1008a009c1c0815f0caa196432b803d0f9e12bc35541538d72031c39b403782a6242c13c890f049a)))) (q (q (q (ReplayFast.packedGroup 6 0x30611888ab014e02ee00180c080bf000c4918231094e22aa023c231014e00840f98003124622ac32182c7014e23643f98487063e277c66f804711b61eb43db85450e56255c004815105ee017c5d081a50cc602ec38383f6814f014c460402b92ca2d8a001c003005607b4490400384722304001865f007a255440f81ed1242029c44982490496025c0bc82d3051602f41828297006e2174186841f153e059c13d8324814f08e400180a7012e092a053c00304722304376885d03da2484010865f007a207c1948179122a093c220854100d6029c1a082ef05e625a404c80ef02b60a3c23240a78cbe08e4460803d049e07b4490895506020c1415182d911b6105c053425f801e21720f6c65f103e07b400182391182027e02d8274800708e4460881f0496000c01589210216217423682bf1155000e11c88c10042197c01e895505ba248456582170cea127c46d82a300060ab404f40038cbe08e4460803d05ba24840108acb042e255433a849f11b60a8c23688ab049605e402d885d0006224c124825f0601000e088800285bb11b4455824b0472230440f810b10ba0afe15f800f11250afe46c87f3026d0aee52d894313010a06508891484e7153c2a689168497207c32f81ec848f0b04180423980b60cac21288ab0472021c42e4205840a0c0211cc81f12160cac455832104721092120c54114ce01ac1c14239922a0034449830f058e016c46c87f304561e6c3d387210e3e256c4ac81a3005a069c06a80d70d5e01ac0ef86e10b8e2b1c078422b96a20c0a114c2a30be1085e3288ce68413169c1088296814f25544908b69050a19d2003c0a7096211c4118400592ae2d6c1468703000a2bc4003420580fa0e3c21d85f483eb0af40d7c24906010666133829700fa064e01c810e82d318940b2c00f1131058e0bc803682c3327c45840c1924623640608892829f0a5c180414d84ce0bfc12881fb0a5904fe15c8289073104ee526891a823f043c1808399059a0afa087c29705120c02014c05b140a00a2083c8631236248c41280d382d2043a057c05b124618e401e87ff06de231c0da82a90346016c31c88250406231c47287ff0d2e00341878c910a722264069892c8017266c3958355001500f601e87ff11ca248c4128591113202bc0078862815f188418a40858342246a01ec085004200f4057832902f218840838441027e053409d87d5023d04ee2208927027618e426c879b0ee616c20a6c7e10276221a09fc62108a904ee493804308d9047e2c8804e820f0ca40838891069e2eb439b871719a611b2083c8d50fde18840078639023e216a057c91500420e040f6813b11b21fcc057885d001e1644449403d8042188408387f311b222ac16383490c9207b448a8179175a11045c1861f0e6a255c06a80d90e56266c512845903260c6c005803d090e0eac09f822b0496132c2078228820f18840838638827709cc1e386330905041e3108021020e05343d3813b0e3e0cb407a8c1d144a216a0a6c7d9062a2132083c00f029a18840a780f5144a22a43f788d5020d053e0a7862112f505360a7862112f60cb20a1caa704e504d648d83031049047e0ce87a6816702cc42741158dda224a062c24905c20c0201dc03b121502f61248366816b08445ca407d85da0bac04c406d84920af4182403984ce1844129825100e6148a019c809152a203a00dc01104ce1a8c4aa829706020bb447b82eb03960262008c6a30a6a0cac2128199002230cc01c80330a6a18d4410806d002601cc00d854880db139c1238114806701b4019864f0ce900ce01987ce80db19b42be8a5f0026006c00e86330f0500e6008819902860c84212832b0a6a1a8c1ff803911ee072c2fb809900da02d408f852703a207bc0fa807d0afe2d9409a40b5816a07bc2958908816b194429a89090c660f1c223852703a22d1448586bd09ea1c9c425406d83f220841b1814c807319440cc806d02d6058c01c87ab016901b60368443016b111c484406d8126194400881990a6a05940368909017a02d4062881c823f0f2c0d940c58d462b7c0d983cf0796047c1c985f6817b1a8c4c181ae816b19440cc816500da004429a852703a206640a1832b00fa18d4291861919ea207203ec04f122a22a410b885a80db12ec495403982d602f2008c6a3033216d400884370bbe00cc3e786510ce900ce1d78674802316d40cc83210a6a1a8c019858d0cda178401c801100fa100423a81b308860edc11c844b018a03242bf8317011205940b0806d07320f7c189851f0a420c1a03ec011007200cc2f0858d0b7616d40cc8143064210941958c1715be01f420081b3016a0d8465b833a802300e4019866d0b1a0664190832b0a6a004463781af8a960d4440e40118a9616d4039851f0a42146c22187a108ae1874064823900220b7201cc5350332050c019858d007100ce2da8199028614d435181af006600e615d803880671a8c29a8321033216d41138205035e17e41cb83930b76026457282bb121200cc1ef806d089203ec076811a80670ecc20e803307b506be33a86130ca231620ccc5350d4619cc0cc82a7035d0666198849904e6127c212832b0332090408a8d60833308241988499093e14d4274801d0b6a045441081990a4a312406a8555009d082619884990ce6109419585350d462d4c229844d0b6a) (ReplayFast.packedGroup 6 0x31a086c06b0a8232444fa817714262d32063c203008a031c31c40f7834222fa063c79d12e21e9c38f879b118e22d43ee8d01113902f64d184da804f02f4427802712aa000c06381c109220a1413887cd00b6010c07d834112f5031e05e884f004e2554063849106660a14010821708da19d414a884d093e05e45ca82a300b61f34428813712ce212c1a081ae818f02f4427802704e205e400187cd10a2016c31c896713c21e9c14d89570e3e05cc236884c817b02f4063828d04c203da07dc267029d03de00180c7017a009c4aa8021065a07040a0828509e9018e1248062818f009c00180f7052902f60138003102202f407d89550082040c0638885021a15642b588c5173e19d404b84390546001a086c2490082136402d8b7d1a661da416182c70ee622fc44e80fd17e60a2c54c8306818f25545ef86ff04220d045cf80c681f702f4013800301ef11b401440c78b4e22fc1278300817b009c17a8810804f02f443180030f9a2144081805b004e031a072c3c7122e04cc5328022818f016c063884d046206d42ba86390f3a346c5eb40c780b61f3442886430c721e6c3d3879d0e3e25c44ad84db13462532062c1b50aea0b1416f89b5129e0eac3d981770cd502f605e87ff04b2000a05ec003005f016c0d8863911de1e9c3ce85610ae61c7c4de897112f20b9c6348c47059628ec017839b0d6e124c08640b1916a1f74023407581fa32045da8ab100ea0b840cf40a7846e213a04dc0f9024e07f416a8cf48127099c12882ff0601022e1f780b10eee0eac30184870322117203ac2db1685011e02d8026808b18941f940278c72009c3ce847312e206a40db848d165a1f2c05c82cb04d5009e24a85730d81005e17c80c4800f090c05e4003903e001c0018923008e031c11a81be800f001c023804500ea224a003c007008e000c4918017103e242c18780c7037e05f415a828905821b544c1809901de18341204007808e207c00788c1103e00843f988d90006248c00b804700d6080c44980e5124215040038153122a093c220808b129e25644ee80d501ae036401380a681171ce43d98429175a0a4c3884027858a016c0d181a70d5e1b8407881d10442087c08982a512fa1192003c893000e256404589dc800f000c460892301ca248448a824f002e25cc45582430fe62364010881f008e080c38e894f0ec21ce43d98bad08521c441a0809b000e263c01380fb0335022e00b80d901ae0354460881f0042011c3f988d90006248c44980e512422454181824f055a15044b988ab048601ac10181a30d5a044410f81890116024c17982ab030e009c10a845f01ee29943b241118406068c356821f03120802077c24305e60cd2072c021103e011c00b8003124623643f9888b04562452023c0031246005c02380c192923112023c0470006005c40f80c111260394140817c81cb011c063c0031246005c02d8327120622aa060c04711b2000c491801710ba1fcc02f892104121bb415780a302220c9c45540a3851214d40e58d0b0331011e42e80170006248c46c87f31182011c622819d0f6d011e46c805b0006248c00b885d11821fcc48a8021103e124c023824901fa29344c78b510962098c360879d0f4a1c7c4b88761077a199c2388405059d011e46087f311b2217400b80471125017e5b180c70f39011e02d86390e5e155402887a7005a069406b834d06961acc43d40178146207c4858047002e060c18580f5023603f448a404790ba017c00b80031246011c460890b103e2454526803716a2133c05dc79d12e22c9202fc05f0147005c03ac00f103d017e40f805f1182011c001892310ba17744908289002e0af448580f503060c2c1cc88f701f2046a02fc90b008e2c1c42e80170006248c40f80050f4e2d445268914802f207c48580471126005c02f80e50089017e376885c808b000c49188d90fe6028c4604017903e224c16280031246011c02d88d90fe6242c07a805f118204540a9885d122a01d4490854100d6029c00b89ed008a03bc0898b2e808b011c02f88c111b2000c49187f3122a01d449080f50a8201ac05380170302026415589ed02e21104127815308ca267c25882d901760adc0a4854101ea016c22e8c09182e0f2c5a985f30aa20a0c0e881e7008a1d94455812f026102ee4f685410be20cdc2ac8431079605dc335875f09a9029e0a982c500b6237c08c80ef01f61f8c4f6834b043e068c4ee894f0e721ecc62384fa80eb000c49181550605017e07a80470306017c49082890dda217418782b507322aec03e405f8006248c2e685dd037e2172023c0a7103e000c491805b11b21fcc023802100be028c44989150c6e110407e8465096218e4643879b0f3a266c4b88cbb164a311c367405f903e017c449825f0006248c02d88d90fe618e414c807480bf23643f98590808f029c40f802101ea08c445580bb00be07b4053881f02ce060400b8099004208c4455804701760b8412489210556017c00189230c8603d40898c09143611744738307004e09dc0fc8915150a0b642ac855716a5011e053881f004203d402380c102a207b648a8c09134d059e11888ab014e207c01080f50176017c48a844101fa2acc22e83cf023105460018923046222ac32180a7103e016c46c87f301820c3442e8639053200ac3ce894b13c225c42ae817b03ad)) (q (ReplayFast.packedGroup 6 0x11600180210c4218e43d3871f152a02b404d8045064222c4508891a8137000c01086210c721e9c38f803d0686231a04bc0111049008e01180550642209202ac08d0041008e011805509d6000c0108621087d0156006832110c5011619088988047008401e82f5118d0086022805500060084011805b064e240c35e40958f8a011a045c0d512ea1b4a02ac0230042000c0228055010b0c9c01440558042008c02a808510c6209418781a3001a2264154805b00d6086c0e886390aaa1e6c06a8232810b0154010802300b60c9c04a88b080ff099c27382ff0a49015601080230849014614b82af01450116010802300a5009e14b82890a6a089c2f784370331008e0018027004631540e08911125a0a5c29a882501ca246a021c243048d008e00180270042006c01181c11045008e013802100362554137800304ce010c10181c1121e008c2ac86750246139c04982ff057a0bb4184814d078e11f2011c95504ce2464526844102660f1c44b8a67058a007c011836b06ae0eac2968b6d05fe048a021c0b1000500ee42c800d111d009e013800300763154412403b8076009c03180448077008400180271a5e12444aa826f1012018c15a880d00aa206c2ac8485042e15041148ae8804f000c69780030042009c021803b008a06b4311807f00a21fec1c4405184920a2402880ef02f901fe18582bd04de25540fa804d121e246455880fd088230645da404d85560142022c04f0006303c02287150ee6013201dc021004e010c24882890076092403f403b8042124414480031096310402a88630ab2255401d885b042e12141278b950546081203fc051055603bc0fa895502f9014618582bd04922b7c09f809b013101160da82c5181e02845ef87150e3634cc39086bf0ac607a454381590425010e0018d2f0042000c021832118aa24b2021c021004e060c144804504920af41858042808b0084001804509b213ac0278c4110c6244448d81db049e11042cf8715181d0116190802080870e6447b82a70135009e0018203004e000c010806b061e003426c82b5051215043d08c91044607440d182ab0be215643118a550ed21dcc28b83c300d623ec1c140279a5e1242010c043008a009c0018021102234bc05e81028043010c4088027032e010c02282030006008404588c68043009c0cb8021008a2554142805104ce0a5c07d815b061205b404c82f3012d0146021802704060fcc001802704060114021802100a215640cb828512aa06d4162897f0e36040c45f895d049e11044668675012e299c1d58439068e13dc06f83fc80a301541f94043804201140138003013e065c028804300fd0146001804500a229fc031880c80a3009c001804514fe01da010c085102202140018051008a009c10180b100420cb44aa82850cea15642c6857d15d23524133829706120b6440e4085810a0bd40284085808a009c1018003010a02c60e08490810b0144010832d01ea255414286750b1a15f405880f506d22d4a028c045004e000c0288197018e021403fc8250aea03144068d49052e01fa062ccd3058a204c3e2894f145a1ce43d9848f091233ec3de4085804e000c0228051032e031c021c021018a1ffc0218084818b031403b40c79022009c10188c700060114028819701170fcc2ba805501ed014602281c1000501160228051004e022c03b80be8163073c3f48ac508b5022e02280510006022c0bc846d06721af2045c29500a101160288027008a2e7c0cb833312aa040c33a8439054604aa022c8110162009c0288203008a040c00188b50fba22fc1f9824f08820b1431c879b0f4e1e7439587730e3e26f406384d91272167c0ee80f1113a256c2aa81b701aa035c512845918ce10e41d587090a8a13cc11685690ab6049404540f188da0142063c811017b0c0c45f40b185ea0142045c64b025901460588027000601444128103011605940cb82ad104a031c05e8b510f361c840cb882502d223943ff82c50e5e15540d181b70352035c35a86e500d6150410f81d101e1031e156882502d223943ff813516a21e6c39785550e42068c0db81a90db60ac40358c84817b0c0c48d408b904a059447287ff06f623943ff8137046222c2028c0b1004e000c045805080ff07c4295881c80ef003c02740518206031c02888130f8a011c3e2881300b618e43cd87a70f3a0dbc38f897109b6268c32186d280a3065c06385730ac201440bc826312ae0e345d682650e3e124c0cb820300b618e43ce8971188e28ec16f81a3017a01fc03b888680ff1adc023871300fe0a7a05ec2630e3e124c02d86390f3a25c451d82df03461e6c3b98729032e0ab4546804700d6150410f81d111aa0b940d04051818e0ab402d86390f361e9c3ce871f137a25c40288661017a0004443830d021900063b9872100b6136c36e8001034613bc4d180490b621c02000c2df050e0b9c1658000817b1c8402d82c513ba2a345cd80bc80a3016c31c879d12e21e9c38f89df14760b7c0d180510462220c03bc30d00ed014602d86390f3a25c44ef820300a230fc44f405180b618e43ce897114761e6c3908a8d0f4e1c7c16f81a9036e345c26d86db00a21be4158834b027a078a063c05b11de18e4360894b036e1e7424784890c0218fc0ea8c4e811702c4001805b01160082058c0270006231c05888110462) (ReplayFast.packedGroup 6 0x7bc0954065807e0722001c065009e008400180991132231c162807f02c21404008886280ff002c03f409981520084005820b0bba15bc03e80a702ba10cc42d80f50351002e1338021024e01f406680ea8007019402780991132189400586390f4e1c7c03f88b1152a000a03fc625125a18e43d387030e3e090c068886303562f344eb81d101aa099c0ad811b00fe0602068c2030005026604c80a9804201240ad811902ee15640d1866b12ee35d204cc04f058201f412182670042049c024815b023604640bb81a306fe044c1e381730302186c054407d80220082032c0b7113223943ff804f00fa22c409b8065118d01f60278267013201f2066c4430316034c53383fa8133049c29c80e5034a05b423180ff03160e8a032c06500fb099c010812702360464088837f030e069c22183a501be05ca032c2670042049c187853901ca069415480ff044a0874221825300ca07bc0f5861d00fa026456f83fb01a2033417d816e81d7049c29a808f028503860078020816f0084024811b023205dc0d18187034e22540898172809f013c05b813b004102de352815a804304140838063004102a612182ff06be33c2010c05b020e041431a8127104a03840108811015220241268823052e14d429183c7103902a64128107020a053c05b82970486208c054880f034601e2010c635057a008440485dd10460a2414b8535021e063401c40e1904a016c0828635024e056c2ac80af01c22ba431c80290f3a203c4b8894c803b110c44a80eb03ee061c171801c82870524041814c820f041c40e407780ee065a088c1a7030e0694133812706fe0e9408880a516a6094417f81fb00fd041640e8441020a06a2094c0a108b21fb40708d72809f013c48d8107828603c2054c539024e04a4063854d01520db207fc0c701fe2d4a027c04f0232068c4ee894f0f662bd40ad40d38cba059a000c0d30001000e0018106811f023c0004147828e00020dcc219000106de0f08000836b06ec00041b1837200020d7c1cd000100260018008816f02dc00041ad896a00020d4c6d70001069e0e38000834b166400041a1895600020cfc42b00010676159800083370e540004199865e00020c8c47f000106360c6800083130a84000418784d200020c0c207000105ce668800082e30a74000416d88d600020b4c3190001059e1a9800082cb06f4000415f84fa00020adca5d0001054e12e800082a3057c000414f87d200020a6c9530001052e3798000829308340004145829600020a0c607000104fe0a28000827b08ec000413594da000201ac035000104c65138000825f3644000412d89fe0002095c993000104a65248000824f13840004125906a000208dc531000104663f88000813b027400041158c120002089c129000104462098000821b33cc00040ff8822000207dc68d0001030e061800081ef0f5400040f194ea0002075c3cd000103a65d3800081cb29ec00040e1868a000206dc5810001031e2848000818b071400040bd8a760002058c3b9000102be19f8000815b164c00040a987760002052c5050001028e28380008143142c000409f89ca000204dc4e30001025649b8000810b162c00040778a7a000202ac587000101261da8000808f14fc000403d800214bc1da8a5d14da081a017c42d000100a622181fe804302a4000401181b60002005c00109c214bc04782970512066415c81ca800713b4000c0010022000c014800b116a0084409800d010a2142010c029001622d40108621110e0b1431c879b17520cac4c84029804218840008a450079002e01780030002002c17480490fba00a40008003008e0282014c07700520fca024c02f0016000c0008011064e00840148621045d002e02487dd110a015446380770016227203bc01108d901563ee8001008e000a024c0010092000c00880848093013c02a80210c42000c00080110c721e6c3908049001611b435e400b8042188431c87a70e3e1e6c162801112b6002c2aa40558042188400086390f3a25c462280af10c500be01780ff0002000c04a8824805f00840468011084a00840008011101a20943e284930e320c9c40740018042000c04d8001073e0e8445a803d00aa00bc11e8851058a01da000c011052a026c01080a1000229443d989950145015604d80548003026c0508003005e008404d808d0c7a188431c879b0f4e1e7438f89bd12e22c9404f80010f99028e52d80208143008401e88c6813f123c24480210c7a000c2b080eb096d026e0088052812f03a40708796808b0c7c0f98ae8808311ec19e846080630ec41cc4011800607040084023922e09cc294827f06210046008802301820082011c021000606d43108023011a209431c87a70e3e256c12a40238046008400181b50c4218e43d3871f12fe0b0c16286390f4e1c7c17380d5009e02943f783888047008401e8003036a18843ee83888023008400180110c7a2fac01080110006279c0da87b70e3e277461484910062008c404854b101900c6010808d0047008400189e70f6615d40da876d12821edc38f89dd0b3600c40278257001e1f32008c0230022208c0088055008a025c010401180820044190892c8023010402280210c4218e43d3871f152a004419188b080830114010803d0081011602280550006008431086390f4e1c7c4128a9504a9))) (q (q (ReplayFast.packedGroup 6 0x4e0038810801f001c046400d813e061c05140078046001c0a88021001a0c2c00b85cd001e09bc21282bd03ea01b400e801312120c2c07e818f04fe0bf2009c00700921e7c00984c0803b05fc0184013861605442208013036a2c3a007c01700460084006800f003a00cc00f8858803b003c0c1802f1211003e0038049004e003c00e801f800216ac3118b510f361e9c3d1877313361c7c38787030e9e2a6c1e98bcd032a3574038850f0096157c05c401d8002188c117400f800e003c0ce8049033203dc0d888950722116200bc0230042005c0068007084a001c42c832b0059005e185800d000e0544024819d003a06cc0c480e90142108401a826f057a092433a8d1302461c1400f801700c2135a01ac01d000e003c48c40218046001c01a84250072008444740398002011c5a887a70e3e223c48480e3058a035416f81df0346171c34b40358046001c024819d036600d406a810d0aaa02b406d8b7a806b0004003804903660544624845d0656127c52f8b5101861e9c0d1871f1ae900ce2128006804f03d4196845c8047206c000800700461094031880d058a2d44195826b0f4e035438f803303421a1400140239036001c011881d001f01240a8844101e206a431b8499093e010400780730c3a030c01f8c748047207400e80230092001c07881a901aa009c00085ab01aa00d404d80db021900d6000849f093202d468a40278246225c06181a3140100760248007017a0072011c049000e011c00e881d0342011c02480f10932127c0398068803b05443518055090a029410b80228037312404d8026800f00e4003891a802301240214007800200e450a803b002200d4027801d00020034249803d1206006c453804d0512001a00ec19d092623543f7805f0d82007448c404f807600d4006803910b500d600080110072285402889090002080c31c879d12e21e6c390890309260f241c086c11476013c2ac8bcf110e00d402f8896809f18e43ce89710f361dcc3908b251476199c300804e80a300e401d805100722422028c001027a216a01cc03b00720144185802f0c6e03f456f818511fe0d8c60d82d7161e2442028c911113200540d44043817a06b201cc03b002200e4021403d807a0002021c01100860144185802f0c6e03f40c288ff0c322ed40588061023a00fc06380bd00350146000838110b22d443ce8971188a00045a8879d12e21e6c3b987210c46240c249866714761804447804f8002076c54782f10a2e09b40ac83c506b61cc43a440438002188c0088493008e01ac0cf80c1049e010c0cb856f0d81010e000830f001a0ad4144817d01de088a01ec0bb16a100ee40e88251036004401cc1a901aa0242009c10902020d9415e879f063900460088012805f0c2c31b80fd1602019c53483e6802300040c18011122204f407a802910c624b45a887a70e06014c0d58291179a083c0ed805711320c2c090401180a60044191802d01ea06a401485dd123100b600088a705a22a52014c0bd005100460008623064600bc248856f005a252c0088643114d00be05e802f10b2012407a819d011e027409a8369010500be05e818300220c3c03582b5027e284c3d880dd024100b6000856f0c46216402481770d8100a602480f501f604d43f68c490301009e0cd81288027004c40d40238c16003a009c013104900762ac812e802720740a98323101d003e30886190136323a005c45b0c1a116c3f486170c26110c44a8191028e02bc647400382ca01240a5845b018a2252000c0030206000400e800b001e109408d830b02a218d400982bd04de008c0368adf00ea047c04484c108fa120404a4013884a0cac17480030076229c16382ba8017000c081800b003a0004001801312220034001801a8027000c0d7890880170074000800b0616060c03a80268017000c488801d00020c2c0068003024e009c0d780fd0266004c00581b104f1009e0018908804718d409382cd0385006e46887eb10b2017c487400b90b2177448740018006040c001888f0016006c21280030002008616288590d062602000c00310360c84187802115be099c0018127028200040358023022e03b406480cb02bd008e1378151019e0bb40b583048037000c44780031222006c00188590016008c48785dd0fd6234402f80528047099c0018297051201440218b05114e253c32187b30cca1564013402184ce0b3403f401b8006242400180011035002e00181030042006c00189090026000c00589088043000c484800b00061a94488400b803a0004005401d8006206a009c1270236008a005c633024e046c1e3837f0249000e03e80990006012408d8119025a05140d980828007013c0018013003a0384054800b00b6082c0108863010e22c2010c5dd109a01e40d18118803b03841338127052e14d404787f900720464032803c8017004c0548003009e099c010812705a600a4145824300162e943558093060a130405580f911f1004e00180e10152013c00980b3005e016c174820b016e1ffc43188b1053218e41c589e10f4e05ec4ab871f0e062e8411f895b0d921be4016805903c9004e133812705a600a4121861d003a051c0c880af002502a60018021149a246c027800301320af40548021149a038448c85dd10b502a61338127052e14d404781928133056c12d811880ff) (ReplayFast.packedGroup 4 0x4e00180f5001a0cb408a400d8002000c005813d10c5002e0018001001a197c311800b01aa03d4249801302f2098c5a8896713c21b04361879b0f3a1e942e9856d0b9e23ac3b989710ec211c454d847702ae311404040138006001c053801507e1002e000800d0c46197c005820316a21e6c3d3877312ae1c0c0078b1300560bdc47e817500260e7454d824505ca359c2d581db06b9004e0008b510f4e255c47e817505ee1e744b88c4707f230b4101870316260a6402e86d10d920764079400f800e08da006c0010006001c00680e701ea124c311820b02621564360400d800e082c0b981a9017a06da005c0090352216a004c001027a000a002c0070006000409e884e8007001c08180010012188c0098003104a00140bc80371012074c003820b02d20684342400580062094009800f10261f14031880d026e0ca44074003800e002432f8139000200243118013001e000c4048639035600143d340038002001c009800902aa082c03b804902ca04d404b8045000500260098009017e2092004c009012203540d4881c80130a5441280010026002c5a887a70f3a255c4b888130f8a0bdc6168009101200ac0eb86d2801300040098b510f8a1e9c10180090da5002e00380010c46082c31c87a70e3e022c04280bd0092003409a80450015)) (q (ReplayFast.packedGroup 3 0xb2438481d915d62874362806f00b1000e0058009000a042c0048005001e001c0018199009206740d880f706fa0062005c00100120014311800d05322d444f087a702ea05ec38f870f0e062b3400581ab1302357454a8bcd041e0b240ec802500f5002e0058003052a03d4024811508b20da42ce831f088a006a006c003000e03d40048005001e0cb41ac400980020014004800d02c6001c00180290415003600380030022082a004c0070416002c46381690872026c0b840058002188c0098009000a05e40e9800d00060664024819d021a06c407b80d500310026003820b001a01540b481b9093e00245ca809b025d) (ReplayFast.packedGroup 1 0x8007020500060008623000a0024005800305222b740038001052222d43ee8b5103561e9c38f870f0e0635744c08a9510ae2f3410780d901ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h48 h52 h58 h60 h64 h94 h100 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3936,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z306 7),Z4016,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R u101 Z2313 101),(R Z3235 u64 64)⟩,⟨⟨Z535,Z4128,Z535,Z535⟩,Z1390,Z2577,Z3512⟩,⟨Z795,Z1606,Z2784,Z3820⟩⟩,⟨⟨⟨Z35,(R Z3955 u12 12),Z35,Z35⟩,Z1020,(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z340 7),Z4052,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,Z2373,Z3299⟩,⟨⟨(R Z598 u108 108),Z4154,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u94 Z1474 94),Z2639,Z3572⟩,⟨Z859,(R u37 (R u1 Z1678 1) 37),Z2803,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1070 u69 69),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z398 1),Z4073,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1234,(R Z2430 u112 112),Z3337⟩,⟨Z663,Z1553,(R u100 Z2692 100),Z3635⟩,⟨Z902,Z1763,Z2845,Z3884⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3995,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u7 Z1132 7),(R Z2217 u108 108),Z3166⟩,⟨⟨Z473,Z4095,Z473,Z473⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3424⟩,⟨(R u71 Z740 71),Z1583,Z2758,Z3762⟩,⟨Z938,(R (R u100 Z1870 100) u108 108),Z2889,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3940 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z992 u28 28) u52 52),(R u37 Z1911 37),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z320 71),Z4037,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,(R u48 Z2332 48),Z3247⟩,⟨⟨Z545,(R (R Z4132 u42 42) u43 43),Z545,Z545⟩,Z1425,(R Z2591 u122 122),Z3521⟩,⟨Z811,(R (R Z1630 u30 30) u64 64),Z2791,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3960,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z365 71),(R Z4057 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1219,(R Z2377 u112 112),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R Z621 u5 5),Z4160,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1529 94),Z2644,Z3579⟩,⟨(R u26 Z873 26),(R u101 (R u65 Z1704 65) 101),Z2807,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z421 65),Z4078,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 (R u26 Z1244 26) 57),(R u48 Z2439 48),Z3353⟩,⟨(R u94 Z694 94),Z1557,(R u37 Z2710 37),Z3651⟩,⟨(R Z911 u90 90),Z1817,Z2856,Z3897⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4001,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u7 Z1143 7),(R Z2221 u108 108),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z484,Z4101,Z484,Z484⟩,Z1341,(R u121 Z2529 121),Z3445⟩,⟨(R u71 Z748 71),Z1588,Z2765,Z3775⟩,⟨Z945,(R u37 Z1880 37),Z2894,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3945 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z328 71),(R Z4042 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1195,(R u48 Z2344 48),Z3258⟩,⟨⟨Z577,(R Z4138 u42 42),Z577,Z577⟩,(R (R Z1442 u90 90) u124 124),Z2607,Z3545⟩,⟨(R u1 Z823 1),Z1641,Z2795,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1050,Z2011,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z369 71),Z4063,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,Z2382,Z3321⟩,⟨⟨Z637,Z4167,Z637,Z637⟩,(R u94 Z1536 94),(R u100 Z2676 100),Z3612⟩,⟨(R u26 Z879 26),(R u100 Z1750 100),Z2829,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1098 u30 30),Z2152,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z430 65),(R Z4085 u42 42),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1253 57),(R u48 Z2450 48),Z3384⟩,⟨(R u7 Z707 7),Z1562,(R u101 Z2736 101),Z3670⟩,⟨Z917,(R u100 Z1854 100),Z2869,Z3901⟩⟩,⟨⟨⟨Z267,Z4006,Z267,Z267⟩,(R u7 Z1149 7),(R u37 Z2281 37),(R u94 Z3200 94)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4116 u43 43),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R Z1365 u28 28),Z2560,Z3458⟩,⟨Z758,Z1592,Z2769,Z3783⟩,⟨Z952,(R u101 Z1890 101),Z2907,(R Z3924 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3950 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1009,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4048,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1200,Z2361,Z3262⟩,⟨⟨(R Z594 u108 108),(R Z4143 u43 43),(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1468 u30 30),(R Z2619 u52 52),Z3566⟩,⟨(R u65 Z849 65),Z1657,Z2799,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,(R u100 Z2050 100),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4068,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1228,Z2420,Z3327⟩,⟨Z652,(R u94 Z1546 94),(R u100 Z2683 100),Z3616⟩,⟨Z887,(R u100 Z1754 100),Z2837,Z3880⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3990 u42 42),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u94 Z1119 94),(R (R Z2167 u108 108) u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u26 Z457 26),Z4091,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u121 Z1279 121),(R u57 Z2490 57),Z3390⟩,⟨(R u7 Z722 7),Z1572,Z2753,Z3752⟩,⟨Z924,(R (R u100 Z1866 100) u108 108),(R (R Z2884 u52 52) u64 64),Z3907⟩⟩,⟨⟨⟨Z290,Z4011,Z290,Z290⟩,(R u71 Z1169 71),(R u101 Z2304 101),Z3225⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1384,(R Z2566 u58 58),Z3501⟩,⟨(R u48 Z774 48),Z1598,Z2776,Z3792⟩,⟨Z961,(R u101 Z1896 101),Z2911,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3937,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,Z1905,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z315 7),Z4034,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1177,(R u101 Z2317 101),(R Z3236 u64 64)⟩,⟨⟨Z538,Z4129,Z538,Z538⟩,Z1391,Z2586,Z3515⟩,⟨Z796,Z1614,Z2786,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3956 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1021,(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z342 7),Z4054,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1213,Z2374,Z3305⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,(R u94 Z1479 94),Z2641,Z3574⟩,⟨Z864,(R u101 (R u65 Z1692 65) 101),Z2804,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z402 1),Z4074,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1235,(R Z2432 u112 112),Z3339⟩,⟨(R Z675 u30 30),Z1554,(R Z2695 u124 124),Z3644⟩,⟨Z903,Z1765,Z2847,Z3886⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3997,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u7 Z1135 7),(R Z2218 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z477,Z4096,Z477,Z477⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u121 Z2519 121),Z3425⟩,⟨(R u71 Z742 71),Z1584,Z2760,Z3763⟩,⟨Z940,(R u37 Z1873 37),Z2890,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3941 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z994 u28 28) u52 52),(R u37 Z1913 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z321 71),Z4039,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,(R u48 Z2333 48),Z3251⟩,⟨⟨Z573,(R Z4134 u42 42),Z573,Z573⟩,Z1426,(R Z2592 u122 122),Z3524⟩,⟨(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),Z2792,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3961,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z366 71),Z4059,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,(R Z2378 u112 112),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z628,Z4161,Z628,Z628⟩,(R u94 Z1530 94),Z2645,Z3589⟩,⟨(R u26 Z875 26),Z1712,Z2811,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1083,(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z422 65),Z4082,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 (R u26 Z1245 26) 57),(R u48 (R u44 Z2440 44) 48),Z3372⟩,⟨(R u94 Z697 94),Z1558,(R u37 Z2716 37),Z3663⟩,⟨(R Z912 u90 90),(R u100 Z1845 100),Z2858,Z3898⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4002,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1145 7),Z2222,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z487 u90 90),Z4102,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1362 u28 28),(R u121 Z2532 121),Z3449⟩,⟨(R u71 Z749 71),Z1589,Z2766,Z3776⟩,⟨Z947,(R u37 Z1885 37),Z2896,(R Z3921 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3946 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1196,(R u48 Z2345 48),Z3259⟩,⟨⟨Z578,(R Z4139 u42 42),Z578,Z578⟩,(R (R Z1444 u90 90) u124 124),(R Z2615 u52 52),Z3551⟩,⟨(R u65 Z840 65),(R u94 Z1643 94),Z2796,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1051,(R u48 Z2025 48),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z370 71),Z4064,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1225,(R u48 Z2385 48),Z3322⟩,⟨(R Z647 u69 69),(R u94 Z1540 94),Z2677,Z3613⟩,⟨(R u26 Z881 26),(R u100 Z1751 100),Z2830,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1102 u30 30),Z2161,(R u121 Z3138 121)⟩,⟨⟨Z436,(R Z4086 u42 42),Z436,Z436⟩,(R u121 Z1274 121),(R u48 (R u44 Z2453 44) 48),Z3385⟩,⟨(R u7 Z710 7),Z1563,(R u101 Z2740 101),Z3679⟩,⟨Z919,(R u100 Z1856 100),Z2875,Z3902⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4007,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1158 71),(R u37 Z2285 37),(R u94 Z3204 94)⟩,⟨⟨Z520,(R Z4117 u43 43),Z520,Z520⟩,(R Z1366 u28 28),(R (R Z2562 u52 52) u58 58),Z3488⟩,⟨Z761,Z1594,Z2770,Z3784⟩,⟨Z954,(R u101 Z1891 101),Z2908,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3951 u12 12) u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1017,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨Z334,Z4049,Z334,Z334⟩,Z1202,Z2362,Z3263⟩,⟨⟨(R Z595 u108 108),(R Z4145 u43 43),(R Z595 u108 108),(R Z595 u108 108)⟩,(R Z1469 u30 30),Z2632,Z3568⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1666 1) 37),Z2800,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3971 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1062,(R u100 Z2056 100),Z3105⟩,⟨⟨(R u1 Z392 1),Z4069,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1229,Z2421,Z3328⟩,⟨Z653,(R u94 (R Z1547 u90 90) 94),(R u100 Z2685 100),Z3619⟩,⟨Z891,Z1755,Z2839,Z3881⟩⟩,⟨⟨⟨Z179,(R Z3991 u43 43),Z179,Z179⟩,(R u94 Z1120 94),(R Z2168 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4092,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u121 Z1280 121),(R u57 Z2499 57),Z3412⟩,⟨(R u7 Z725 7),Z1577,Z2754,Z3753⟩,⟨Z926,(R u100 Z1867 100),(R (R Z2885 u52 52) u64 64),Z3908⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4012,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R u101 Z2307 101),(R Z3232 u64 64)⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1387,(R (R Z2567 u52 52) u58 58),Z3505⟩,⟨(R u48 Z778 48),Z1600,Z2780,Z3810⟩,⟨Z964,(R u101 Z1898 101),(R u57 Z2919 57),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3938,(R u1 Z6 1),(R u1 Z6 1)⟩,Z971,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z316 7),Z4035,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,Z2325,Z3240⟩,⟨⟨Z540,Z4130,Z540,Z540⟩,Z1392,(R Z2588 u122 122),Z3517⟩,⟨Z801,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2788,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3958 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1022,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z343 7),Z4055,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1215,Z2375,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z605,Z4157,Z605,Z605⟩,Z1499,Z2642,Z3575⟩,⟨(R u26 Z866 26),(R u101 (R u65 Z1698 65) 101),Z2805,Z3863⟩⟩,⟨⟨⟨Z87,Z3978,Z87,Z87⟩,(R Z1074 u69 69),(R u121 Z2100 121),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z415 65),Z4075,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2433 u112 112),Z3351⟩,⟨(R Z676 u30 30),Z1555,Z2700,Z3645⟩,⟨Z906,(R (R Z1787 u36 36) u43 43),Z2850,(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,(R u7 Z1137 7),(R Z2219 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z479,Z4099,Z479,Z479⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u121 Z2523 121),Z3427⟩,⟨(R u71 Z745 71),Z1585,Z2762,Z3773⟩,⟨Z943,(R u37 Z1876 37),Z2891,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3943 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1915 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z322 71),Z4040,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1193,Z2339,Z3253⟩,⟨⟨Z574,(R Z4135 u42 42),Z574,Z574⟩,Z1428,(R Z2593 u122 122),Z3531⟩,⟨(R u1 Z817 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2793,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z367 71),Z4060,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1221,(R Z2379 u112 112),Z3317⟩,⟨⟨Z629,Z4163,Z629,Z629⟩,(R u94 Z1534 94),Z2646,Z3591⟩,⟨Z877,(R (R Z1734 u36 36) u42 42),Z2813,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1089,Z2148,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z427 65),Z4083,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1248 57),(R u48 (R u44 Z2442 44) 48),Z3373⟩,⟨Z700,Z1559,(R u101 Z2729 101),Z3665⟩,⟨(R Z915 u90 90),(R u100 Z1847 100),Z2859,Z3899⟩⟩,⟨⟨⟨Z188,Z4003,Z188,Z188⟩,(R u7 Z1146 7),Z2276,(R u94 Z3193 94)⟩,⟨⟨(R Z491 u90 90),(R Z4114 u42 42),(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1363 u28 28),Z2541,Z3452⟩,⟨(R u71 Z751 71),Z1590,Z2767,Z3778⟩,⟨Z948,(R u37 (R Z1888 u5 5) 37),Z2897,(R Z3922 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3947 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z331 71),Z4045,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1197,Z2349,Z3260⟩,⟨⟨Z580,(R Z4141 u43 43),Z580,Z580⟩,(R (R Z1446 u90 90) u124 124),(R Z2616 u52 52),Z3563⟩,⟨(R u65 Z843 65),(R u94 Z1644 94),Z2797,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,(R u48 Z2031 48),(R u121 Z3040 121)⟩,⟨⟨Z386,Z4065,Z386,Z386⟩,Z1226,(R u48 Z2392 48),Z3323⟩,⟨(R Z649 u69 69),(R u94 Z1541 94),(R u100 Z2679 100),Z3614⟩,⟨(R u26 Z882 26),(R u100 Z1752 100),Z2833,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1104 94),(R (R Z2164 u108 108) u122 122),(R u121 Z3142 121)⟩,⟨⟨Z440,(R Z4087 u43 43),Z440,Z440⟩,(R u121 Z1276 121),(R (R u48 Z2459 48) u64 64),Z3386⟩,⟨(R u7 Z713 7),Z1566,(R u101 Z2742 101),Z3706⟩,⟨Z921,(R u100 Z1860 100),(R (R Z2880 u52 52) u64 64),Z3905⟩⟩,⟨⟨⟨Z284,(R Z4008 u42 42),Z284,Z284⟩,(R u71 Z1163 71),(R u37 Z2287 37),(R Z3205 u122 122)⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,Z1378,(R (R Z2563 u52 52) u58 58),Z3491⟩,⟨(R u48 Z768 48),Z1595,Z2771,Z3787⟩,⟨Z956,(R u101 Z1892 101),Z2909,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3952 u12 12) u43 43),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1018,Z1957,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z337 7),Z4050,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1203,Z2365,Z3292⟩,⟨⟨(R Z596 u108 108),(R Z4146 u43 43),(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1470 u30 30),Z2636,Z3569⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1672 1) 37),Z2801,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3972 u43 43),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1064,(R Z2061 u112 112),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z395 1),(R Z4070 u42 42),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1230,Z2424,Z3333⟩,⟨Z656,(R u94 (R Z1551 u90 90) 94),Z2686,Z3620⟩,⟨Z894,Z1756,Z2841,Z3882⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3993,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1125,(R (R Z2169 u108 108) u122 122),(R u121 Z3150 121)⟩,⟨⟨Z467,Z4093,Z467,Z467⟩,(R Z1282 u90 90),(R u57 Z2503 57),Z3415⟩,⟨(R u71 Z736 71),Z1579,Z2755,Z3756⟩,⟨Z932,(R (R u100 Z1868 100) u108 108),Z2887,Z3909⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),(R u101 Z2310 101),(R Z3233 u64 64)⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1388,Z2573,Z3506⟩,⟨Z785,Z1603,Z2781,Z3813⟩,⟨Z966,(R u101 Z1899 101),(R u57 Z2920 57),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3939 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z991 u28 28),(R u37 Z1910 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,Z2329,Z3245⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,Z1393,(R Z2589 u122 122),Z3519⟩,⟨(R Z808 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2790,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3959 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z344 7),(R Z4056 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,(R Z2376 u112 112),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,(R u94 Z1528 94),Z2643,Z3577⟩,⟨(R u26 Z869 26),(R u101 (R u65 Z1703 65) 101),Z2806,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3979,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z418 65),Z4077,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u26 Z1242 26) 57),(R u48 (R u44 Z2436 44) 48),Z3352⟩,⟨(R Z678 u30 30),Z1556,(R u37 Z2703 37),Z3649⟩,⟨Z909,(R u100 Z1799 100),Z2855,(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4000,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u7 Z1139 7),(R Z2220 u108 108),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z481,Z4100,Z481,Z481⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3430⟩,⟨(R u71 Z746 71),Z1586,Z2764,Z3774⟩,⟨Z944,(R u37 Z1879 37),Z2893,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3944 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z996 u28 28) u52 52),Z1931,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z327 71),(R Z4041 u42 42),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1194,(R u48 Z2343 48),Z3257⟩,⟨⟨Z575,(R Z4136 u42 42),Z575,Z575⟩,Z1437,Z2594,Z3534⟩,⟨(R u1 Z821 1),(R u94 Z1634 94),Z2794,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z368 71),Z4061,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,(R Z2381 u112 112),Z3319⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,(R u94 Z1535 94),Z2674,Z3610⟩,⟨(R u26 Z878 26),(R u100 Z1749 100),Z2824,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3984,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1097 u30 30),Z2150,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z428 65),Z4084,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1251 57),(R u48 (R u44 Z2448 44) 48),Z3382⟩,⟨Z705,Z1560,(R u101 Z2732 101),Z3668⟩,⟨(R Z916 u90 90),(R u100 Z1848 100),Z2863,Z3900⟩⟩,⟨⟨⟨Z261,Z4004,Z261,Z261⟩,(R u7 Z1148 7),(R u37 Z2278 37),(R u94 Z3194 94)⟩,⟨⟨Z493,(R Z4115 u42 42),Z493,Z493⟩,(R Z1364 u28 28),Z2548,Z3456⟩,⟨Z754,Z1591,Z2768,Z3780⟩,⟨Z950,(R u101 Z1889 101),Z2906,(R Z3923 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3949 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1005,(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z332 71),Z4046,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,(R Z2354 u42 42),Z3261⟩,⟨⟨Z593,(R Z4142 u43 43),Z593,Z593⟩,Z1447,(R Z2618 u52 52),Z3564⟩,⟨(R u65 Z845 65),(R u94 Z1646 94),Z2798,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1056,(R u100 Z2049 100),(R u121 Z3041 121)⟩,⟨⟨Z387,Z4066,Z387,Z387⟩,Z1227,(R Z2408 u43 43),Z3325⟩,⟨(R Z651 u69 69),(R u94 Z1542 94),Z2680,Z3615⟩,⟨(R u26 Z884 26),(R u100 Z1753 100),Z2834,Z3879⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,(R u94 Z1107 94),(R (R Z2166 u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u26 Z446 26),(R Z4088 u43 43),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u121 Z1277 121),Z2488,Z3388⟩,⟨(R u7 Z719 7),Z1568,Z2748,Z3745⟩,⟨Z922,(R (R u100 Z1865 100) u108 108),(R (R Z2881 u52 52) u64 64),Z3906⟩⟩,⟨⟨⟨Z287,(R Z4009 u43 43),Z287,Z287⟩,(R u71 Z1167 71),(R u37 Z2291 37),Z3211⟩,⟨⟨Z523,Z4121,Z523,Z523⟩,Z1381,(R (R Z2565 u52 52) u58 58),Z3500⟩,⟨Z772,Z1597,Z2773,Z3789⟩,⟨Z958,(R u101 Z1895 101),Z2910,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3954 u12 12),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,Z1958,Z2999⟩,⟨⟨(R u7 Z339 7),Z4051,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1205,Z2372,Z3294⟩,⟨⟨(R Z597 u108 108),Z4153,(R Z597 u108 108),(R Z597 u108 108)⟩,(R Z1472 u30 30),Z2637,Z3570⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1677 1) 37),Z2802,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1067,(R (R Z2086 u42 42) u43 43),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z396 1),(R Z4071 u43 43),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1231,Z2427,Z3335⟩,⟨Z657,(R u94 (R Z1552 u90 90) 94),(R u100 Z2689 100),Z3632⟩,⟨Z897,Z1758,Z2843,Z3883⟩⟩,⟨⟨⟨Z181,Z3994,Z181,Z181⟩,Z1129,Z2214,Z3158⟩,⟨⟨Z470,Z4094,Z470,Z470⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2511,Z3420⟩,⟨(R u71 Z739 71),Z1580,Z2757,Z3759⟩,⟨Z935,(R (R u100 Z1869 100) u108 108),Z2888,Z3910⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4015,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1174 71),(R u101 Z2311 101),(R Z3234 u64 64)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1389,Z2574,Z3509⟩,⟨Z790,Z1605,Z2783,Z3816⟩,⟨Z967,(R u101 Z1901 101),(R u57 Z2922 57),Z3935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
