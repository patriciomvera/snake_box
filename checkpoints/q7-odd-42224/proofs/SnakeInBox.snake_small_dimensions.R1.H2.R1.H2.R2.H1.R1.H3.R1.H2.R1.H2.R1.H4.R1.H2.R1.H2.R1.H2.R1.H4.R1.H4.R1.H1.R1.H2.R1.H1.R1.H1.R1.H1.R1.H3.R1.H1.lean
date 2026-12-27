import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2375672 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (lf 6644129827) (lf 12027664488512300269574) (lf 68727060930637)) (node (node (lf 1695903) (lf 100067101294636) (lf 1695903) (lf 1695903)) (lf 89464347826477860678582280) (lf 5839151123) (lf 1007699)) (node (lf 117108525670533) (lf 62125695688749) (lf 1810525) (lf 3326211)) (node (lf 85837127663781805736280084) (lf 104466155389082) (lf 1013431976714764448) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 1925325) (lf 132507057823917)) (node (node (lf 10805715081) (lf 15033958496) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 120960776315076) (lf 2089191)) (node (lf 87421443301523) (lf 106114751766673) (lf 105180088500219139439820828) (lf 3490065)) (node (lf 6375612447) (lf 11658617006051033448476) (lf 107598678076773038304280612) (lf 3375433))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 125906229502117) (lf 15906480325) (lf 132507192058031)) (node (node (lf 84672462880915) (lf 125358553464916) (lf 84672462880915) (lf 84672462880915)) (lf 90673421238057828838834188) (lf 6510288983) (lf 70926889492573)) (node (lf 88520954912905) (lf 1482805) (lf 139103053652125) (lf 3490077)) (node (lf 14966841503) (lf 140200686117039) (lf 1071984270166769830) (lf 3375445))) (node (node (node (lf 24740957888517) (lf 2031623) (lf 24740957888517) (lf 24740957888517)) (lf 127005338427555) (lf 7583965261) (lf 132507192107185)) (node (node (lf 46732801187861) (lf 16913465468) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 1117015867454570708) (lf 14093889002893577404478)) (node (lf 102815008792731) (lf 34638307581975) (lf 9371950412022486253726) (lf 3309867)) (node (lf 88521223381137) (lf 1614019) (lf 7315742763) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (lf 93469629776035) (lf 4765294601) (lf 68726792429613)) (node (node (lf 3288473613) (lf 125356405981236) (lf 3288473613) (lf 3288473613)) (lf 792726454291169416) (lf 51132995624981) (lf 679987)) (node (lf 7822122132367603810436) (lf 62125695672337) (lf 68725718605909) (lf 3482023)) (node (lf 121506840682651) (lf 12550750362) (lf 7181475939) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (lf 99517145063587) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 14027071633) (lf 14362894422) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 990910679573102740) (lf 1892535)) (node (lf 118209782161559) (lf 132504104607913) (lf 139103053766869) (lf 3375385)) (node (lf 6375596055) (lf 69823216705591) (lf 107598678076773038304034852) (lf 3490121))) (node (node (node (lf 2751537157) (lf 3506559) (lf 2751537157) (lf 2751537157)) (lf 8412526040113757855906) (lf 15906480269) (lf 9372026984762365821102)) (node (node (lf 46730922074131) (lf 123159664394326) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125925) (lf 53332287332377) (lf 114852675792889672658288700)) (node (lf 972861642219094152) (lf 93091568025198314593337364) (lf 9298154428528259072156) (lf 3178785)) (node (lf 53328528793625) (lf 140200551866527) (lf 7047258153) (lf 3490133))) (node (node (node (lf 95117487743109) (lf 100065759117336) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 6510223377) (lf 132506789224625)) (node (lf 99516071190675) (lf 11879702695) (lf 1117015867454554264) (lf 140203706269886)) (node (lf 120409073885339) (lf 11437260579666835849238) (lf 106390194929471084095537232) (lf 3440941)) (node (lf 123705863938193) (lf 6778626117) (lf 15906726059) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 55528088969251) (lf 12101532535098593296452) (lf 132507057873125)) (node (node (lf 3288604689) (lf 12214362166) (lf 3288604689) (lf 3288604689)) (lf 1044931881915957384) (lf 102762089264516544363790356) (lf 8389566517)) (node (lf 1237015) (lf 97318524526761) (lf 53332555767837) (lf 3178765)) (node (lf 720662262378037388) (lf 68723570860085) (lf 57731139264581) (lf 3195197))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 125906229436579) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 1543675923) (lf 2031811) (lf 1543675923) (lf 1543675923)) (lf 129205167055019) (lf 12617996333166656897046) (lf 8389615723)) (node (lf 13745439023113) (lf 3691421747) (lf 139103322218709) (lf 3490073)) (node (lf 10805829783) (lf 69823216672799) (lf 129757943210148) (lf 3260747))) (node (node (node (lf 2751668233) (lf 12214255623) (lf 2751668233) (lf 2751668233)) (lf 1368103) (lf 778319) (lf 62129856946225)) (node (node (lf 15944596496389) (lf 16644833376) (lf 15944596496389) (lf 15944596496389)) (lf 1062946280693907620) (lf 136903762043093) (lf 16980476124)) (node (lf 17044376608787) (lf 1482916) (lf 69825498701855) (lf 3309863)) (node (lf 53328528744465) (lf 12953567392) (lf 132506789404841) (lf 3424599))) (node (node (node (lf 918820095555379332) (lf 16644243480) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786663433) (lf 132506252353681) (lf 1085498367919390896)) (node (lf 117110136283283) (lf 12819226795) (lf 6241869851) (lf 70926889525345)) (node (lf 120409073868947) (lf 31339772813337) (lf 123710025212121) (lf 3309873)) (node (lf 123708011454617) (lf 55531042086981) (lf 68727060930667) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 55528357437477) (lf 876635) (lf 130307900350637)) (node (node (lf 9731940489) (lf 12482797626) (lf 9731940489) (lf 9731940489)) (lf 58827026571307) (lf 102762974726248130400518164) (lf 2089209)) (node (lf 47832447000599) (lf 132503030849705) (lf 68725718556749) (lf 3260687)) (node (lf 990878240020267148) (lf 33538661785629) (lf 59930430971973) (lf 3547567))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (lf 99517145063557) (lf 14027432133) (lf 69826572574827)) (node (node (lf 82814444134824463330082835) (lf 1884367) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 1777753) (lf 8523833435)) (node (lf 84628054252200188107210772) (lf 3959873587) (lf 139103322218653) (lf 3277083)) (node (lf 12819095707) (lf 140200686117051) (lf 1062977070777794724) (lf 3457357))) (node (node (node (lf 756683911430455428) (lf 14228185172) (lf 756683911430455428) (lf 756683911430455428)) (lf 10846928735012479320070) (lf 1827023) (lf 111225898279995991730552880)) (node (node (lf 46730922074117) (lf 2031846) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 136904298930389) (lf 16980476124)) (node (lf 50031738724379) (lf 12148048020) (lf 123710025195735) (lf 3424553)) (node (lf 106113677910173) (lf 565315) (lf 136905372803241) (lf 3359067))) (node (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 57728186064937) (lf 5839167571) (lf 958563)) (node (lf 99516071190661) (lf 16040583343) (lf 14967087323) (lf 3252619)) (node (lf 18143888236565) (lf 94905178124558541550665770) (lf 123709890896033) (lf 3473717)) (node (lf 2617548835) (lf 125908377182341) (lf 68726792478765) (lf 3342691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 963883583311200390) (lf 68727060930605)) (node (node (lf 927837191354318982) (lf 15436447788) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826477860678565896) (lf 6107586579) (lf 1007667)) (node (lf 117110136348821) (lf 62125695688745) (lf 53332555817045) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 12752216234) (lf 1013431976714698912) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 1794243) (lf 139104396091597)) (node (node (lf 11879456905) (lf 1884352) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 120960776315028) (lf 2089175)) (node (lf 118207768879251) (lf 132504104607917) (lf 123709890978005) (lf 3358995)) (node (lf 2080595991) (lf 1564735) (lf 107598382910851810972958756) (lf 3408201))) (node (node (node (lf 22541129293829) (lf 3383707) (lf 22541129293829) (lf 22541129293829)) (lf 125905692565637) (lf 13758931085) (lf 140203907735727)) (node (node (lf 1220629) (lf 15436775508) (lf 1220629) (lf 1220629)) (lf 90673421238059478307602444) (lf 53332287348761) (lf 68726792364093)) (node (lf 119307280490633) (lf 33538661720085) (lf 9298167940976811344076) (lf 3522845)) (node (lf 1318945) (lf 140200686117023) (lf 1908841) (lf 3391829))) (node (node (node (lf 42333143932933) (lf 2031751) (lf 42333143932933) (lf 42333143932933)) (lf 6715398561535624495238) (lf 62128917192781) (lf 132507191877809)) (node (node (lf 46732801122309) (lf 17047683198) (lf 46732801122309) (lf 46732801122309)) (lf 4228243495) (lf 1008925627905638552) (lf 14093889002893577273406)) (node (lf 120407194837147) (lf 11437260579666835947558) (lf 1843297) (lf 3326251)) (node (lf 106113677893785) (lf 1630403) (lf 7449960491) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 7047094341) (lf 59930162339885)) (node (node (lf 2214731785) (lf 15436513332) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957412) (lf 46734814781461) (lf 13651140117477859147826)) (node (lf 7822230220957885309074) (lf 62125695639569) (lf 68725718605853) (lf 3514795)) (node (lf 86322065875085) (lf 104466155389082) (lf 6778806307) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 125905424130211) (lf 6241755205) (lf 139104127590573)) (node (node (lf 14027202705) (lf 1884227) (lf 14027202705) (lf 14027202705)) (lf 129204227498147) (lf 1761367) (lf 1761463)) (node (lf 7896026205551422750854) (lf 132503030800529) (lf 121510733455517) (lf 3408153)) (node (lf 6375858207) (lf 69823216705583) (lf 130307766132933) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 29139004465171) (lf 15436791894) (lf 29139004465171) (lf 29139004465171)) (lf 130303739125901) (lf 5973385241) (lf 114852675792889672121417788)) (node (lf 972865490711134344) (lf 93091568007182266614972436) (lf 1826911) (lf 3277089)) (node (lf 18143888220177) (lf 9371806279240076607646) (lf 7584161833) (lf 3539285))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 7583965201) (lf 1085498367919587536)) (node (lf 117108257235091) (lf 12819243183) (lf 1794139) (lf 70927023841393)) (node (lf 102815008776339) (lf 11437260579116744491030) (lf 106390194929471084095537184) (lf 3457325)) (node (lf 123708011454621) (lf 6778691653) (lf 130857723322538) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (lf 29140078338083) (lf 12101532535097922191368) (lf 139104396091627)) (node (node (lf 5436088337) (lf 13087719478) (lf 5436088337) (lf 5436088337)) (lf 1044931881915941000) (lf 102762974726248130400632852) (lf 7852564565)) (node (lf 17044108140563) (lf 106114751783085) (lf 68725987057741) (lf 3162383)) (node (lf 8117288054694580748428) (lf 33539064438813) (lf 59930162520133) (lf 3244349))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (lf 99517413531813) (lf 6241755149) (lf 9298240007368015970476)) (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 129205167022243) (lf 12617969311018801217558) (lf 8389615707)) (node (lf 31337759301653) (lf 3959857203) (lf 123709890928797) (lf 3522841)) (node (lf 12819112095) (lf 106115691405495) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 92919001325701) (lf 12214919222) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 909391) (lf 70926084202545)) (node (node (lf 29139004497941) (lf 15436906596) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693907596) (lf 119311441764505) (lf 2072812)) (node (lf 32437673631771) (lf 1482900) (lf 69825364451415) (lf 3326247)) (node (lf 10625473221738958618640) (lf 106115624206496) (lf 136905372803301) (lf 3473751))) (node (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727649128487) (lf 1080987069898670284) (lf 1085498367650955440)) (node (lf 86321931657349) (lf 16040452267) (lf 6376087635) (lf 3162371)) (node (lf 981871590655615122) (lf 31339772715033) (lf 123710025212065) (lf 3375413)) (node (lf 123708011454609) (lf 55531042021381) (lf 62129722712109) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 10805715085) (lf 15436562490) (lf 10805715085) (lf 10805715085)) (lf 32438613270563) (lf 121510599237829) (lf 2040039)) (node (lf 47832446984211) (lf 132504104607919) (lf 51132995575837) (lf 3293455)) (node (lf 990879889489035404) (lf 68723570810925) (lf 57731139018789) (lf 3211591))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (lf 125906229469349) (lf 14832771277) (lf 69826572574767)) (node (node (lf 10134659219) (lf 2031695) (lf 10134659219) (lf 10134659219)) (lf 59926672416811) (lf 53332287348821) (lf 8523833403)) (node (lf 84628054252196339615170568) (lf 3691405347) (lf 139103053717709) (lf 3293467)) (node (lf 14966579355) (lf 106115691372719) (lf 16040927463) (lf 3227987))) (node (node (node (lf 756688309476966532) (lf 14362402902) (lf 756688309476966532) (lf 756688309476966532)) (lf 96218610196643) (lf 1958095) (lf 111225898279994892218925104)) (node (node (lf 46732801155093) (lf 16913318012) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 123709622493337) (lf 2089087)) (node (lf 10404368998033204142098) (lf 1499191) (lf 123710025195679) (lf 3457321)) (node (lf 106113677910169) (lf 581699) (lf 1080992019110461608) (lf 3391835))) (node (node (node (lf 1433745) (lf 117659019165736) (lf 1433745) (lf 1433745)) (lf 89462576903014139050622984) (lf 6107603027) (lf 958547)) (node (lf 117108257235077) (lf 8781505959783715651750) (lf 14832853147) (lf 3260675)) (node (lf 15944730714125) (lf 94905178124558541550665754) (lf 123709622460577) (lf 3506485)) (node (lf 2885984291) (lf 954875284410613892) (lf 68727060930661) (lf 3375461))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 1035941177349128326) (lf 62129722466349)) (node (node (lf 1187857) (lf 16644407340) (lf 1187857) (lf 1187857)) (lf 92919941079177) (lf 102157552558725185994768402) (lf 811091)) (node (lf 117110136283269) (lf 26941055115281) (lf 68725987057755) (lf 3449251)) (node (lf 88521223397525) (lf 12752216218) (lf 1013431976446263456) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (lf 55528894275589) (lf 1925315) (lf 139104396091565)) (node (node (lf 14026940553) (lf 2031808) (lf 14026940553) (lf 14026940553)) (lf 102816082665643) (lf 118761551593620) (lf 2089143)) (node (lf 100615985504407) (lf 132503030833297) (lf 139103322218715) (lf 3178773)) (node (lf 6375596059) (lf 34638576148527) (lf 107598678058756990325784612) (lf 3424585))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436549) (lf 15906611405) (lf 131407411994799)) (node (node (lf 15944596496403) (lf 131955623329876) (lf 15944596496403) (lf 15944596496403)) (lf 97318390292645) (lf 5973401625) (lf 114852675792889672658419804)) (node (lf 720660063086346376) (lf 93089501971846011145191444) (lf 8265136760400524181660) (lf 3359007)) (node (lf 18144022470681) (lf 105015911309487) (lf 7584161893) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (lf 8486285992611741450374) (lf 53331750395921) (lf 132507057856689)) (node (lf 83418980732527781374738436) (lf 7449468967) (lf 1117012018962530456) (lf 14093889002892771967038)) (node (lf 102814874558611) (lf 11437260579666835947542) (lf 53332690051105) (lf 3375405)) (node (lf 123705863938201) (lf 1613893) (lf 7181459499) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 7047159877) (lf 68726792233005)) (node (node (lf 3288473609) (lf 16644472884) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 51132995510293) (lf 8389566565)) (node (lf 7822230218758660702340) (lf 11215841098488869093392) (lf 53332555767885) (lf 3522821)) (node (lf 121506572230805) (lf 33539064504365) (lf 13060772240729089523746) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 99517413499043) (lf 7315497029) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 1884355) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167038635) (lf 52232641470487) (lf 16712007896)) (node (lf 1253401) (lf 132504104607889) (lf 139103053766813) (lf 3424537)) (node (lf 86441664369572614550798358) (lf 69823216705567) (lf 130307497435301) (lf 3195211))) (node (node (node (lf 1677860873) (lf 10201653272) (lf 1677860873) (lf 1677860873)) (lf 8412526040113556504708) (lf 663631) (lf 1974385)) (node (node (lf 46731190509587) (lf 16644751446) (lf 46731190509587) (lf 46731190509587)) (lf 97318390243469) (lf 6510288921) (lf 114852565098911132447113276)) (node (lf 972865490711117960) (lf 93091568025196665124454420) (lf 69825498701915) (lf 3211559)) (node (lf 53328528777241) (lf 106115624206496) (lf 132506789404901) (lf 3359063))) (node (node (node (lf 95118293049477) (lf 13087473688) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 62128917192721) (lf 1085498367919587504)) (node (lf 99516339626131) (lf 16040468655) (lf 6376104027) (lf 70927023841377)) (node (lf 120407194820755) (lf 104465886920854) (lf 106390194929471083827036192) (lf 3522861)) (node (lf 106113677861009) (lf 5704818693) (lf 1941613) (lf 3440993)))) (node (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 12101532535098593296392) (lf 132507057873069)) (node (node (lf 5436219409) (lf 15436529718) (lf 5436219409) (lf 5436219409)) (lf 1400875) (lf 102762974708232082422267924) (lf 7852564533)) (node (lf 30238247673875) (lf 132503030849709) (lf 53332555702301) (lf 3211535)) (node (lf 990879889489084564) (lf 68723570860077) (lf 59930162520101) (lf 3277117))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 95119098552453) (lf 7315496973) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 14228774996) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 12617996333166656798742) (lf 8389615675)) (node (lf 31338296188951) (lf 3557187619) (lf 139103322218701) (lf 3195163)) (node (lf 14966595743) (lf 106115691405487) (lf 127558718357668) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 1597575) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 1712335) (lf 111225898279995991999184976)) (node (node (lf 46731190542357) (lf 16644866148) (lf 46731190542357) (lf 46731190542357)) (lf 1062946280693858444) (lf 123709622509721) (lf 2072796)) (node (lf 32437539397651) (lf 12148048020) (lf 69825364418591) (lf 3375401)) (node (lf 10625756950164884652048) (lf 106115624206496) (lf 132506789388457) (lf 3490135))) (node (node (node (lf 918828892453707908) (lf 15436316700) (lf 918828892453707908) (lf 918828892453707908)) (lf 57728185999399) (lf 1008921229322190992) (lf 1085497268139327664)) (node (lf 99516339658901) (lf 12819226791) (lf 6376087579) (lf 3195139)) (node (lf 981886983952621714) (lf 31339638497305) (lf 123710025179345) (lf 3391797)) (node (lf 8264866511433774596240) (lf 125908377247941) (lf 68726792478821) (lf 3228003)))) (node (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 1679555) (lf 139104396091621)) (node (node (lf 11879456909) (lf 16644522042) (lf 11879456909) (lf 11879456909)) (lf 58826892337187) (lf 119311307415701) (lf 2040023)) (node (lf 47832447049751) (lf 106114751766697) (lf 68725718556701) (lf 3326223)) (node (lf 2214846487) (lf 68723570810909) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (lf 125905424130181) (lf 15906513101) (lf 13503521126143666798638)) (node (node (lf 10403094675) (lf 2031823) (lf 10403094675) (lf 10403094675)) (lf 90671650296583557193433100) (lf 5973401685) (lf 8255135803)) (node (lf 84628054252200188107210760) (lf 3691405331) (lf 121510330736797) (lf 3326235)) (node (lf 12819095703) (lf 106115691372703) (lf 131407277777063) (lf 3277139))) (node (node (node (lf 1155085) (lf 1884167) (lf 1155085) (lf 1155085)) (lf 127004935774371) (lf 1712209) (lf 132507192107241)) (node (node (lf 29139004465157) (lf 17047535742) (lf 29139004465157) (lf 29139004465157)) (lf 7449485359) (lf 136903762026649) (lf 70927023595583)) (node (lf 10404369013426501156891) (lf 34638441930775) (lf 123710025162911) (lf 3506473)) (node (lf 123705863954585) (lf 680003) (lf 1117024664621449384) (lf 3490139))) (node (node (node (lf 1302663) (lf 15436415016) (lf 1302663) (lf 1302663)) (lf 89464347826477860678582308) (lf 5704933395) (lf 958515)) (node (lf 117110136316053) (lf 1450033) (lf 14967070875) (lf 3285391)) (node (lf 51129505521685) (lf 94905178124557991190806554) (lf 1013431976714764496) (lf 3522869)) (node (lf 2886000675) (lf 1026932878448541828) (lf 62129722662989) (lf 3391845))))) (node (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 5436399685) (lf 68726792429645)) (node (node (lf 1140957193) (lf 116560312827956) (lf 1140957193) (lf 1140957193)) (lf 128104984289417) (lf 1744981) (lf 811059)) (node (lf 6641530511650192507012) (lf 62125695672361) (lf 53332555816989) (lf 3457285)) (node (lf 88521223397517) (lf 104466155389082) (lf 1013430876934635680) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (lf 95119098552483) (lf 1925339) (lf 132507057627309)) (node (node (lf 11879587985) (lf 14228676692) (lf 11879587985) (lf 11879587985)) (lf 129204361732267) (lf 120960574849172) (lf 1892567)) (node (lf 118208171548823) (lf 106114751733905) (lf 123709890977949) (lf 3211543)) (node (lf 4228112407) (lf 34638576148511) (lf 107598678076771388835266596) (lf 3457353))) (node (node (node (lf 1677795333) (lf 3441023) (lf 1677795333) (lf 1677795333)) (lf 6641602578041397330052) (lf 14832738445) (lf 9372026984762366017742)) (node (node (lf 29138736029715) (lf 16644735060) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292621) (lf 6510288981) (lf 114852675792889672658419772)) (node (lf 972865490711134356) (lf 93091568025198314593337380) (lf 9298167940976811278492) (lf 3522847)) (node (lf 53328528793629) (lf 140200551866543) (lf 62129454227497) (lf 3473749))) (node (node (node (lf 9887797112474236461060) (lf 94568200896536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8486322024707295297670) (lf 7584096337) (lf 132507057660081)) (node (lf 86321931657363) (lf 7449600047) (lf 1117015867454570648) (lf 14093884496544365527102)) (node (lf 120407060603027) (lf 11437233557518980268054) (lf 53332689952801) (lf 3391789)) (node (lf 106113677893777) (lf 5704884293) (lf 16040960235) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (lf 29139809902627) (lf 7046995977) (lf 110016382146554406048989228)) (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 1044928033423917192) (lf 102762974726248130400632900) (lf 8389566549)) (node (lf 7822230220957885309060) (lf 11216124826914795126800) (lf 68725987057749) (lf 3547567)) (node (lf 121506572230797) (lf 33539064504349) (lf 1876069) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 125905692565667) (lf 5167947789) (lf 139104127393965)) (node (node (lf 1204243) (lf 2031683) (lf 1204243) (lf 1204243)) (lf 102816082649251) (lf 12617996333166656897094) (lf 8523849851)) (node (lf 18143619768341) (lf 8855234388183685070992) (lf 123709890928845) (lf 3473689)) (node (lf 10805829787) (lf 69823216672815) (lf 129757943210180) (lf 3244363))) (node (node (node (lf 2751602697) (lf 11274616839) (lf 2751602697) (lf 2751602697)) (lf 8412526040113757855876) (lf 647239) (lf 62129856946257)) (node (node (lf 46732801122323) (lf 15436873824) (lf 46732801122323) (lf 46732801122323)) (lf 792728653582860428) (lf 123709622509781) (lf 114852675792886373586534460)) (node (lf 1269787) (lf 93091568025198314593222676) (lf 69825498701911) (lf 3227943)) (node (lf 53328528777233) (lf 12953567408) (lf 128108608659625) (lf 3408215))) (node (node (node (lf 112711552966797) (lf 15436283928) (lf 112711552966797) (lf 112711552966797)) (lf 57727112241189) (lf 132506252353741) (lf 8892402629997261095088)) (node (lf 117108525670547) (lf 11745452199) (lf 6241869907) (lf 70927023743073)) (node (lf 120409073901723) (lf 31339772813353) (lf 106390194929469984315408416) (lf 3178801)) (node (lf 123705863905425) (lf 6778560517) (lf 62129722712165) (lf 3490145)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 12101532535098593280008) (lf 139104127639781)) (node (node (lf 82209907429036952849055752) (lf 16644489270) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 32438747504683) (lf 102762974726246480931749908) (lf 7852433461)) (node (lf 30238650343447) (lf 106114751783081) (lf 68725987057693) (lf 3244303)) (node (lf 990879889489084556) (lf 68723570860061) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 125905692598437) (lf 100344827939109294114897932) (lf 1957999)) (node (node (lf 5570224147) (lf 1884239) (lf 5570224147) (lf 5570224147)) (lf 1053944579064430763) (lf 999917878962077846) (lf 8523833451)) (node (lf 31338296188949) (lf 3557187603) (lf 123709890863261) (lf 3244315)) (node (lf 10671579287) (lf 106115691405471) (lf 129757741613220) (lf 3440973))) (node (node (node (lf 684626317392527492) (lf 1695879) (lf 684626317392527492) (lf 684626317392527492)) (lf 10846892702916925472774) (lf 1695943) (lf 111225898279995991999184944)) (node (node (lf 29138736029701) (lf 16108011632) (lf 29138736029701) (lf 29138736029701)) (lf 1433647) (lf 136903762043033) (lf 16980476124)) (node (lf 50029725442067) (lf 12148048020) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 88521357631641) (lf 12953452704) (lf 136904835899561) (lf 3539287))) (node (node (node (lf 9961593105864873607174) (lf 16644276252) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 57727112241161) (lf 1080978823360118928) (lf 1007733)) (node (lf 117108525703317) (lf 16040452263) (lf 104576584825608357357961242) (lf 3227907)) (node (lf 1286173) (lf 34638576050203) (lf 123709890961617) (lf 3424565)) (node (lf 1335331) (lf 125907840311429) (lf 59930565189677) (lf 3260771)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539313) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528088969221) (lf 1794253) (lf 132507057823949)) (node (node (lf 14026940557) (lf 138550948364346) (lf 14026940557) (lf 14026940557)) (lf 58827831877675) (lf 121510330671253) (lf 2039991)) (node (lf 84023517438318590189256710) (lf 132503030833321) (lf 68725718491165) (lf 3440913)) (node (lf 4228128799) (lf 68723570745373) (lf 107598678076773038304280644) (lf 3342663))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (lf 99517413499013) (lf 14832738501) (lf 132507192090855)) (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 90673421238059478307651620) (lf 48934106603545) (lf 2072701)) (node (lf 84628054252200188107194376) (lf 3959840803) (lf 139103053717661) (lf 3375389)) (node (lf 14966579351) (lf 140200686117047) (lf 16040911015) (lf 3342675))) (node (node (node (lf 24740957921293) (lf 1884295) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 6510223437) (lf 132507192107217)) (node (node (lf 46731190509573) (lf 16644964464) (lf 46731190509573) (lf 46731190509573)) (lf 3154468903) (lf 136904298930329) (lf 14093889002893577404510)) (node (lf 87421711769747) (lf 30239992635415) (lf 9371954918370892693662) (lf 3522857)) (node (lf 123708011454623) (lf 811075) (lf 1925227) (lf 3277149))) (node (node (node (lf 1433759) (lf 16644374568) (lf 1433759) (lf 1433759)) (lf 89464347826474012186542088) (lf 6107619411) (lf 1007715)) (node (lf 99516339626117) (lf 26941189365801) (lf 122060556427418) (lf 3293443)) (node (lf 51129505521677) (lf 105015911211163) (lf 8302034753247350751392) (lf 3359031)) (node (lf 6644097059) (lf 1630279) (lf 62129722662957) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p2375672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ce0b9838494e315542a9894a8e93297424744af8e9201da203c569080e12ba3a4c713105e1d22537c07b00f20f2a525c691073a03845254a6d8d5e1b22535c111028d1c66406871894d311142a14a6789f60e12532c1f307ad298e35786e294c30ee41e94a5f83860f4a2a4c1770a911d6e1a5875b04f92976342848b0b4916ce11b85b294b711e424947778d5e1dda52cc1bd0105295e1de83bb0105295650a8705068d294e198891892e30c9c4b84a5180aa02b2527c681091d293623c84b294971ddc1a449ab86520f523bbc77713561b22524c22705520b3a523c2a9041129160b2819494870ccc1c8834c94831abc37686e283c301ac0f0819a947f0b6432b4a3d823204ea51dc1150275259e2b587d192ce1f4251cc6230da128de18e83ce946b0284010814100ad28ce011835894630d24517c923092528b62ec86ac94571ad4514c5170d911ed63da841a8e8319f43a04a27843a171c1414a25827e1dd41a44a238bda1b5a4e8c69713a128861988366943f14a427f4a1d88d2105250dca1113421b2250cc3911305285e3f6856e942b1a3434186870d9a284e40085a094231a3c2878492941f1a042494a0d866226f2505c117022a23f2504c21d140f0cc41a5490587222412502c34b12e71a24249475b92e61d6a501c68f0d9a28064d0849293ff1b1c49f865a93fb04641b249fb876e0e060b083808edf0c841898082861b0c343b7807693f320042cf4981839a15ba400c9811001279626689e493ab13344ea47338d1a17ec363472d905a1cb2387c70f0e651c5638a807693ef0ccc10e8375068a27d63ba813e93e710e433a49f187460f524f7c10306a505d60dd81748e131c243ad4759905a1d624f6c23b06a127ae120835693d317342d849e781aa27524f2c4670add1ebe3d7841a92531d6c40d872e8f8724a43e149e38aca04e24f0c3eb0b8a16a24e6c0bf1399277e07089dd8a2227624edc5a50d0a12524ecc4c713b125961f5896493b30fac24849d5839a27524ebc4cb13ab014409f49d38b9e16c24e8c0db0929273e19486748fbf18bc36c47b18fbe1bf620d86fd0f6127360db81748e631fc439847058eee1de43828709107220044e5c6cd0cfe16824e4c38d066624624dbc5cf136d271e4dc823d051e16c42da8441004a0fea4e2c5cb08ce10524cbc6b50dd60ea44cb86c69387173c14549c1806600d41b349bf8b4219fc36349858d1a26123e6c8430f99093e1d9838484930924004824e937b1a441cd83468e4b02f427d81728de7029c04140e580060394379882f0e4926ee1fa84a0937308f41fc85b4924b24943c449b7845616c2420c84110861dca4dac0fb094926ce196831b010526c6236865a935f1abc36349ad920e1b1a4d5c82d107126a623c84b0934f1aec1bc49a58d061b8a4d1c8f9068d2286446821d11a907960f181e511410bb617b82ed0521268641c87c5905a1f124cdc31d1335267e1d48364933b03f41ab47418d061b221e2c2a507891c2e3d6841a878b0f141c143c98e161d021e3c3c70792020a4cdc22705111c0e38187b492f30ed44bc49998a9e1b8a4c6c1af070a0e240d9898c85470af416185e10545265e3718937106526561e083c30105264e148820305252646378850f0add263e491849486330c6414848c192460d32444c88d0d2e231a443c8c1110e1a4c444498d85e2020a4c5c22d06a12626220843f0da1261e26f86ac91831a5434b88c0930b1abc30486c693071ad43644981903620ea4bfc31d04660a4a4bec25b051125ee0f884df0295112616782d1089201c24bcc3b7010525de400881b0f8d25d617581b3010525ce38487788e871c3c3a1476b90361daa4b8c317010525be32d85a9102a1ff641b87fc849b0a4c1488203049925b6114835092d70ee41c2489f873e0e4c44f49698c4a1b4a4b3c7050fd9259623c849492c70e7428e86cc8e4f1c9c39ac8310e691d9e41b876692c315bc4a0c9410f85257e074835292bb18ac36948a7914e005a3ffc82d0ffd256e11d835892b307c42c34957865219b24aac5d70d59254e49b87e892a306ec0b9494f81fa0d4a4a6c3a90dc51dfe3bf88430e51252e03b841b0e2a20c43d6494989b2251e29984a2928b14fc36a47ef8fe21fba4a1c56b106b20d44a0c8370fd524fe4818814927b24dc409493b81e20d4a3c3c70f0f0d24e62eb85b0926f210c42049358a9e15aa499c8470f0720b43c14931908e24be41687d0925b06e427f492b8c420c9416a809f0ce91df6387877c8eeb1dd4494c8370e55249e2f686c6924b210c41949238f921dea490c0eb0945247e28e86c890432084345491d8a021b123cfc79f0e3b01dc381871c9237145c2b54919842e0d1a48bc39b122b088c1a34913840e099a488c1df03e6020a487c5ed0d99243631082410b610cae19580550521242e10e834692130ccc3668349120f23bc41c47c98e161f22482c3330691240e41b88349203210c3bf424b800e004412548ff83060604030815502a623f600180770dea20c438a46f980061bde37c86f691f7168447cc77911ef206c40048f586620d22479c8370f8523c6001841b0dee20ac3d748ef8e0a1dda476c6b50d8d23ae238832b0ce523a641b87748edf1c4c417876e91cf08cc1a8449986fe0b4a212c425002d1246248867b09312396258868906c9) (ReplayFast.packedGroup 6 0x15ba547c65b151e11b438a4891958a0ce44484ad388c614342b44ad1892610ac24a4acf8dea1d32566c47b06492b2e3f08474959311ec281854d09ed12be0cf81a10dc5075625781d4958f114c22886de958b0f741ef832495571aec2a88aaa958708442c5891706492a3e32d865708c62a3a560c6bb07562afe31d86e0957b2ac42d483f10e152aee11f8358957317f43d74ab7877a26ca55ac20b06a12ace004810c956317bc2c485a0955f11ec2818492955b18e42f7865695570eb43714aa9829e152c27f479780161e5a553c5a5100a200c3be87c906961a244e84aa58c3a1b42551c3d707a20ef43b74a99919e2a644654aa18ef21c241d24a9988f22a6254fc033006204ea4c6c0d50a22263439588f313b12a7610c85a095371f343944a99899203542888492952f1aec4cc4a958d3e21a2549c0cf01c623c24b7c3070bfe119c4b74a918a0614343da4a8f8c721c2a543c6d51487290c47049e3823211e426487730ef61f3439887c913c529d63d28816938b036c34b837306961dec3bc87310f521c241b984c9090601442e589d704fe27140e48255089d278e4cf89e3092529ae2e483eb13b529762e9866c94871a6c46d48438016210a458c54d0aa2252a241c04b03a204fa1d2c05111610dde1d383a50e3a1c1c19c82c3057e0194030837705360a7c3da86f913ce120c05c4a19808a09fa50bc47d022a02e2505c30500be0b0a458c5cb050522b623e849291531a6c45148a784aa18ec1b189330dc1224e07f80ed0fa921b634b80db0691216e2ff89128e5f1e9c397485981da0d4a42bc463129521562e48a868e4f178c001c0030ec20a8208fc0b502b61c9c08f482d839a1444264882d1319214e1d4833906e6163441883628f2f00543cb483184aa20c20dbc3a5036d213627a86f69087005400987d4906f0a5c47e483184a6279a3bfc13b0efe1632417c3ed092120b6233872d142d20ae183865a9053196c3ac88168f3f094c106827e889f113c3cf83da904f1a6c412c69d1195208e2da85b1103711041fd481980f20cba389c05f08d21c4a406c219050506de19c825506c502fe0db80bf007509961288a6b06cd04961d9836d079a0c4c3b7812504c90db618e83cc84cb0db43548383055209923fcca7500251fde0b283848feb0cc43ee8349096f23a43c04401896e1a9c2004335866a0cdc37c47d98fb20e121c0c31306420e0238fc54d0a9e1ed437e871f0e02162c19247f1824205ac060438192f20e0404147e5829a0514269803a8fbb0cc41b247db86620d8a3ecc17108451e5e009879681030f84253407d80fa020200bc84d002d1f5643187d88f3b214c3ea479790b2229a2b0c85b0f39115e42f87968853215c2144405807a15821f1c45707c5100622b840487b7113c1ed8400885321542144015802a10a2005c00b0851004e0098428802f21b400b47d99162005a3eac893002d1e7645480168f2f22b400b44238846005a20ec41d002d0f861f080168e031e5c38047638f2e1d8a3a9c7970ea51cf63cb873c88371f9420d40778fca01da001c7e500051cee3f2873a8e8f20343a346fb901a1bea2abc82b0aad121641584848e9f20ac3a7479990561e72385c8310e151bd641886f48f2320c43c8470d905e1c320d6c7990359007e3cc801e8ebf1e643af476d8f321db23dcc82d0f711e9641687a48f6f20dc3db4723906e1c8a3c5c8370f151d163f887448e271fc438947bf8fe21f523d4c7f10f511c6e40d871a8dff206c37f47bd903620623d3c81b0f4d13de42184f68e2f210c38b40b9908602e2345c8270d151eee414868a8f73209434547b790461a2a2abc7f50aad1ece3fc85568e8f1fdc2ab44f78fb213da3a2c7dd09ed1c8e3ed84f6890b1eec24247218f7e121238fc7bd090910de3db84368e371ee421b441b8f66106a0d6c74703591c5e3a281ac81731c8c05c40978e3e025a389c721012d01de38d80768e1b1c4c03b47078e2e01da00fc70d003d1bfe383801e80071bfc00146fb8df6000a380c701000523fe1c988fe880f130420349e78066282a4e3c00b138d276e34989da93c30c8453247ad88a61eb24c6c4c713cd1c163468704810302044c6499f897e2a3a48bc67b14b9244e34989e0920b1a3448b46498d22290a2d9c5cf0b65191e3488a188c7b1a44482458d8672267a12cc03504b1095e01a8256890b0f74242455787be163223bc4530c7911d62288556880300dc200411f8066047a1fdc3e107f5016601c805880af00e402b445588aa11da239c45508e904ae22a8472807700ec095456185de244a132c03d04c9098e01e826284cf00f413343fd87c20ff222dc45b0c8d157e22d864888b311642b0440388b2157a1f1c3e30805192e22d864a880b0f8c202405b8072016a51ac03914691c960c68724951f11e408c84b08e331c6403b4a4b8a3a292a546c337066a086c37c4a8b84be0bea37ac6f500052a263c5883710892a1e1f58412950b01544cd4a8390721b1a3c7c7990f1d2a061bd87730f13210c3c44975814e25d2410c6870b410c964218820862b0c9418a808294ff000c2c687010f2e1fe253ec2a9070529ee09080c094f3038c37bc15b00061bdc39b47ad883618f43d6883110110dfe1bf82ce8e07106c381876292e725cc1a44a77888a111c1694a0194021b2253ac2ad0705)) (q (ReplayFast.packedGroup 6 0x192c2f3867493270ca45eb857b08e20f5417a82670012015c4c94bf191160dc444a4bef87ae0f3c1e08ba697db11e428e80d514052fae1f58467161e27625f2c4cd08ce1bc45f24b178d9a20e43e287ff162d2fa61cd822306992f9e25284a3087e0ff25f2c1cd0a2e15bc41a86ca97c7082c1aa46cf846a0a4a365c6cf0cee1b2a099c4c30dda04ca49fc5fb0a1e195c49f86c4969708f41494631888219d209bc0ff026d04ce2a781328a8b15143184a9787522a5a2a2c4270a8904de11c8358826b140436a413388f204cc09b813516962842099c4c30d1e143c0994a018d1e2802099c56b0fd21fac3e688f3135204cc5864b4b969626a25f0c4a3094203c41f04bdf85e20ad201ec039007a0a425eec3b3079d2f6e56c87150aa21b8a5ecc2911326099a50dc68f1435247e347891e97af19d433982f70bce192a5eac33907520daa5e9c05902952f460a3802102952086410834c979f1474586498f899617244c74bcd8516028c1474a298d5e28a25e5c6810dbd2a0619986b5150226f2314c8bd0c2e18a442146f3835e1bca311c8bd0c46184c4214bc980a2133409f4bc787260dea518c69714612f1650786c497871ac42fa86c697831254342859e916b167445a847b09292efe233856895df16245774bbd8a9e0f6a5ddca1313092e0e2858b829773141c2a68568836305340d88148976f1d3c3834bb581960d225d9c2150df12ec62e685ae975f08742d44bad8b9a24325d5c54114712e9e0f38ba697530ca41454ba783b2020a5d2c1950322111c0394ba38c4208dc2d8408f88860fea046c08d011e196a5d0c1e307ad2e7e33f86cc973b0c7c3364b9b89a2128a5ccc6b10bf21b1a5cbc02300ad2e560f583d697270e8c1e74b9180f6015a47ec25504a623f24a3c533128e07ac2508587020210e41fe4b8f864618842d785b10cea090c21c83fa96b30dcc5ac49538dc6254c2b54b8d8bea08444784b8b8192036437a4a758cb629d420b4b89964e0d9a5c3c2370b692e162828b838d661b225c0c6c90d8e10c428287ae94bf0e8c52f4b7f8ba61ab25bec7150e0e1bd419a80c706912dee410834696af079c0ec8a5716ad2de633f86c4945f036c517883f10721df43e28972945f036c3a086c910da1a04517498f87d6263a5bbc6eb135d2dd62f886b10d8d2dce31d863912952a361a78a8d0691286e23c850f1435250e4a186c89237073448d4b0f961e105a5b8c7a9082d2dbe2fd85c513fd2db63f78407091d2dae36288350ad12b7e56f83bf03b22d5e3b783ce8e23119c2b644b58f0a1e0c3df884709691c365ab85ae80cf1c343888066928314341f38ad31282123a5b4c6b716d12ae62f78ab896d31ae44a54b678a9e22c422783e908212d9607a835296c700940a44b618d721b7a42bc46d10ad2d7e08c84c313fa1a242584b5d8d0a169a5adc0d313a912d6258868113310ffe1ff84b496b31a244184a938a0614345494b57805e0fea5aac4670b9619625a9c5ff0cad242e198890a96a304641b989290506070c3aa875707a224043fe83a30b421a1c4fe410f92462762085c10b000e043a5a7c1e7169b0c9c1eb4b4b91e61f3a5a4c0db0fe92d1e402875f0749263e06d898e968b08c41a84b4389ba1ab254dc4b1153604e25a0c1cd02712cfe30e86d2967b14c436a4b3b8b920144494c283125204f244ec89d0d36226a59cc1110a96100259bc7b910712cd6491834896671a4c1f585c913b225dc2d44aa785de2a9a598c695044a0d2a553c2070569263e3498375043a2a9c3438685131e0d2a553c693043a2a9a597c4a1094600b41fe4b2d8d061b8257cc5f715f12cae23f848111e12ca61598208964f0cec19e86f492cf13244b3899e927b1b7c49e8654964b26bc49f86568e5b1cb43f64b2386460f4a590c8f710761b1a58fc54f0dbd2bfe1b98b0a9587131c287868f0d9220e43ff87c510660fac2e489d916322bfc24786070bea1a2423e89170f6a2b0c10f8700960316bc2d8802f07f610842378b00963b1ab4271c69d09c52c6e19183d6953b182454e4b1987d6172458bc59f0d0a123a58ac37b016a0de41bd85e102b61cf43da4aff8d1e11ec2848aff0d912c4e301830713fd2bf643a80ff15f92c4634784c90a1e2c0c3624b0f8f4e1f1a586c4bf14b52646264846d03a226420c0c153038a0602585c3a906722a5c49989fc96131f143ff85a90b3e082c3428359160f030c24a4b0589922842564c15915912c0e41c87c509212c0633a866b0636192a57fc8390f8a123a57ec87501da115a57dc47d09292be62c48a9c95ef0f441eb832113292bd60ce81a90ad520264048476923f1ad41cb891e95e7067409d4af18b12167a1d3c339022e0e9a577c7af0b161be255fc70b15b22afc4a54aed84820d42575c7fd11e60fcc10f89da900f0ea4370477187520df2187c771061d183e307841b100d1cd639a815a95d311ec2474ae78392045c09e47b18c721b82290c7b10a412b960d1837a95c7146430086c495c31134229865495af162c56b4ab787ae2adc1e8420d841a094c13e483186c620c41b24adf877e0f42022c045043e0a0a1d3c3a706c92af65588abd0bfa1c2a45ac5fd0bde16743da870108fa032424a4797916a1e5a182c30505052b7602581cb027d2b6e199886c95b30ec41d7871495af08442d04ad5839e) (q (ReplayFast.packedGroup 6 0x16d4214c3f907ea10a4009801507c1326e00980150016115a64ccc850da9325e6268346992b00dc2094b5796ae2a8a649c3e5082d3246101826293a3132c4e84c8f898a232a646c5c910f92d3e2d586d0917322e45a7400f9172003a01cc8b9007125c645c8970988722e46214bef91722fba60fc8b9183d1bce45c86f292b722e44ad4b5791722d5a56fc8b915bd2e9e45c8ba695ef22e457b4ab791722ada551c8b91545002e45c800a802722e400947f991721fe23b7c8b90edd0e0645c8380802b22e400a41259172049252bc8b914ad25d645c8974878f22e41e349959172265218ac8b9062926ce45c89b2922322e44884979917225e2041c8b9010523ee47d83468b7301bc1678a770056066a1fbc62d04860fdc2dc4c8b87ca12a2644c02507f9321e250802d09453216294853b1085320e47b859e8eeb034c3ba89d48eef1ddc1a34c81931e234a63fc5c70b4131f64658b9b118531ee39c815a8eeb1dd41a54c79918e21dc29f88e093a30fac4e84c7791b2176446b44b58a9e12d256ac46d15a931d61cc88f498e7078c1b64c6584723192638c5f1157d28be2878a2e98df04645044c6d8c021b2a635c1f906cd31a6300851f0d95319e30186c6869f0d3c1c24c3198620d125dbcbb704b1319607c835898c71a3c1f585fb091e31864d086c4840f081c1314c5f842e0d1262ec23306b130ce19c8c32917b0ecc1e848b9917a1a6c45c4c5b81620d9a529c36f14a5316619e811506cd315e3c58780969f2d3c4bc895a927308ac49c4c55922617143ff881708ce1952625c1a70271003e0078c4b1145314e0f383d698a31f243ae4c4f8b8e1a3410f83f3187131363bc88ef11ee20e44df4c4b801e1a6c4524a7d86de225a007ca7d001e0aa41c083d694fb003c5d383b514f9281606d850f09921b1441f88390efa1f145024c498eea04e2623c0db10e1291e12e8a46988b235446f85fb11c1310e0dc897505d6020c051814c98831abc4cc4c3f866227f261ec87d11a630ee2e388d6987317ec2d44c378da6111436a4a1d809e287261ac1950332026c0394c3387520d8a3a0c69111d2240c3a083489863037419a43e381b62cc41f1834a95d703645754c2f819222b2327c6b90a9a1b7c32785688e9b1bd43a68258985b0ee41c14c2b876a0e1a21ec6ef0d260fac21e4c298ba616e433a843908e5309e2878490984b08c41ab4c238dc60b9c36f4c2183a2012c09e42b1876a0ac41c14c1f87ae0f441968994961318241f58b08983b225c34d889496df23cc4818b6e983723cc5024c1986520f5a60bc6110b61192635a86910c92241c3664c15854a0b3a609c169070930462f4838294b3184c369403980720f5c1e882eb01462962607c6070a261b2a606c6af089e26bc36486070a0a252a605c51d08f212f45004beb8436083c37c4a47844e291a406c5c910192fa60b48198978b0ab430a863f0bd52f0e28880e108f212ec5184bc189be28b25a4c16909fd2c5e02a814488a32b14228493f8d2624fa21ec2190879285e2638bc094130dc45a4490b86de242a3ecc69514111c7e0648a16801b00343ec44078a1e1a3c37686af0d9220cc25d87cd08f2153c41c87c5091e20f43f7840686ef0e4c1bb445188a21c7a55fcac7157d2a3e3778a8e90630dcc41849c58662271249fc6f1127d2c263478b16957b1a4c584496f8d262af221ec5cb12dd0f661ec843c940b1a5c5024bc18b8a2faa5b9c69317812dbe3478bc490af114c5b9444d889a215a5acc68d16dd23f601a88fc87bb0f745ac4a2f8d1e28ba4a0c4c712812d2634b8b4894e311445384b198d262c62592c6eb164922c622888b092c3132c4b04a1b8976286a5d1c5cd17452cae1ee8b2a8e27073c3894ae38d222fa2515c3971455242e34a890a953b1a3454e4a0986de2822564c68f15c51af635e8ac8942f0cf450b444f8d1a2f0a01bc037089d01f603c807c97ef2fdc43f4bb18c3a2ec2421c8bd10851fc607587f098130bc417c85ea8f7727f43c387ba836306c401d4c078d321a6c46e4c05855a0e22537ca6f07a9300e30d86d298031bc43654bff8232130c5a04bfd90021b325efc07900aa2f3601d814a8cfb051c0a480a100b1112e30c85b0859310e422a42c580d2001c0178023058a0b241c280ad089606240b9434f876a0e2410282b4868b0d1433e834e8fb305c40088007084e1f645ef838890372f34354881a97f704043ea4bf98d562332354c6a911b12fde1ba888c979b1a7c40d4b678b8a119c26686ef0d5e17ec3628b6b107220ec41e85510f4a1ef43f786550ade18e431d81d116cd22d637786af0bf6144c2828b7312790f8e10a88b4807f00fc1f1428f979a015c1474b0f961e123a48ec9031239206e40d8bf1911a0dc444b495b879e0f4418b8ba690371a6c5f8449d8bae255411d895b17ea16d42d8849d10352fd601685b492c30734288896117e703544ee4bd992ee244a4a9c54b12a52f5e234856c972f1a345e18b80932704141aa443d87d20fbc47842ed8d360bb217bc02d07f50bb645185d90d320ca4356869b0d3e0a44176866d0ce610f4239807b172d0bb64c9867517ae01ec17b82ec97af192c2108473172f02945ec49938bce197c3258bd700f60bb61768b97051523ae3368673087a02a423942918652264c14582910046015c03d88eb08e2) (ReplayFast.packedGroup 6 0x31fe362867f18fd354e6a988ca979f03543478bce9ab717b45014d59911a32ee43f8cbb10ed355e11189129a1714346854d5586620ccc4474d53911631bc44a4d5188f6124a625c19f189507fe5c58b2703fe1eda624c119189118b6316888492a313f44a84d0781fe341a0ffc1ff06cd353e5ae84968e8b1acc28487449a3f1a3c68f4c6d8a3231b268fc6b31a3d353657785a4867f0cfc14d89a6971b2b2c57785a5171a167a014c44300511c3638685b09103003c4404d19801e115a574cd190dbd2b2e2848ae8958f2b1c3858acb1981352e34385a6926b130c49a4d49927634841a849318232130c2a78930811302240c14ceb9106003c675845696bf1abc39949a58d76054c2a889a5178d24c625a89fd12622d7a6a3c5e90711351606989f593ea0d126a1c10501e21f52218c9af14da2e6421885209a8318342fc87b49a7f088c5dd4d3d86fe064269dc61f0b5d33662e5887c8feb034c3fa4c878202066a59cc93712021aec59c858c97c3321c5f048c9899a13144644bbb8d1a18245dd4b2d823224045968cd906d1333e0758cce9a6b34d449087d49a6b0fe407d84a89a6300bc1f04d058092341200bc0ef0202005a67ac53d0a5633aa354c69f0d512266303859e9123226435d8890998b059422b4b2d920224dc59689fc9977216465d4bf586ae2fd44114365833a12bc3418364997f329c6984363926e240431d825506c5313649b8901034a068c4d28364981b0034671474588f61d125b3c87f10e233d444649bf8dda3032162c41f0589114e349845280631bb44df40198062006252dc4bb14b50f8e34a83e2858b01e41624a938d1a2d9a229c5c915251136229844c96db13045b64a058d2e2812327c6ef0c9d26fe1ce8cbe92671a344df48a7875e229a043c3a912650066043801894370e7450d4aef87be2bba59ac1bd19892a063468c4c847b08f45fa4337872a2a0218ac33716690016002831499af1a4c66b4a5b8d2e296a514c6ed145130e63468c388c930e443244cdd8d2e34d25c3c5cf170d31063768c40962f07b458b42ef88863372103c2ef040d34e602a82889a6f1a1424b4d35819e34ce19b8348949b04445264d31833601b43ea4d2f8d1e146430386c4938f175c11d89c7051d259625e869311ea248c4b2486d866221b2696c4bd12c91f7e29a87de9a5714d451c4d2982d2064a538ca710961349e0fe82569a4b05940ca85270a6e33aa590c5c51641348e02a814c9a4308fc11687d496431a3c1f585fb164230e268fc5090d9129ce2138a72962b2c5443f4d1d846216c2014c02907f5224e44988769a37221468d8876926324c44d2431584860c5268dc00f112533f61f58cfd0d892586233896080cf2c9c41840198032019a507c677141d192e179864a9a3318dc3374d178b8a167a67cc5d719f134561a0881a9a271d5c1d24d1184a201041464d0f88fa0c92686c43f033133b608c8cec998f2a946638bb09a170fc42484d0992e61faa60dc8e9183533a619b8ce8866b0cd41a346b98d721534371442b885610c42d14d07848a0d6259ac697019e2cd457d4d05809e23f2681c22704ba0a32680c0e906a92416482890713091c863808720997b0d5411d8cbc99ff14046794cfd90721ffc3e28b5d091d33ee061835899f3185c2d84cf783f2095a598c0e307e62cc4491849099d3033c6744b3181c62cc267ac96d182b330c1a94afb8d2e033c57d4311862230523bbc6910eed19e648388f48b53334c1aa45a38b4619e42d44cf38a9e13045df4b3996721b8a606c68d181922ce45986af15892ebe34a8bae83730e0c0dc8388889b113423b87ad1022119438e4cf18a5210a2677c69111c133b625a87dc915b1a5c06788ac837306e40b949338d7630cc49986e29527131c5494ceb82ca30140094ce988fa28c2673c2d905ba0d8e596836299af087c66b4ce586ae338e11882450fa93386118824508ad337e07088f499bb00a41fe4cdb91522292641c7c70cfe320a665c0911995336631b82510b81335e1f985a499ab09543d64cc99992231a669cbe7005e1292668c223068925963498964999f03ec3ea4b078f922c1a47dc6950d0619fc47d4c3191161a5c46141d782c2075a5dacc31066e2ed2666c54f0961332e04a856c99931a4c46a4a1b81c22f0c3418a1a862b188418a82d492e71a5c47488f312e5075e0eb819094b714440708a5a97af073c5eb4c3197d630c41a34cc7887e331a549c3eb0ffa23cc10e85a5199229ac2c4858b152533261f587fd11e61d244ec4cc7976218741fd802f13d1331603c81b3028a008c02c4cc381d203e43ea4bbf8dde2efa660cc230f5a1b7a5b6c479108a212447987bf16d932fe35785170d22250a64bc691192d2c5611482390fa92b965728b14997b0d5411c8be6997725b41a98cbb06a12ede01a8bb6936b0fe44da4cbb80561f5265cc60500ca0b0a65bc39d10ed32d60298be69427284c3634cb387f2090c2db4cb183da076c0414caf829a12940128be6973b17445ce4627910a189c30a8842995b187c30888429957327c43b4ca9847a08ac3ea462d8c5a18644214127828e053409380550105329e07980e70fa93296055866c9947143c46384d3194522fe26384c1117d328e2808517094603dc43b4bfb81de2fea650c61b1085327e2968541108523e647c85a6993b)))) (q (q (ReplayFast.packedGroup 6 0x31ac0338afd01f2233c441887d04320e8c44a88ab07ae307c17e89b3065a23741db81bd11360ce435d87dd09ae232c2a784790282051406180f51a5a21d43e087cb0f8e0e4c35e8789126e0c943b688f706f210bc3738589052e1eb20a0c059028628ca07cc1f10d3a261c26f83d705d603e4041832f038219a42c240f980f2028c5e640e992da319422b40a7814e234a033c0e911a6019c43780a792be33da033c8d901d2019c46188d307a2070c635889510be2aec05388cf104e04641e78c87093a0bf446b887d19b20dcc0288ab51251029e03380e908c604b40bb88d307a2158c07c83cf014e07d403f8563093a259c19788d712ba1bc446d40f981d2118c0338563025a05dc4698b4507a231ac1e780a703ea01fc1338563025a230c4b388d7025a31ac44a89c710fa0dcc41640e980ce230c1e8885f0f8603a443783cf065225c44ad88d703be21d446788d90d322374377896081d31f0c1e8885f19620c5c07482390452257c22b40e986b203e4074814112fa115a3e1c7c3110623fc4378afd92be262c11f8afc91ff1f0c44188ff15312aee25f882695332aec43a48ff90fa31ac44a83730f86220c03388c307a2217c47f8911131a233a47fc313079d1f0e43e806711860f440e18c6b112a086447f886f06e6236441383cf023212fc17e8b3a8ecf158c4658a990f861d9a61dcc0711b1264e34e88d891ff0f4442f8cb1020a019c46183d110fa078c43a81f1119e144410c88d70bfe0d4c0618b32820b0c6c1e7406786a624fc43e893b07a231ac44a88b71156217c42e80c3020a040c07e845710ea21bc0fb8b4513160dcc1a888d31106082c102838311360f3c17e899311b6182447f88cf190e019c46b4993814e2cf436a86d3186e07d4294807f1936184c197493f927625b422b87458472264a231c8d310ea0d4442c8ce082af17ec347851d0d5e1b1441d87bd10721ffc4198937107a22dc455885d1876313c56b893f155a196c31d846d08c62f6c45886f50e16055c3a24137826e25b422b4cf799c22d1457e49818a22260264bc1db07a12c163e28b04990f0f3c1e8831b122131ae34f88d8934b041422b48ff843223fa1d6c3ad13492bf61ac80f908ad08fe11f822d08ad2aee42c898b15fa2aec22b492586f624943634bfd91b60e6c1ce83911146220c43a889b03d614cc0078be708ae03bc6924be780da321a148c2910d592f4e615819691d7184430f800a8687240c3fe8219036104be19888f5068604bc63548a990be1a6434f88a906520a4447582ec8523261c1484bc18d1a17ec68b49cb8ffa240c4e5409583a2012c2b7809505052df60638d3282eb13f40ba47518232036c19887c10f9624043be870f187e0d9c1a5813b0272312c171808b00ee1d445be498986661aec19249598a2e1bc46ba483787ae0f3c0f68978807b1aec1bd89a702a6055441b4015807a325c00a869b11851f765e88bd2802b137434e869f0d361ab42e9814901fa005444a42499ace18245fe401589ba1a7434f86ad0ba6052407580fb01862f04603869b12b2128428088d310fa115c445887506de1f64198877311de24043c488390fb61f741288111131225a429d85290492220c00a820916520e6414a89a711392626469888b0d2a21d446d8be70d5e0e744bd86cd00b218244f0888292b303ec1fe849f131210e44ac8be79196234c46788db111621d434a8c4082932f9c252800702913106620839d108a240c5144c978d36235a5e0c0f703c632ba462c0fd028d00f664b88c5065217645e0803d11d70f3c1eb8cb105f223aa64bc69b09ba31dc35641fb875600744d3837b0dc2178c0fd80b3000507e61d5801d0752163461989a70dc202c40fc872692a325441c347f597e204643fa442f8c160b0c21785a296fb09b467b4343803a0d0c5be4a138d1a325c47d868714253606185828096730ea459c48078d76201a6bfc21704f935f628e86c5107a03543e484909af71ad419249058dda24126bcc04d03a204f258ec39b1209245634a891483ff1bb40ff482f81b220ba582c7ed1269259e2e98b1c83ff143c34786af0a9e11e4498811912ce267c1d883af03a21f5c3e787150f0e23cc58280d903fd1e463c883a093f327e43624149804a05226bbc407180d0c0e1858303129535d6301839f0d9535ce35885f50d89219e00788668ff3003c037806b00da25e40408c130ff11b8e1d6837b034a1b8a67ec68f0c1233f26b8c33304460e341a34d6f92f230426b6c2ad07020b4a615cba7054a30aa517c4c9145d1d9e06a8bfe85670acc1c143ab87560de417086e086ef13745bf4067874a0e4c3aa875712021d9c0db83a714160b0c38a837700c2019a6b5c4d1094123fe0e6851707261a3430486b50d9a20fc3a1876d141623fc14b82ff057d35a620f84270c6925de4bb8d2c98e314c425049a981aa147434786af0dd612fc08c8bcf0f821f2c3e287cd126e1c3c41c89a915ba2b2436285550aa631c25b4c33114951b9636f86e505b62da26b3c5c9153935963768ac2836318244994149836205226b1c0bf0289200640085a2835306a43ee4d61843a0a0a650c61f0ce92fa62958be88c5f18bc6504d5f920e1cca64ccc0319312f962fd8be49a7710a469d4d5d8c8e241c31e4d4d94b23262624cc4911e92ece1128bb2891b1434281848d1a99) (q (ReplayFast.packedGroup 6 0x21f410e85d511360ccc0d88875071e1a5413383470ef61f2439888a30c9a2d6c4ef886f002a1a6434f88dd07522252133c067111603a42ed887c836323640d888db1756099c36a41b18362230c033888b0baa226c199800501d221f410e86951146217c1c886b50a1e17641a388ef1072191c36686ed0c122374441832317dd17660d888c30a1e175444d86b500ce222c1c880e910fa001445188b71156217c42e836f112a32342638d651612237456f8882836303a443e80671116251446d85db00ce222c00280e910fa08742ea889b06661a541c8834711de20e43bc88f7114606c444183231742019c44583910d6a0014074887d043a0ccc34a83470ef61de447b88ef107206c444185c90e121fbc3d48773126e22dc455885d10de13340288d6104fe0b642ec88dd0dda2aac5cb89bf0f32332c5de8a1c8bb321bc3bd87310ee62404074887d1146019c44588b71156217c56f869d112a232c08c85d883630014074887d0b92019c445821d03621bb411c41058c26079c5d389790209184e1e8861307ad1756451885f0baa192c4bc81050cd11bce1cd89048cd3228c2ea885f0c9625e45d383d08c970cb46294613865a25e22eac5d51146217c4d983b706360f4437983848bab21d4033888b000a03a443e821d0d2a228c42f8bdd106e2254437833106de1dd2133c6d30a5a099a074c0e911b1029e67a8194800b234c00280a70baa019c44585db86de0dde63588948307014c5a540058306228c033888b10be0e741cd839110ea220c44d800f000a0ddc2e9c06b00da25e41e3c7f708ad0dde42f88a30c420c8c6b682d30c96297446c40059106003c1918a6107721fdc1e381d9000a115a053c8d3014e230c59f88db1876101c07c40a791a6029c1bb88d88aa7134c25140a78aa621d446988a30ac623642e987730ef62404398869f112a21bc033888b116e22ac05384cd10fa01442ec8119104917665738331184204ec1b380d7018e23f22e9c0671116174c34f88950662176446d8691068e082c053887d1232220c3108323125630a2053c5d3014d176629f8aa48aa7234c2a985d590fa175405388d88aa7019c44585d91186236434f88950aa6209a2ecc8d900ce222c2e9869f112a0cc45a1886f00a2073406980671116133451286910305154e1988bc2878f220c42f806d00d601bc67583c71825019e03388a28a8b03c40a780c089c71acc28286c4893b180c4154363875e0d8a231c0230159113635d894c85db11dc408854d0aa211343d685130ade074438e4291872a319a0a0c119199904de08b81c5027103e641388d881d31764053c8a90d59019e6358895014e04b40a0806706e621f417688d880cf050409b88d301f2230c23180a718d6225403388cf01d2060e59f88da81d31a3c4c9876680cf050409b88d300ce2cfc46d80e90282029c09b846311a603e446180d503062bb446d8883073e147446c88c31576209c34c85d308f2356c5804141826e234c07c88c308c6029c03383a318d62254455885d11ae27b443e837311b2301c41389a9047e236c46786d50da630dc30b8525193503e65a2893b19c203e209bc29111ae2364413814111060d441a9820b018604dc461842f92ee216a09bc8d906a2082c603829111ae04dc41388cf0282220c2c780a700ce0e8c6358895127e27bc59e887d187a21d446d8373073e1bac5dd83430d0e0cbe3c089fc852331ac44a80a711b204dc4138119119e1a740a0888300ce217c6478291118624fc34c887d191a23740c18373043201441a988db01861a34304877f16a2226c17e8a6512f10a4646c8137119e209c0a0888318d60fac19788db0c121a641a883530416030c69687c711ee168c2e1829119190cbe09b88cf030734ac36a86d30a4a099a09bc14111b2163c053812d0306236c09b88d706a20d4c36a86d3186e00ac3098c9b0a5a14a408482ed0495099e3098c9a826f060c46d85630282220c46c858f014e04b4635864d026e21f410c830704ce21d42ed86ad128a138a133c89510fa0dcc0e684cd16760464413423f8dde24c209bc141110617fc053893f118604dc43a835104162f645f9413790b204da0c1c1411106236405380670746060c11cc69911b9060e0968c6b112a060c46b823905da21f211cc6ed06e624c441241838dda31ac44a818310ea216409b887d06e624c44134183873e2f920a0c1411186236454c823f11b6147403380e90d260ae405383a318d6225445b88ab10be08e40c1882711ba278408c8479179e25e43e087c5113624043c487cd10720ce41cb8bd5133e0c941bc86cd0aa6162c2c482df0542181c38142398d2608e446c423f91b2029c0a088c30d262a640fa82398d3a233c63588950ece0dcc473887c83eb1f7c36a86d30a4a186c64d41838782244457b415786a60d441db87251a8e0d3a0a1c1cb0305050649d823f131603e64d2835881d31ad4357889b07722372053c85f18d6019c437895f15fa03a446c80f9119e21f444180a70b1e22540a088d7060e2d944a78c0710ea230c377815711b61b543698c370a89050642f8c6b00ce21bc4af8afd01d2236407c88cf014e220c43e82190746193400a8c8d098e05044ba81e303da20dc43a8995113614441c988dd0d762c2446d83530da6030c2f68b328283029c349895f01d22364646864d10be) (ReplayFast.packedGroup 6 0x217c092876f088a326c15682cf00461f920d8c85f0ede15b4016856303620b4c16a8543054a008c21d80ad01050636074886f031a23620d7c08b0829063645180671116209c255802d10be1b4c61b86a9035e326c6018883071a0e6444d8875106e351c6b781e3017e06340518144835f019c445885f0a5a21d41cc838f1106226c2ea883712ea299a074c00511ae03a43778c3a833311b4185865a825f20f44018c7e821f1f2450740e9805a03a446d812f118614ec2948c9b021e21d40e680671116034c0cc8501000a235c46c81af0d2a234c4f287f30efa1c3c1a28bc9041633e443e41af91b21a7446584c3021e21d40e680671116034c0cc8c4906ed04be0878875039a019c44580d3033200b4280800511ae13244b9812e821f066407488db005a1404033888b0a7e14b42a088c31936036c369861b0c2e220c4698223021e0d120ccc8a300ce222c0cc88750732220c07488db12ba234c016800511ae1b4c61b861b193614a44b088c2833303a446d802d0a02001446b80671116217c29f88c30992036c0cc8883071a226c45c887d060e085c60d8d12833300b42a0852d1806326a074c02d00ce222c42f80e911460e741c8839b10ea226c44185d5031230aa074c8a300ce222c0168501000a235c074887501a607343a0812f8fd62792074c00511ae236434e85631192232c01685011156217407488830c06300422d8c0681d3001446b846700ce222c51788c30d2200b428088b71156217c42e8b57112a0cc408c80e9106620fc41e89010efa1c3c3f78c3f06ce0d1c6bc89e50ad206ac171812e81d31404033888b0c8e1b2c44d85ed036100b646c80e9113600b40f0886f000a235c36a88db0de2019c4458449035e28bc63e869f112a2c2c60340e9914600b446c81e110de001446b86d511b61bc4033888b089206bc5178c7d038e03a443a80d3039a192a074c2b303c221bc00288d70daa236c3788067111611240d78a2f118600b40748883033217641578659078d0ace01688d903c221bc00288d70daa236c3788067111611240d78a2f18fa071c1d183b30772225467688dc855f176460984430566326a0ccc6d511b6001446b802d11b2078422486f1035e21bc033888b145e230c07488830c0631f434881c71156217c42e8199033605945d385d90cb2115c1578c2d0ba51966301806711160fe446982230b8a284a2ecc1e110de001446b86d511b61bc4033888b089206bc51788c3005a129a2e9c8dd08b626ba074c85f01d207642e941af8daa236c01680671116217c451839d07220e6c43a889b110615b45e9819b035e174e0f3876f12f20f3a2b6c00f10be174a22dc6af0de220cc49b8b1f107a1fbc2a78cf30e22144c28281d10392215a0f0c8d903c2230c01684dd094507862ec802d114623640f0869d1aee232a0f0c0671116217c1ce8391073621d444d888303c607840ca897902c21dbc1e6437f8a1e260a11cc00511ae1bbc11c41c78972236401688270976128c461410d88ce2ee4679854f0a2a15b45eb81c710ae1b9432c402d805a2362085c8570dca195a016c5d9005a230c22d886f11461124033810b000a235c445885f0de228bc1c8839b1136220c0c58bd300d601b44bc87f70219062e0858669017a05840c5810d0ede00ac1bf83d28cd3061461545d587ae0f44190897888b7116c13385d888b7209c01688c31aee1762133c06711160e441cd839d1136220c43a825b81ce03cc68c402d805a236434e84c1119500b6016889b11b2099c00288d704b61bbc603426780ce222c1c885d884b7236441288d9005a226c061800511ae019c445825b11a61b5446d86b50e6620fc41e877d0fde18f422480f710ea145c679823884b7001446b846711b200b444d80c304b621bc1338875020203bc22b84490bb2019c44583330d221ad41a4877b11de1ea441c86c7052217b44418939045e21f466c85b700a2324a224c86f00ce206a133c8d910de073400288d704ce1c443f48937180e11342ed42678a9e301a12dc8d9005a226c07b887509ba001446b806711161a6446e854f04b6236c35686d10b56128212dc6910a2e28ac41a8bbe844f1a44620402d86ee019c445802d11061b5446d839b000a235c3018691044e21bc061837111ea2364477883916ee301a113c02d1106030c00288d700ce222c07b8875044e1aa444a85d907321a4433c8958844f03ec07580f706ee115c033888b10be0d6c1b788a310fa236434c8227000a217c12d8c9712e1096e1e68cb103b6096c1578a7308b60bea113c4dd076a25e4658869d17bd00b6033888b04ce21d401685d508ae041c15486690daa236c348839d11b21374635889506620dbc451887d0d320c741138a4911ba112404d809914522a141b6814b106609441d1811112020daa334c8d9000a235c36a88db0de2099c43a806711161b5446d8517073a030c00288d70e821fac4138cf3180d00b61338875018603ec016886f0bb20734033888b073a23646b588cb0986206c325c06711161a4462485db8d3e22522eac8a304ce21d4075886f017a030c4b588dd0baa176636a88da8bab019c40d888b0d220e74514883f0efa23d4127889484cf04040778d188363003c42f8cf50a7a14ac22b8c9b00da35b2074c00f032a2f9c662401586660e441a3400591b2019c445800501d2))) (q (ReplayFast.packedGroup 6 0x44154800f03711106220844509411ab60c688de86db196452885d706d9062e2eb808300fa0f320a4c18b029119a60c586688bab062c2ea410583160412309c18b0c251a9e0c58d6c8d43062c615469b83161fe234cc18b16711a0e0c58d308cf3062c41b466b83162f82040c18b010119660c58cb0824f062c093464b831625c2324c18b174d19160c58ab68c83062c551463f83161dba1f0c18b07c1108e0c58422884b062c212438183160e0220ec18b083910060c584008c37062c52b45db831625d22ecc18b1365175e0c589788107062c041403d872600f22e9c36f11e916e61cc8c5e8933097414342c5831610ec222806d02c206243b785b905aa126415282c501051746447888110e512be2a884af0ad5173e0698b408b9b034c2e0c39d11e916fe28e868f01c20e742df834d0ef623bc3e48839141e1b322dfc6830d12280a0fac50f0de21a3c2e283eb0bf607d4340868513f100164e980048b7b2cb400245bb9a0600122d9ccc7000915b65ce80048a772e1c00244df978a001226eca47000912ee5d6800488db2e8c002445b93d2001222bcbb1000911265458004888f16cc0024415936e0012202c9c300090986130800484bf097c002425d84ba00121e3c64100090ee62de800486ef18fc00243278c8a0012171c6a100090ace3538004855f174400242918b9e0012143c5c10009099e2dd800484b716fc00242398b9a00120fac3eb0d26131c378850f18c6320c247418d8d3600120c5c8630d36217a0bec6110cd504d62848d50824b0e3c66f40bd82fa04f201cc6f90071019e0e8856e80731e4c1d0402d8d222232011c0bd02e900164518023000a233c033888b031606340fa8239118630c401c80c311b2261c34f8827005a170c44a84791106049443e836f026a085c3b9877b0ef21f343e4870904b6234c5bf88d7060e12f4141849500821024526897a84b70634033888b11b21a7c44a812510fa0dbc11c88270072030c4b288c2824b07d446c802d110600140118827119e261c01c80c30472230c033888b18ee04944698223085d00e600288cf1146062c01181f1028e00e40a64239800a233c0fa818b0a62128c01180fb000a233c0c588a303ea07c4298858704b608e44c388d884b707d400288cf031631c211cc439169e0ff20fac8d911b6008c45180671116062c00288cf03e2217c1eb83d105d607d4441823912e2020c4d9887d014602ac46b8217029a161c2c28603018614043248827113612ac27c83b908b108e60f883d107ae261c03c81bd12f62f44143805883eb07c41e883d7063a1dbc19081d7837a1f720c6c8a30046001446780671116217c0c688db04ce0e6c1ce8391110621d444d856d03ae1dbc5ca418d8daa00144678067111614e443a8399005a220a0c5c023000a233c26f88d8829320dc1e8832712f104d600288cf1146008c0f880671116272448c889b066222f444a41258046001446784df12a9008e01188d881d31ad4148402d800a07d44674023889221bc033888b005a236c34880e910fa228c092802310ea034c0a488c30a3a04d43e5877d10da0dda0a4c12500ce222c3488005119e136434f8a2d0d5a225460388d70bae23d435786eb1abe234a011c0e910fa228c00288cf10be22e444d80231186136435685d7128d008e01688db01d221f443788a3024a019c34f869d112a008c603413580ce222c06d8b0d104d0496033888b10be0e741c888751172226a074c02d11b621bc00288cf00ce222c42f80e917fa0e741c8839b1146230c43a889b110607ac2b681250a6e149c64d8d6d0c323202092c19b03162f4a07cc51d121d03a60748067111600b446d8691089221bc34f889511ea01443bd87310d3a232c6478a3c81d321bc033888b01b6230c0618005119e034c4a48874805b0014467802d167a230a016c86f0996019c44580db0d2e112445b885d104e1aa444a8751026a2c32011c3a91aa50016011844901d2230c0338c3118d6225446c8827180e019c445802306de21f4451802d0a02001446b885f0dde153c6798b6d0fd61134479889b14b622e443a40e980ce222c0118c6b112a0dbc43e88d9005a140400288d709ba1a6411c88dd01f212ac2a78cf301d21fa446d89370d5a14fc29d8529089a175c64d889b02921b4c07585e9037103a60118067111631ac44a88d911461a6446e86af0d221afc11c800511ae119c1b7887d005a1404260854f19e62dac3f485ed0bf6180c49b88d31106113411b81251135008e1bb88a304b62364074886f005a217c0c686d3106e111401188c30a52137464d8c111a8e0edc3928c42804703a4437806711160cc40c688d904b61b4c0168445104e12ac42f883706b6008c28084bb08f22f0c5188875018614b40f18c9b1ade351c0518d62831b001446b88db0de2008c033888b0d22236401685010d322374536883d0fde063212dc8d90bb6226c46c8827005a140400288d70d32237411c854f089a093e42487ef19e507ee35d81f883c30d1c0e3c6bb03f506c624d849f0299063634e8cf31195049618e802d0ac6217c16a812505a2111c2a382a509f632c4127836d080a34e44bc4125863a078c639825b0ada34f2011c0e910de019c445818d1146236c133802d073a21d40f1839111360e6c441856d032213ec2b181d7001e059422b81b114d2) (q (ReplayFast.packedGroup 6 0xce41d486bb06f62aa42264a33899e128a517c117189a15440d64a2d8a721b523dac8950d8a181c3da48998e9e1c1a359c5b50b6e08e431941fb83f60052358c6b10d661eba00ec68508fa2264408401b8036007413f4a2b867a316a01cc33b0071289619e8d0e8dbf1b7c37083b108e928761e883cf03be176250ccc69073a2e0c5da8b750f5d284e26784a0941f149436a4a0385fa27c2442c18d1109232626d88c8816f02dc08c848480bf018402f82c986720b224b6c87f127625b458a8a029197283c46583d4941f07cc1ea4a058a961612501cd4306a927e63bd87790f9223dc5b949e98a3a21da4f3c7530f691b3e0ac815311fd014e02986ce93cb11c42c3476783e2136c0a6442f86661d9a164c33f007907be070842e814b12a416480a5029907760f781dd0105278620f846f0b06070422c486b9186160a433c287192216c2240c481023612c2432c31b055e097c145401790d62194433801693a70c5c32c456b93a615aa1ffc25106c20ffc14349d3812615a24acc1f107a904e609c8959027526b630489ac93971cb438849c7852207cc0ef8083078e097c4e1c57d050d035e10d80d7140d26fe0688adc82d71f0c0b580828b3f225456b86c50cfe167c66b83f111e11c16382890a936f175c1e946f183121a82087c6f1021d04be03587c2815b02b4041410f86ea132428780db0d2208742fd812f021e28124d9c21f143126b61118a129353012c6c043fd800e03c41fe84a68633097c18c49a5980e238a021c043050526561d486bb0672000c37c8771134e1cdc27a838f02b5264e1d183848707175c1c1497b879e0f440ef864a81370b54168809b036625ea4c3c18d118d260e0ef81f30105260603d847292fb07ac1e949798dda25e203ec613079e01f42ec49098d6a24224bdc2f101050d96348839d06c925e61ce85170eed25de2ea83cf03e6175a405c80b08ed25d607e85a8918707cc0ef88c292e7305c64e497193c6281a3a0c0d30e8125be27d85b504620304211417d86ee05f24b5c1f3065a0f4a4b3c8b70026059c2958c3492c7351c1a7835092b71be4383495981160752249c479097a124a445c6ef16a907fe44581fe8e07222c38142ed91160bb2086c88b021904ce445813292ab222c5db475191161d424a6c88b15710c0e4458302807b222c01e448d91161232408c88b1021252e4458d4091e3222c4784431911610c24a4c88b1a0900664458018928f222c57743e391160f8a186c88b061924fe4458b9687b3222c1ec493991162a42495c88b152522d644588b49253222c5ed492591162e0247ec88b11f90f7644583dc922b222c572491391162caa488c88b1585243e4458a8e83ab222c0ea4831911620c2482c88b15b123fe445894a8c1f222c307452191161482476c88b12dd106e445841a8dfb222c37e470b91161c2a3dac88b0f691c76445871c8e33222c38c471591161c5203bc88b00ed1ebe44587ae8e0f222c38348539116214a46ec88b13cd236e62388c691b315742c148d788de161a008c0070022091a469c1f30c35234626580e106821bbc2338511103634244c048cf8972161a40cc07f1031041e0bb81068e830dd43a047938f261912465c1df010523260f881468afb0acc01f41b58afa161c0da81f31187020c2ec83c70ce50bb637682ec82172b8408548118d1a2e320ffc393102104ce09981fe8ea30dc43a847f586821fd2439c37510e504be2fd812e91771ad449243ab8d760eaa371c6bb0dc50926346824886cb0dc4624419f833e0d92229c88b08a521761ce885c91731a344e548b7883e34ea455c39b1a7d22a62668d78914717fc6ab40158d22005244dc6951ae122563468d72911f0dc461f486d86e221b2412c6eb16bd158e2958b4889c3158c27044e98ac613a22a3c5630a8d150e2b1854289cf158c27344738ac611ca095c5630255100e2b184028b0b1614412457f8afe20922c1c583104916062c088248afb15f441245878b0e20920f7c1ef104907ce0f9882483bb077441241df83be20922acc5591049149e29388248a4b149441245238a4620920f8c1f11049133e267882489ab135441245758aea20922bcc579104915de2bb88248af715ec412447188e220922b9c573104915762ae88248ab7156c412446f88de2092297c52f104914de29b88248a6b14d441245338a6620920f4c1e9104914e629c88248ae315c441244db89b62092298c5311049136626c882483d707ac412488b831a22ea441c2370009220659e882490fb0e6c4d6487587322452439c21d073a35121c0c5fb0b8e08745094335951a2fac0718334859f0e04167486f87d6125c3428bc0814f059405341f986660e4435a86471aba1ddc41989010f1224dc0fc4229845209741578ba890c70ce46bd485f83da348a174c2e919212176070851d14612136348884c90b71a444b1484d872223b241bc105113920d6347851d18c22f3a415c21910b5209e1b98b47122520960c688d08f271e4c0ed85d890230cfc01e47f9875e18ec51f87da8fef30cc2c68257022a2b3a3efc333071e0d1a3e1c5d707091e4e32283cf077619623bac39919a10df619980e301c2033c001884d06f91dbe1838d7e8ecf0e3c1a64741842e0c1c55085b88e67097c041470395f6038c57746e58d220e7451446d18baa19e40ed863e8373) (ReplayFast.packedGroup 6 0x2294139826f04ea094c12a8251006a09a41fd801f113a0184442832312ed018644e88e30d5e22942e182b900c2030402d88c70d1e01d4280852709f621dc1cf86cd107e1db415f8295071101d64638075015a0d4444640ad866226f405688ef03d620e442d887680eb030415c8075181a223412380ad040a230c4c1865f0cce0ed417d40ad866226f41cd877911de1dac41c82c310b6017407c4075800e338c0158027111a0cc44de88ef1072216c43b81eb1a51016e291805b07f216d401584a680b7148c20f82b3007e04141438075078e198432f89830b0e160c26d855b00b602b2060c2b9018222340168331137a0e6c3bc88ef0ed620e415f86cd052a140413b84710bae0acc1c5803f02de0a1c1e3808284ef230c33a85830ab6176207cc87702d2065a030c2b9113a238c35784eb0b1e22bc2e185ed129617e430687630f5e155c060888d005a0cc44de839b0ee61de4192876b0546229415988cd020a244c0308876818330342d8401f87f60b8c47183f70d5e06ec27588af04ee09cc13782750b86094c01a8339075203e4419883f12021e243be876d0b1a0054088888d121a22141ca837b029e02d420382c30bda252c2d785b10e020f94671801f0186030207cc2e311c60ea419c88a507f619341fb86af037613ac2c788af04ee09cc13782750b86094c12a80350af624043c489370b1a03e4442890d0c420c8c446802d0cda0e4400a8637134e0dec3bc86e7016a068c21986cd0bc2183c1508995085a10d43b086ff0e7603740ad4433926e1abc45288850c420c8c33686370dce152c1e38983121a00b4446864d09d6163c45785010b0210cc2f28989095a23342678b8e8867068c05a86af054211d43b0851f0e76056a07cc9010b1a1e241d483390c9a1abc275858f114a22bc1ca80f9134e0dec446802d053e068c00a87790ed611d430682c308661b3223ac9370f5e1eb437e85570dce1f8c4c484ad08e915ee17188e307520ce41fd83f70d5e06ec20f88a504e609bc13a85c3006a1ca43b28773002a22344868885072a03e42c687810f061e2c423837b029e15ec20382c30bda347438685230cd5101e1d488a5115e017c20381eb10ed15ee17188e307ee1abc19c83a90b862434442839506f6053c4d3829f07f619340dd84eb083e2294139826f04ea094c12a80350c8e0b0c203857b1185191e25c86af115e170c2f6894b0c1a16c439e87ad19c61b9c05781a502b61c0438e870d137e136c4384407875222bc02e805f10ee149c0cb40f9883e2934088811910e203e446488c70d1e1c342f68b6513d21b3207cc0fd01ea330c46388771a3a1a3c07c43fb8c9a0b8c47183f7037613ac213841f115e09dc139826f04ea170c12a80350dda101c48688850c8e22741ca869b10ee0fec37088330d96143c4f788c68dc324dc54b8a4c87f721dc2e1890d0bda34742d785b1112600bc671896707f51a6e1d483390dda1abc28b869b129617e430687ad0dc2212c42487870f1e1c4c2c68bc703461c7234dc39507521b2c419883f0f121db402f82c28c8f003420ecce306a1101e45288af111a00b4198897910ee101c295841d137a00545038885113a030c34d8be8883b13ac3b989370ac6107444e456391de20e43b9878912020cc437686af07520e44323884d0b1a144c48a441d8ac605a42a589931481101e44683310dda107c2e188c70a1e1ddc1cd88850c421c321fbc1bb084e107c2e188e1125e2a9430e8c850e1906ee2e18251157224bc13a82e311c606ec463885d0dda229445785c3006a32b45268133080e21c455d888d14360e441cd8877113a22140f184df001e210c65383f700de06440b2841c957734744af85af0d0616c243ec4071499217647085cb167e237a0ddc26f04ea2aec2e581ba8887180c43e89bc837722942e188df195a2b0c421846f0cea0c8c44285d9118616cc47088c70b5e16c41f2843f0886160c2c3855d037e06ec25c88cd09ca11e442e888d1a3a338c66180c090bb1a3c198885d137a21dc3bd8b0703252b0e210870c9577170c1288ab98b96237c54dccad0b5e10a44f1c377138508be1178884925f172c46f47d3968a257c6618ce48b37224c1a9434b921a2212085c0db0a9e11e426486ef0d2608fc08c899f06621d444f183b115361f4c497834b092a2b441f18aaf03a21ef4423859b021508de11b8884956f10742118542835f024c0d74ab5831a223238ac3390752269a2b5cc230ad61c52320c64111092aa6287868f0d892a8e1d8890511fa2e222cfc8fd06d2167c1b34a998b92132c1f588f30ffa2bac54c4aa180a2172426583eb161e105c3d188f30ffa2bac00e4a99803a123a549c3eb08f223cc3fe8d2d091e2b2c5e080d9019214644a349b385fa0a0a4d4c32311090d861b089a9136623722cfcb271209138e28788f30ffa240c61784e30b3d2a463778b1e951f1bb435784c70a1e086467e4a8d83e20f42545c79912992a16069877489e713cc277856894e715345b04a698a06123a532c48f08fb11f423d88f08d33133c34c4a61994a11ca410c77d0ffa20824d8c309136125164a2898694bb0d045fb887094b70d0452bcbf110e129462668870905320a41d2428984be0a22526c2b3119929263548896948f088c2d149d388d6196a0a4c9d3029128be1da8384839307241d88a2e947f))))) (q (q (q (ReplayFast.packedGroup 6 0x210c29a8a38862f16242fb85a0852f0de45e382970d9d0c4618b83cc846b08d418841038206195a3b8c18d10fd1cf6357833907521dc435c815b0e7a1ed2405c5d7070d0dfe1ca837e82a71ad43c6883906f20dec366829702b2054c4c4477585c6269224ac6850b2212522dfc2230b7d1d86611880a8e3b03843ba441b88361d82229c82b100a1df443a8303945a195a138c4530f46171c26383eb08ce105c0278411108a1fac3c0836f04e218ec31c819f0e3a00dc49c8cf2833f1bbc0d4819f0e2109c61b784530f46171c26383eb08ce105c42288150f0208743778c5516aa29cc2f785fd04e20c0c1d887da94ef07c44a243358d2e1dcc419833494df01543348bde94d72d9432b4a678c6e2a424a2c31d07ad23a62f68603046e16c20e8c39b042e1dda07bc0f70cad02360e8808d027d21de1cc86f1928a195a299c5330cad008e01185828c1f0e7434888e90c1d087e1838217197100763fe88f30a1e1bc4247821f00391fe60f586568fbf227410e87de8caf063443b42db8c7e0f4a0d5c1ab0cae0b6416d87da861b1fe4186865a94cb260c3b246138c262872527c2a907060c8416847e78e3a1f9a358cbb30d6129161fb845a866b337468f8c6d16ea0cd43d74449878e0a9422448c992061ff454e860916f10eee320865907760c4c1e746a7863a25da162c3311639003e0c68cb680170e6c1c8818d10e222740f1800f1192329c52287d500da06440b482c5001618543534a4582ca238c0c8806b00de175c53388429193003c6538a4511911e463c88904947706346a64981930219ba51bc2190c120e7c45c4a2b8ffa23cc57586cb1021286e2c385830bb215742724a198b0e160c2ac84e493d70ddc4ab49e988de32824e8c5d912f926fe2678523165d26f61988c1c934f0cb40f38a6e9247036c28e839d0922248c43649898e3a252a381c703131123e630483eb0d1e036c111893f13a21a2434288f915c524fe11186090f961f1c3be88f71a962b8a309c5d703e6184a358c93f181e1ac24cdc60707e214645cf85a6932b143c2638cfc8b7f18242df46798daa055c3694059800e016433441d780f2075a03ec67900fa176c309436581a60d924c9c2ab0bd524d6120862b0b6d16965828b0c891b1a4c55885a313b616942fe848d0b162992396c1cd126a1cb45ff498d8d1a16924c5c3eb00a2132c34787570eba23cc3fe8a9915d61cc45658ad715e2146436588f08eff0dcc08c877e845b08b4341488584963402167c2cf1109029e053888480c3018444242b98572303202dc2b900b5014e02988848d670ae435949638572258a4bbc977110925fe65988848137026c442481985722062368c6d1110906e60dc888486db0db4442401185720042441c883110914ee29d8884888f111c44245bb8b76221226ec4dd1109055e15c815692d3300c44244df89be221225dc4bb110915b62b688848bab175444242c5858a2212353c6a71109259e15c8d6884970ae4125495d85722e92489c9691109243664c888486230c44442462f8c5e2212225c44b1109239e6a4888491c7301444248c9997e2212446cd21110911b62368884801f003c442485d98ba2212420c9eb11090d3e15c834e801b0ae400647e3946e22123d8cb8f11091eb615c8aa68ecb2c8c442476395da221231fc63f11091d2e53b8884878b0f1444247499336221238cc97f1109093615c824c80d701ac442406980d22212153c2a711090b2e1658884859b0b3444242c7858e2212189c31311090ab6156888485570aac4424633857218ca30cc619110918d615c863480db01b444242a98552221218ec31d1109091e15c824680e70ae403942b585720ad215bc2b9056d0b4e169888480df01bc44242d185a2221216ac2d51109185630a88848c4b1894442462b8c56221211ac235110908b611688848487090c442431f863e2212119c23311090c8619088848e270dcc4c646f18a1e23cc3fe8749184d0c1602583048b3f30842cf46e195460da2365c0c914751ade26a85808d432c0c366447d8d2e1ad428e84910f961f143be883908fa10ba067c0cf14f11a6e47388848cfb2574442447d88fa165442d447d8f8a20e43e08215044a1a5c35a833310b60c942fa860708f90b9e40287cb01c229aa03fc07f03b6049a152c2a5110905260a4867885cb0854112800283570b9417387da835306ac0d446758d6e1ec2335cb630cf919a60a580bb029919560f8864796362212310c8470dcd0c3e3be87d880ef01dc187460f9206286200dc01b145603922fcca8b07b517963f78cfe8af70c1c5a941d388ce1c6445888ff0e961c445dc81d2895b186c1e7447586720c9221ac18d10e110ce2ac8580885b17b430185b7048309044424407920623cc1f88a4f1a5d0fee4c5888487ef18844424343831a2932191c39f06850b7632d82dd0ca90b3e00786f10c921a8433482a502ca061c1678683094d0bee26a8974835b24dc480855107622bd4626819f03590a8e22b8aa519e216ca13ac119097e04ea139c07502dd09be42086e6803f063400f81bb8b922352053c00f17f62f9c05387d482df00540fc85050ac504be357833907520e542c68c5706f503e61bb884281831a3435786090d9902b629285351085007e00f892e80eb0cc44bc406183d6149c0b4812f032d007e1fb81bb05c6) (q (ReplayFast.packedGroup 6 0x76e26d85230945069e6098656833723f413e40ff87f63052066c19b0cad023e53e887e805f0f1c17a8286805b240c479878b07520ce426486bb10c222bc06a80d90192195c01787b7091200b43768a411556201c44a873d05c20bb2016c02d11c100be342858b0b1216443808939091d004600881ba805b296464f86d480230634008401980a221c2008ca49125e229401685c306b6007c0088a7d06e62ad43e9887080232cfc4708019134a1ec41cf88c70a3a1abc34780110bda32b43668833107e24043be8c3314a6227455a82b917e900464d28019011e176417e8b3f11c21ec4463851d02ee1a3c134845b0b5e1c3410583e5005e10fc21c80ff10e22aec0ed8ab5048e004419882b112f2081444e80cd0b0627844a840ff80a2132c06a827b18a21242047c5af13e61c3200cc35b0cae023c00c87b0811f29f455a88590839006632b89a5167e2384357835b118e006455a808f113a0ea419c8c33072a1e043c5890306f6053c0d381eb134e0ba407f80ed19c6208a174c19512ba14dc29388eb0e19069e34786ed06fd023e5fa8d0719c60ae40768165195a16bc386808f1a1900664638b3f11c21a3c198839b14a60ac43b9877911de227448087090ed620e451087db034e0e8c1d780190a1e184a00cc2170736195c35787770d9a1bb4306897d13a20bf44fd827b052a006415e40cd8c3e1c3201ec6af178e056419f80df019a00f4380894b14150b3e61984b702490ac661984b713910a8e006889c84ef19144698a1c801f0ac40b5400b825a002c0074231956a2fdc542417d93de195a068c36f121612dc61940c58a2e1bb42a784c306e6046439689311236034406283b10fd21fcc480870f0b3d05be32b86ed112e21844578ab5114229f40b78087059e2272053c6af0d22029a016c02d08ad029e10b8442810f01d432b86ed10c222bc0b780a7113900b60dd85c3031a00b42d7826919b605f413b837708520f1c31b89a5054608c43768ab50b62082c35786a90686225c53e854f163e007c03a80871096195c44e877d0a56192450680a684ef08c42d783f50b620acc354803f048a0a1a118c5b1040e15f417442078b5e0f1c1bb84290a4609dc2388663010624b4465417d8376170c0c6802d0b62336c134823119c6350c0be82070a46128c51982770aea00fc23882e9078e020c2a2c16d09fd0ba633682870d520ba2103c5af031a10a454d8377040d05f60dd85c3005a16bc1fa854502fa10a22a2c6a90b8606ec0c6834b054600b42d882b9113a0e544d286ed19c61abc44b801f07520ce41a18a9710961e1c3c78bd506f604442a2424585d2260464842078d52081c2f5405b872a2272016c1bb031a32b41fb85ed19b60a8c4d285c30d520d0c44b801f00b6082c2d6802d048a08c415c8d43113a129c25283a90a4625bc25c86ed022212d45ea402d912e1abc55a802d073629f4506877311de240441c8a21135e1b3408c86ed0a0221c426d84a080b7063444b8cad07ee17b44d286af04d218741a88ab5005a0e6c10b8a0d0ee623bc4808839144230cc3ed86cf0d9a046444e83a30dda1404438805b09b607c4103858109fa0e2a30ec89714fa0dcc55a899d10e106ee0c681ba85470a8c22bc5cb0d590a8e2e1818d11c217dc22b861d05460fd40bec37714c205f2367ca4508b60e6c493461f8c3e27a423785af0bb2230c21f88d88a5b14b432b422d845a129235bc52b0cad1a962ae80828b7f0e6c52941fb86620e440fd863c8ab314bc4dd441b8186034c2998a3285430de41bd82a102b2106a24bc39d072220dc32b41e5843a336c0c685f711c20ddc17189a5092e175c44e81e508f9125e238832d0ce111f61c886cf0029079614a85ea820b03844634061831a121c082877300c2030c46d80e10cae0794293847d0b0611c44528497113a05a43e144979136195223ec52709fa065218ac5590d6d01863e08773031a0fac2fb88e10c7a34b444e88cd062a21c447c84cb114a1244030851d0cad0c562ac818d0bee238431e889d0d1a13542008129112e0cc447a8ae3001e01844524105831a0fac2fb88e110c222bc480831510e20414280852709f2195c07084970b7e269445286d1113a11f425c84bd119a100408881290b1a225a2dfc18d020a149c32b80e10bee238400786a3119a25943528896892f0384346860904461c7449f8779092e23dc5ae4105831a0c544388703113a336c0f885bf020a195a2dfc18d0bee23841ce80e10b7e15644668965149116fe2c1858108e212e42eb85bf0ec91c0e0c688a5066606342fb88e107220c54438868d0e06226c1a489a901c21ed65d086568e07063418a887103e20d042c78703114221fc39bc3290f691c0e47788390ef223dc3bd87c9031a17dc470839107d613ac346886113360b8c4d287370b02156446684791a5a12f4381473787d6218425c84d5119a11e43818d2c862b1e2448083eb09d606342fb88e110c222bc47c80db0996229435488970662248c32b81eb00c21d94293889d07460e4435a863d074e0dec3ed8379062a1de40a7815b03fa065c39b86f900ba2ecc02386fe892b27e43bd87790f9223dc24a85a694f30f1c3364a39878e19c22fbca0f0bed24b62ad892c945b0a6c14f88f0931315f424c41dd83ba135409347b583e20f5a367c7730f121c522fbca59031a) (ReplayFast.packedGroup 6 0x111412d82fa8787260c323425b8bce197433085f7077e096c14542fb8d5200ec0c682fa878326740c18822877f08ec31a8232877b1fe41eb438987860f040414147807606341c486670af20f5c4524121828e04840918083007e097c1434389855e0634339832911490bee52b87371149075e339829308e2015a0dfc3bf07aa232c2b986430d4503d60f883bf0c360ef423884230b0900ee0c688a5031a21fc2fb8389088a07c4305835b06de2ad407f8059007a13e42b884570a92231444281bf05f600ea02cc1f1143a0f5c07a85d8807b07c422285f7007a115c2a484db01fa32ba01ec5f7031a238403e889d0d6a03fc02d835b03e221fc22285ed0a02148c4b388c70d1e1b34419883f10721db43e2803d0b0a199c23883d50fba01640eb848f856600ea01ec7890bee0634470868f084e0ce443088af0972135446684790926123c1f287750d660ea4105803c8c170634437442389f21aac22c4389831a21c41c1c18d10fe06341b988a504ee225a0d9cb45143a06cc1eb832912be0d44211802b166903d607a8b3506b105ce2f6807b831a238444e83970b6501e603d8079079625aa009c44507060e2403c847103e613ec22c87250b0a0d5c272853302e6004c308824b0c2916ce47088cd086a1abc30e44a5915e218446a887f0e0210d202dc05b11c10e3644e838d1569125605487748637263c21a4319831a210a0b6c01302da29ea173c31b14f10b26305851500ca0fa438d40a9947602a2094c8cd09a604a433584a4856b154c466410587521e2449b83ab0e2a0cfc403829f01bf1bd440440a990b2037c054810483c3109c0b4800d0f860e240f382b515660652054c41f031a16cc66485f711aa21fc524832903c2214423980a907ad078619883290bee063446384c707d618940ab81e10f6a236a0f0c625044617b424a8331140e0d341c6883682af088c07089dd07322302082c0df031a2ad443f86a912261b54369832906a60f5c51a83cf03660c640ab83ca81bf21642d985f7031a06ec0828987098e223417380df01aa2ad4457886111aa1aa4438891307d6225c03e81e104322af444e878d0ed20e4c1d48a0b0591223635f852d150d0b9e2fb89870a2217dc0c688d5122608640f08b32820b06342fb888d116e041446384c711aa263c173889b10e1041644688b7031a041245bc52d0db122362f68625111a030c0c68cc911aa231c46d83eb01c2078c5d7852d100a1e4c0ca877d14fa05a44e4889c911b17b42fb818d11aa231c1f584c7131e27e4446887090b3296442c489b8efa22363ec886f8f26225a42cc18d186e210a428c2af139d20de44e807d1a2a10d2417c06b032d1fd60cb82c7070d1f7e26d80f70a66128a3a8c21d13462eba382c21d0e091cf635b84a28e5b03dc29984a88e4f0aa40dc816907111c0e2628a3c8987140451b853288831a3440682190eae1ff446483230b4614040818c8a847f24dc3e686ef0232153c261823f096218dc5e543ff88822cba11fc7cd120204642a7823f07fe2882374c53f0da91b6e265805115e6275a32bc16511c5151e1d7813883d307a42938582821b1bbc086417782ee151a084c177021101c60bb807082e705dc0b941918322195a0cbc1970cad064e0c98656832b065432b41e983d2195a29cc5390cad14de29b86568a4f149c32b41d983b2195a035c06b0cad01b6036865681e703cc32b41018202195a0c2c1850cad079e0f3865683c7078c32b453f8a7e195a073c0e70cad03be077865681db03b432b40f581ea195a037c06f0cad14f629e86568a83150432b416982d2195a0c4c1890cad063e0c7865682c7058c32b416182c2195a0afc15f0cad061e0c3865682cf059c32b416582ca195a1e5c6db0795100e36d84028abf1b6c2af44598db61162351c6e913490f0e1e189a487830f044d243bf877e2692321c6431349138e35189a4872b1a3c271429787260a5a0a9c39502a51b3e1b9898a8ad712bc2b5436186ba0d82085c37102150b261c982c882732a7c09c46918d221b3a380c69315411bc625e8a9280bf0e4c02f40cf81c2033a221c69108850b9611182e48d7b0ebc67346638d2a2dea324c68f10dd0db618e836c8c631a3c6be462786b61fd2167c697059d029e37580a687bf0f7c53f46238d1e266a173c21d05cd101e28c84068c3f0e44484461d897e2fb22f9c4bf0ea117361b885cc824b1a5c09245c18d2217022e1c22f149d075e0d981d68b631a543ef457b8b8e15ea23dc47b14d1035e1ba80d68b3f0e6c4d645918d2e337a2bec3b1189907ae1ba81ea8aeb06344734319855e0c6204dc5db013504d634781348a57132c41744b7831a346a244c18d0c4d115e0c68cac88430634446441d85be349a1d6c18d0c4503fe0c680fe85c30b84393437f831a2182176c18d115d0ba606e80cb11e10b8e2378630857319642698ccf024d087e111839b141a241c06041e18bda182436988e083a71444263874101c20e6418382170d2e0ccc21787730ef61de43c489370d7a1fbc3b587bd075a0eac4878ad5043e17cc0e941a3926e1e24199839103c218f2008c2e3002100d621088b6806700cc01a8a2110a104ae21d812a823f068c08f42b1855a17aa13ec6910d6a0ccc562427b966e1b1a102c18d11a907fe06980db0de107ae06985b882870ce402f814303fd))) (q (ReplayFast.packedGroup 6 0x20e441d883d126e1df43ff87ef15c6030c06e80cb0592031c5dd827b0b4e102c2068b6b095e13cc2b7854f0386073c46684850e0e134c16b8126818f24dc3ba82050b12162c4a384510df21d8453940b98c12038442d890715c502ce521818d11be00ee24a8cda800f06340ad8ab501660814003826906fe0bb466d88c7075a1fe40dd84d7086a297402883b706b600ec34383331ace227440283b30ebe152417e880c80771a541cd860900760144111875112320fbc1f487730ef21c2447b830504fe20346b38af915ae0bfc342852112aa1d342788113018e02e21dbc43500a209a455a8a5d07361824111869505da30744de85bf0ea21dcc3bc83ef12021c24182880d140620c21d6c20504d21dd437683ad14ba17242cf43ad840a1a541cd87750dda261441f877d0b7e307446f879319b5056e0c68ab50166001c66d88df02b630741d687f90c890eb63ba824d951e08120adc39b040a182434a836f066212fa059c3ad1485001e66d80070ff21ab460c8770800f2ad41d68a4307361dd4357818d14920cc466d86ad0ee20ca4354820504461bb4379898514ae20cc41f81e30f1224dc3be8ae30cba231c15780b3113a26ac1db85d700aa001c12640b387521c54371880707560dec35c829f08ee02cc0ad873b101d19763ba86ed0d5e265410243ad875a1ab2210c103084113f635b84fd032910861ac893b0841196634683eb003919560c38386864304043ea431387021aa453e416b864218fc189816102d615e40c846438da22272312c69b0ee118766888a208c230e3c10e836f0fb606dc00f82530ea2168447d83f10b120a82305c31d0f6914b6296879680e301c4438428989a6334c65a807f029a192c14486588be7038459945e9816613da07dc6bf18f21b52003c00701f61f922eccab5149223843548a57141916ce55a8a4914ae236c50343ad8da61b5429683ac84a3044412841ed8d5207b4537425184a20daa079c0f301ce1f522c2c0370f32253416e457980da1f52011c539019a008c0cb43dd90c2233455a889707ba231a2b9c87f11be1d0455a457184ba350a2b3c68d01aa147426583eb0d4115263fc83d28a8714bc46b452b80a20dcc3ab875d146e1cc405ec1190e06131405e44f982e62c62271c8390ffe0fac2d144d78a661fe426d80f70e5a161c3b38439191112fe10281bb07d61d4224fc5c7119a12fc430812d09ca01441f586f10f9e1e8c4cf84170a96127a261c18d01fe21c2256c7d710421f3a0f7c22303dd12962628b3a893f11742c24463840a1a4c0dd83eb1a6e2632051c2050b8a1ab2034c06b00d20644051814d028a135c05f406980d603340c8816902ca150c3a5806908c50b1e0f183cd0c7e05841c382a9058e06440cb80f301ce2ada231c2a9156d117e0f381d90bae18fc1e7444582c21fd2125c53309b603dc125443b81ae20c208fc6b9023d0b2e0b4882f032e175c165838687bb036c34b83dc8847252414143dd8be62c321eac64111a60c621e1c1e3019a05140c8852d139904c61e0828111fa04c4370428191fa0efc14043c189062844429879107b90efe35e80768713040c29981d783ae129a197c53d00de0332196c64103b2079c31f84ac86330f3c1e8831313050bee0f98b4c80e30dcc2338828804f0b4c168802700e10be622e856715d10b2622f82c884b7237c2e288d480d301a4222843b08c60b52125c72d03af0bbc06641bf84ba2ca20d9c1650329050e24f82f681e30ea414b406191de1ffc331403b84462952012c7750bee0634470802508ae2354244803b0a0222940098ab5043e2922012c03b031a2294030801311aa009455a4061831a17dc470803b0bda14041fb84570a46149c463806100262ad2030c68f073e0384030877b11de1f2441c84930d9a233435784e280c323d45244025831a148c03088c6802711142fb8013004a19940788445031a210c29382b3028505ce26584348287009411c85f7088a18d432a87750026261c309817281e3109c2a483bc807b06342524025804a004c4c3803d0a0217dc0c6861301e219cc46189a9065a17640a18a1d071207042c284b911c21abc43f88d500b606ec5844143888a00f407886730bb2230c01280130bee050c02c81b30a91050e22285f7031a050c29384568287152427c858505661392078c6670af20f5a012c013007a11142fb8329077a19cc2a48579084e191c1df863507820a4c359802503ad004e01e81bf01e2004c0a18329197a15dc3394143828606fc07886150c22092c1aa4013828606fc3ba82b30d5217a430a8611055e221400941bf8d52050c2f486150c220acc3ba81bf0026051e26d8974802706340098146837f08a43a28424828f21fc0c688970bee14cc44f818d11c2227401d8501031a051c00f8c3311aa1e0448180c0828f0ce41d4803b031a10d446a88cd09860cba0a1c4450a460c6201ec18d114a06340df8897088a179c4218523130e149c27c85f7028e18d4330865d0a02050c438803d077e0f020a1c5ed0bee0634470839f0c26227435a861d119a138c2f685f7031a23841cf86b501aa1a3c36688390f8a20fc3a188330f12218445783a90a56050a0dfc5f7031a23840a384450bce210c293839f0a46261c33085ed19b606fc3c986ab0b65051e0a383c319b5051e0c682f9143a229201dc1470076) (q (ReplayFast.packedGroup 6 0x78c07b81d68027001c326825b10c222bc3ba8cdb040a17fc4638cc900261abc37581f500460864183882b16421fec40187ff073e24dc3d48839102e1fe456486c5093a15ec55685010a12117423588570f5e1c2c3cc80191492025e4828a6280331dd4102854b0aaa15fc46683db0972135400c88548047081400388c700261dd435786eb00462ad466485ff012e0e7c28e89af164220e410587c50ffe33ec32440978026081400388c70eea1abc3758d590047088c1cd8b208027231c470801300462ad45248007060e08143ba843d043209a466d85ff0c9a0d6c04b882710e1025e05986791519008e0038205118e004c41588050efa23844c7843500461c740f78bf914f9008e10280070eea10f466d81f1012e225c45e83d107ae186c055809d0045025e10280070eea10f41b7833108a5004e4708205118e0fac003864d04b62184457877519b617fc43f8a49002603041a08cbb16ce0bec4bd84cb0bae0e8c55e889d0f1a1aec19c839300be0de414f811301e2072c184804d08d6025a089c51b08c210da060c77519b61aa4524887f1992231c0038205156a088c45183310ff620143c4877d0b6607c40a4889d071a1aec1d4834d06f6030c070814f0a720652009c8c70eea001c10286ef00260d0465d896116cd004e46384c7000e119c3ba86ef149208141f58cc90c9a096c4578cdb0bfe2ad4009822311460cc44388c5510061ffc0ab81e30c7618e43d487c90fde205c208841708f626c432d804105fa0f3406084e109560f6c01b879b0aa22b4c38540c18d5219a40a581bd091d02ce0f88a8d07ae206417583ca8163001c3ba86eb040a2ad452b82c4811b0bcc2af407d9652157a02ccc4b0a8d004e46384c9025a2ad446d8861115e001c3ba881b040a088c44386ef0bfe292435485b30ee61dec3bc8901126e1cc43e488f70f7a2abc2d0808d035623b433f8928800f1ab400380b119b6063403e88c700261dc408981bb00b20bb41bf80c10566233405982050c121dd4357839f0432051c262805106e614ac08c8129101a0c1409386850b120bfc53841478d1a147c1f488010d9904a61b98051073e359c12488050e1e02f2093c7d70f9e1c3c05e88b88027063419482af0452350c2d48127002615dc4284127831a350c25382e306aa0ff434140c1800e063403e88c70162336c3fc838880fb01643ba81130d5e0814304807d073e159a03ec2050162044c02c8cdb025a121c0b983eb06fe0bb40c6860904ee1fe403e8383183a1dc410c81bb00a2168c367880d0f3e1fec4028803060a0bfc3e6870f0f52105c42a845d018212ac4cf84e5140903061ed80370f362e2c36d407d86520ef202cc0b119b606340038871025202c4003812700b2063408987710376081410c86bf00fa016c3ba86090a3a138c0604129828e231a093c0b10e6d044e05881059486032e2fb86ac81731aec23a40b78dfa23c439c815d0e3d02c635680b101671aa460e40b1831a02cc21a80b9019602dc0828517040a1dd4357839f04321bb44c288390ffe20fc387883b10661a340e6860906fe0dcc0dd8a15062e168c0288a5113aa0b241f7813d128602c422841058a2e08143ba839f0dda261441c87ff0f8a182427c40b7831a001c05b8775040a02e4065839f016610d435786090acd032e0c68007019605f446340cb81961dd412680b881bf0dfc176889d00b60ce408240cb800e336c0c687710452166a063c3d7079e079c2eb40b999b6125452140b38d5a063452480b30076290c0c68cdb000e0dfc17680b9018e253c46340c7873e1dd437682050d1a145c35786c910721ffc30481bb0432168c18b8a15107e1db450588330f120fc4078807d113902e60c68007016e0634003877519b61dc401d8a430dda0814357822919862f8c4ca40b792da231a059ca6b000d019662c811504ae22a444c4007831a1dd405986af040a182455a80070732088c34a837f05da02dc1348065086a297411887730ef223bc48087090ed623dc41c8a0b0d9a142c28f81bb00a22b5c57c8a4704fe20341ec87af05fe1d3c47f8259038a0ec40d4811702a21c5a032c77519b62ad400380b3016e0194357837f05da08140f886a9183a0cc405c88c709b606ec3ba86af040a18241cc82230d2a0dbc2df870500c21dcc3bc85010a16147c3b48847120223dc2c08a0b15f2152c38589050fb633543734065840a18241cc82230a2e01940dd8a1480cb1dd410286950dca20fc3be85bf183a031c46381eb10e220e43ff876d1066145c37682690d5e18241cc822306fe0bb443a8ae3018603740658129126e1dd4102854f163e308c032827915ae2be406f4065926e0afc16185e300ca05ec660847f09ed031e28b82050c12088c2f940b791be1dd405986af040a182435f8007156a088c34a837f05da336c3b88a490d520cc405c88c7018e10d42ec8a570ee61dec3bc8979043e2c743e687310ed623dc280850b0a3e044c34280b70b41044e1578399040a1a543ba8127036a044c237898304be0b9c4f18634824f12e426788cd0c4e046436e84b08227150c59740b781a60cc41cc82230d2a0c942d3840f081a04dc4fa813b039605fc05b870705820a643d740c7956a001c0598a490662336c46f87710e6e1dd410286af0172231c304839904461a541bf82ed0dda1b9428b8833107e) (ReplayFast.packedGroup 6 0x10ac29084ed14c60ec41b0813909721282078c205004208740dd80b1000e0e7407a82ed06fe10d41ba80d300a20d143b9877b0ef223bc3c4893707921c2447b88391ac209fc16c80f106b6041444e8109098a0224285851f06660e74102821d0d1a042c36085a115ae16244f382588113060403b81cb0111042e3ba86af040a1a34499844f17061b8c3038ac68213034c1ce8205043a0dd41a2877b0e62001c56e88730276067403b410587661a7c46f83c514c903c60108205037602c41ce843500a20dd4069821d068a1de43848d6105fa1dcc3ba8c1d020a03c444e4105800e25da07dc61311bd03d61028021043a02c413487750bf61bac5408381121629741ba8a9481e324041d4888f0685036e18589d281830d9c1b4833d154502ee217815505c902ce39380b2804300843b840198032161a05bc88111c102ce06684a9032a01b40b283e0804306344528021000e29da010c02101632204521402199b61aa40558021031a295a055c18d12d900860038ab500420e44353889c813b03bc190409380de210a010c6a9000e0c7401087750dd608144128833107e1df43538ab5120200cc49b87890eea081434680071aaa2274448834903f6068c43483a301a61522010c0210ee101864ac861b01ea2792010c18d114a1ab439b86ad020a0634524896d156a21c4003831f040a1a3401088cd098a01841de4021855e001c2678021137e122442183770ad901861ce836514be189a010c52f08de06d2000c771031a010410288c703ea21843ba88af118e00044388041149204cc46684c90a1e336c003831d0dda1abc35682af00c22ad442e82290e32224c01081cd021202ec2748a35080227c44a94061800221c446382051a2a0fac02088c70a1e08140008871099229241988b310eea1bb40038861115e07e43578a4b11b60d04354868d1622309c2fa86070f821f2c3be81c90b6608542ca8acd016d017e34d8ab480831dc40c68040809b150429640418eea336c003831d000208144578861118e292435488e110e2132424a86ad0dde0fac2e2896119762ad452b80db06620104281850d00be008c23386ef1556201c22688570aca013409f872f082d017e06d884b108a1df447987fd07c62dca020c775040a042c06d84670b8a0fac37784c9000e276450b87c10f961f1c3e2804d120224dc0e487a70f7a1fb418684110c9e17e2011c0c71139002e04182a5070d00060c687750002001c07f8ab519b6081446381f50d5a002c43e40018ee2261c0c6820507d6008c00380ff156a1dd466d88af1492238424a86ad04b61bbc23380010a22277c3e387c50f4e1ef43f6841115aa33cc5dc856f0ad20f6c0d085848003119c3ba86ef19b6125412d8007040a0fac18e81e3079a0e8c02f889d00021aec46684e113320184424804116e1017e0f184dd0bae0ed4079806b06da04ac0664001800e0c740f183cd0746119c3ba86ef092a096c43088af040a0fac07f8ab5113a017c02084170f421e8c3c4893711e61ff4555844d0d7219d45608afb0126000410a848c81272bec3ba86bb000e08141be8d0b13b60894478405f83c6017c07981450786048c2bc406183c60534079805f84ba1d22011c4c7117e1a744634019894210e4597401385320a744ad4007831a29243ba8007040a17fc326825b00321bac0118219060e218402f8ab50026253c030887100a209a42ee837308820e9426787550eae1d6401f88cd06c60c8c40b81190b7a129424e83b101260752030c0711491017e00c80070eea081401186eb07360c4a011c01312da008c00c887f14921aa400387750dd60814009864d04b6336c2ff8ab50162088c1cd833109b62a0457180c3196a1d9a011c0191492001c009864d04b62184457802312da2ad2011c00708ce1dd437586af040a1a342ff8223073622ac19889af15022d6434285890b1620cc41c8ae306020c2449b87ff1252168c1f483ef11621c2c37a85050bd1006600988e1110229243ba8023156a0814003864d04b6006410c85ff060e1bbc009894f00e1008e10280070bfe119c326825b00320c1c3ba86ef0cb6207c3be801311c2121c34a887714a6292200cc01311c2121c003864d04b621844578775040a17fc43f8a490d5225b455a80190d2a088c43b83310a62008c02f887114ae034c1a384ad0ef61de439888f70b4616841f286851426233426281190e061024259405f8a62336c198848710ee19340f884db0292161c2c0889d0a96017c1a680c30149017e1d486bb0ee61de43c489370ed6017c22686e70ca60b0a011c48701f500660038775149221fc00988e1090e193412d8861115e08142ff8ab50d2a088c43b8331004621c400c80b30b46168455883e907de19fc342858b015602742a784c100c2141c4a382e9095a1202030c4c10eea153c1028223000e17fc0328cf30fd21fb43e6806106ba12c2055c861115e030c1a687730ef61de415989370fde1ef405588cc8167292419882050d2a1dd443f864d04b6218445787fb100a200c3ff89370efa1fbc40b834d01860274055c4c10219027666d828911990196377824f1331008e102800708ce1dd419882230d2a1bbc2ff881b099a0d1c03088fb0ee61dec3bc87ed102e211c480873111ee26c416e819f0b46168449483ef0b16019437a40198026238429f8cdb10e2)))) (q (q (ReplayFast.packedGroup 6 0x81442588450e1e1e1c4798aeb07810076010800106e61dd400a84c90dda1abc1028693000e036406480390fd21fcc3f587ef120224dc387875f039223cc00e81310b261674245804b18421a2c1af827e8073032406c802100020dcc3ba80150992143c37686af040a1a4c00380671096211442387870ebe00742c9859d091602543dc88530071019e06480d90eea005426480010a1e1bb435782050d2612bc033858b04220cec02f87b70ffa245a033c0c901b2081430385f5002a132428787750dda1abc5c588f10a9a15aa02fc7570f020dcc3ba8015000e02541df819a804300041b98775002a132428786ed0d5e08143498007072a2aa43c0872b0eae1fac4228839095e1f14617802701b20084098846500cd009e00a87750dda1abc55488390f8a00041b984c9000e081458883f30781008600082050d2600543ba86ed0d5e2aa441c87ff15ae132428787c5185e0e5442287eb095e20cc3ab872b0f020dcc00380d9102204c437d848b012a1e542cb80b90741005e00080171149000624380010029005e00380ff156a005c1ce839103c6175444e401790c222bc00a87750dda1abc4888204802b005c4c3818d000e009c01080771492017c03b8021002a1aa465d8a5680ef0084438801519b6001c1b983d5112d008600a8cdb000e07c407f8ab50c8225140474015831a001c0108cdb002a07c42ea4015800e336c03b8015065a225a00ac0070eea336c03b802101fe227404288a1156a0ccc35d88af03e2081434983a9012223841c8801508fa1dcc3bc88ef052a24043c488f710721634311882511be26a41e9809b0d9a17b448a81e505a613ac049409b840a2274003802101fe2ad404888e107221dd404288a1002a23bc41c877911ee188c3b989010b1a1e241d4807706661aec45786930a1202dc25f4091860601de003802101fe22740428ab519b607c410285b10ee61de4480878911ee01dc320889680ef0214003802101fe2ad419988af040a1a4c3ba83a900ee1844470809b01950216003802119b607c40484077840a1a4c07081250a3a1dcc30f87890bea181c0424021831a008201ec3d3088a18fa010c021112e336c00383d48043336c01087f9000e175401e406d819a0654036816502d206e43ea403d8162001c0688489004a02b403b801719b600843fc81731432117401e40d199b600843fc800713520f4c056835b00ee05cc01e845d0ce2034429b852701f1034600b87751432160c06881c108b100f64388051040a0fac0dd826910c222bc01e84170a321eac3d1870f145503463ba8cdb000e26a42c18a390aba0f2a05bc6c3122902c635680ad00ee0814438801719b600843fc86930566127a056ccdb00421fe40038091928a21fa044c6570fa9017e003887f00be21c4102817307d6248a010c00719b600844bb83190bb61752010c205113a0084044831b1569022644e8077072e1dd435d8205000e130c2b38007098603540c68861115e1dd466d889d00ee0e5c28e86bf004208142f685fb0bea181c6228277112e0244394873f0eaa02b43c68783036e16346198089003e094c0b9804515ba2372056c007031a130c1cb88af0eea336c13b889701221f0428e80d50ff626a438a829505a2082c231409186721dd41d486bb000e24043c481b71866094c1504077800e009e0c688e112d202b436a4021840a1a4c013851d00422ad4070863d0c3e1dcc2fa86070f1209f40c68085149100861cb87750d76081400384c30ee2159c66d80070bda0082013c7750d7608143498cdb000e10d406a8077071e0ccc56d87730ef61de44808789158a1f2447b8027148617dc35686d50a020244167871513820b7c0fe809b0fee08941f98d4e813708142fe85ef01090246320894510f10216199838f0eea1aec00383a9059e1c5416f80f0804f001c66d81df130607cc31f8a43150e149429a8085004e0634317408599b6001c178831880ef189455a406195ba2a7c1b1813711fd0086119831d0fc6026c1eb401799b6005c0f8824b002e06340f884db0042001c05b809111be26a403082050042001c00b818d016e136c03b8ab503e2024460e80850ee61e24480833114fa237c2a187750d5e0e7434a88af114206ec06880b10a02148c52a88430bea137c44e83a908fa30cc0db80f183fa0a82058c205010a1dcc49b878912020cc43ba86af073a001c2c085870a9611c4058889d075211f461981b70dce07f42f182a081a3181c0a340b18bae1d92048c775000e01dc55a839d031a08143758312810b0e74485407781fa257c1168358802f001c00b8575156901be1d4833906e6014426281190efe27f43c087850f161cc41bd817902790066480869913fa233200bc00701e20cb40108017086a01441ba837f01e21fe40038533040a08740dd877501621abc60e89bd003222741c88015075211f406887730ef20b7c48087890e120e9c1bd8d6100ee053c0428091032e065403780c30c8e115446789f68033005c07887f90a6603ec26c8018802f1aa40588021037603d41c8889d01e2001c08480c30202005c077810b06ea0412085c5d10f3904263fc8533019a065403581610bae0b6a082c2050eea008437586af0662229c2fd8533043a06ec34686bf090e1f643b9877b0ef223bc49b88b30e621c2447b8839156230e456b86c507ca) (q (ReplayFast.packedGroup 6 0x3f4000895f19c9012e13382b0807307c426d80f70a66065449080b302ea02942bf4015802a2382019c0010472305a00ac8a5002a2ad43ba8001006600e40258b451a85012e00080510d5e225c1b98269184a01141cf804d00961bac183804f17c60e92027c7570eba240c3988d750a0202f451988cc8097012c46f404d8002148c51984a7119a0fe403782a30fa9012e00082391536115c1738262808b2104000403990c2225c062834280671dd400084210206225c1b980330a661fe45198195119a053c08c812f113a05946724033912e108409686ed0066180c2108307020600441ab820b00e100ce3768103112e09a446f8033113a2bfc1a14033800208e401a84bb06ae338c0068a9b1086115c1bb8244805b180c1cf89ae802f000411c83f71352081c3364015800204b455a887f052226e411d83550ae20a3a003c58f00030bb43548001130e30740c6802d156a001c00a890d11c1005619882050d2a1dd400b8015000e1abc376839d0dca20cc41f89010f1224dc3be85cd06fe06344388033113a0ea41d58715152e201c226837b0bc623342a581550176134c20080dd02220b840fe836a8067336c00386d0805b001c2ba40278092104a00bccdb05da009c3548a43002e3072011c9a900da00f430a82ad05a601ac0c7880a802f005c003802d007202ac55a8371002a1dd437682050d2a00cc0c686ad06fe1dc4011889d07520e4413981f90a0a158c0d18b7d10661ac2011c9a909be137404e8023007b01b419786b7108500ce00b8007005a00e40558ab506e200543ba86ed040a17ec025803d113a2134419883f12021e2449b877d006607ea01ec01706e200543ba86ed000e00f40e181d903ce175c04182a5070e06140c3818902ca2e6c25184b9008a213c43d854f126204641d8804c808b1374022404d8c9a00543ba86ed040a028c49584670e2222d43f9870f115100f600a87750dda005c003804f020203bc026803d00be21ec26e856080bf001c2688d6b05de0ffc1f081970552058431f82d2807b0dc400380150eea24c41d1803c809b08142fd801706e200543ba86ed0d5e1a54026404f840a17ec00b8371002a1dd437686af0d2a075c026c5010d8a20cc48080331255012e10285fb002e001c0558ab506e200543ba86ed0d2a218443f804b113a0ea40fc884d0a0a20cc2b181a28097001c18e80c6808b08d40404039948600b4003803908422ad201cc18d007101060ec81e70c7e175c04182a50caa0b4a01cc205043a005c1ba80150eea1bb4003889710c209cc44e845f0ba900b6000898680430dec5448a96802f008400b80278dd2000400386d512d20132011c1d903ce020c2eb8448802f005c21a8007031a182c43f401d8d6e129a00bc0150eea290c1bf86ed0686005460e84c10eea00542a78a43040a001c2618ab5043a0dbc139889d004610d400b801d031a14f435b88df09be210a011c007002a1dd42618ab5040a0dbc198854f0d5e1a542e385fb114e119c5b5893d0a0a144c31c870b0046025c47f89051096212408e87870f7e2392011c2050b8e00541858199009e207c3af8a26803b1dd455a8015000e005c0c6816e802f078c0008015000e1dd410288c7058e0e8c2eb8a4100d2212c061830e8003063400a80010eea001c47080170dde007200bc00111c2001c00b801d9226237a00bc017002a00744b08204803b001c00e8ab507f6166a00ec015090e00040208205131e005e003887119b60eec00088e1000e130c55a8015090e010445788970eea336c05488df10c200543ba8271040900060c68cdb0002005c43880150eea1bb400e80d50a1e081434981cd0b4a2fe2000c01710e2005400e820500021c4c44b401d803a0086003832c803b005428787750d5e081434986ed003a1b2441f877d10662404457800110c2005c438889706e621b455a80210046007c02540238c9a005428787750d5e081434986ed0d9220fc41984c9107a1fbc0008373035a20e43e28c2f0e1e24dc48089030046280424184910d120fcc418805f075e2a8c10888dc8047193400a850f0eea1abc10286930dda1b2441f877d10da2ad441984c9107a1fbc0008373035a20e43e28c2f126e240c06180d917c6017a010c015107e20cc00b887109921dd441e87ef00020dcc28786ed035a081434988390f8a30bc41d87bd0ffe240443088af0d7e237c62285c706c6313c0cc8ad711fa2374060401d800e0cb400a801710e2132443088af0002143c3ba86ed040a225c1b980270c9a125c00e801f0046019c0104023915e005400b88710992225c0008373004e125c430864d003a00e4102801f0eea143c37686af0d26001c01087810f0a23cc48187ef0059008600389a90eea30cc011401d80020dcc3ba80150992143c3768007040a0074010865900a21c0423487810e561d5c02240278002005c43883730eea00542648861115e143c37686af0d7e081434988df188a043c2e3839515521e0439587eb108a20cc41c8027095e26441b187ff01b203243838ad70df1011657386cb077e011414040678f0223cc5b785990921012e003877518660d4c25b889c8073000400f80150a1e1dd437686af040a1a4c003884b108a1e1c4798903080e30cc01c402d880e00b401ccaa9112a0e842cc879508f61bf2010c00106e600542648775000e) (ReplayFast.packedGroup 6 0x36404a8897006a129c0378019021a210c1428377028a19bc05f8473013e064a00cc1e301d600640b3889d03260ea4226807310962c5c195878704a1005e06c84db03e200cc00b8737056600fc059824704060434143852302a2197c2c3403389b6036406580ff004a03142c38581062a11c432f855b007e020c130828680470054198864d0d5e33bc376802b041601d407b81e300460e6c50687770ee623bc65185130a0a24dc41c88cd1732153c660402380ea1bb4430827300462272015ccef0296056c41f877d0b7e00ac43f402d850a06c2015c32901b2025401a8033011e0a2c149886504ba01541f0808301d605b2009c01311c1007606c81b50b0211c4352401982d213f427f4013803a005452d8cef06821abc1cd80190416218444b8871066228343bd877911de1cc43b588390082237c016807500ae17b40378139004a1b3450984eb0a3e23342538627098a02f41b2802b020e0ebc1d8808b008e05fc05788ff00260b0202bc0d9041628343bc870900ae0364173806712ae2144084837708e202c404185230ab61512020c6af0dd6110a016c20b112e28343bc87090ef61cc43b98901066200b43768533008201bc50988cd094e046426289fd01860162020c0d90416010402bc87f02a2004402889b30cd9010606c806700d21fe4299803501ea255c4288109013a0ddc23880b100e6059c0c9402d8736082c44b8a0d11de20e406c864d0ee624dc19884870eee26bc5cc85ed0c1a00b43fc843109d613b4173810d14c632441d189aa805b23bc41c8773126e1abc5c28cc10a9e293200cc01d002a0e6c3578a5b19de225c43880190b9a23bc41c8a290082237c375802c8083173447788390ef61cc43b9890101a60e6c06585ed0d9a0214065802501b203fc19481050082233426784328083046430e80bc803300546778a5b003a225c198887110c20e6c35784870082237c3758603014e110c4d7887f04260884419883f107a03e404a80050efa1fbc0478b7d00ee18cc2ef85e7000e262419283e100ae006444e81651a8d015e5288467047e13cc390404194b6225c438839b019617b4020887f002216fc10b80510ef223bc3848839050626bc17e86ed0779010606c808f00d203fc35b803310e20ca4020898904ba0f1c14680570142026402682b7041101360b4819680830364047806901fe1adc01a833107361abc1f0809d02ce003444e83a900821bb43fc8a3303262334039809f13fa07a433987830a9618dc31040418d5e056c4198789126e28fa00ec8e1009a005452d8cef0d5e218446f889710e21bac198801d041604ec43f8041073a17344bc860f0eee23bc3958757108a147c285883916ea26bc3858051017a0e943f086510dbd0106089809d008201bc06b4041822604f404e87d50416225c00a80410a661fe4253819502be0332020c8df0dd6218413980411139035e25386b70255007600a8897009a237c375887114b633bc00e839d0b9a034c3bd88ef0e6220e44d785ed024a021643f80510e06293200ec04d11be1bac4388897002a296c00e808510fe004406b85ed02561adc09180ef07ca05cc250412382561adc2f683310ff20b2c44e884d003220ca077c87100a20cc446f8cef14a2119c20b8a750f421eac17e830b12021df45c9843a81af021443f801103ee005419888df0dd621c443086af19de121c02f814d07ca22740bc8391075207e400c87731066035c31e8b7d109a2dd4003841b0c02148446684ef0f7500661d48018810b002407c831d019205ba00ec897009a005452d809d01de048c09580850039048e0ae887f0022027400a812300be1f541f2817502f321c4028833111be1bac4308cef14a2119c0208417113a1e843d58391075209cc3c489370efa071c2e9415d81f202540ae87d482bf059c0af806b059a02c40418c09079905d629987f9032a03340b3815f00d602c431f8083054e0b42020c0410ba903be064808f016201a41f086b702ce03bc0ca873d0ff205ce15984e682df03e44c485bb1722157a0aec0ef021603e406480b1063a025435b8167032a07640f380570106097c146404d802a23840a5811301b201340338683002e082c52d86ed10c2225c1398075113a03bc0208022802b06343548014800323a4000415b8d22000201ac0350001055e2ac800082a3081c000414d8b8600020a5ca450001001e00383de828f27a4000413f926a000209ec243000104ee11b80008273115c00041378c560002098c241000104be33e8000825718b400041298fa60002093c447000104964418000824725fc0004113845e0002088c42d0001043e3b18000821b2a6c000410b8a760002084cca9000104164e380008203219c00040ff92e6000207ec183000103e61488000800b001400040f5882a0002078c4050001036611c800081a311b400040cb88b60002064c44b0001031e3868000818b34d400040c197ea000205dcce3000102e668e8000816f208c00040b3936a0002058c429000102b63148000815708f400040a98f620002052c0070e8d028e00385568137001c3d9409793da000204ac9b90001024e30c80008123185c000408f8b6a0002042c5ab00010206115800080ef0fd4000406f8b5a0002034c3f90001019e2d7800080bf16dc000404f86960002026c3f70001005655a801510e2))) (q (ReplayFast.packedGroup 6 0x64452849511be1bbc44b887114ae00b65858a4c8057000446384c70046225c55a833111120064452849511be1bbc457802b029221fc10b836f060e172c016851101c20e643ad8c1b19d228c43ab87eb108a1a0414184af129100b6369888d0159008601086d68057008c0008889156a0064452849511be225c463886110e2295c46d802d005621fc10b8971138900b61cc88d0805703e40158cab01220082015c0010dae003c0564023825e0062010c00100ce10fc0634019914a1dd400c8001118e225c52688e1115e2184099812910e1006e25b804480331dd400c887f112e2ad41b783310002231c470850f0dda006c0e8889711c21bb400c887f06de0004463850f115e2184011401b91c20004463850f10e20acc1ee4019812e1dd444b8ab5066203e400088c711c21a3c00c8a5700361b94070839d107e20e43be87c5069a082c2638c2707ca023a00dc8e10002231c00d860a8033238455a8001118e006400dc39b10f9006644b8ab511c21abc3768001118e2da4347850f024a17b436288390c161f1443888db0992309c1f2810a802f04dc36b813f087e050c1a9401580e6020c0b181968027028c3d7401182ca1092002c00102760c740028126801705a416581e703b2175c005400f83c205a4517400580520b52000c18d0d520004002800f110100160948004801f1dd40008ab50076237c2338015090e21dc44b88af10c21bbc00b80ad0026003c43f8011042e0dbc18382b3119a153c00c888b0cb618dc31c86050dae14046428cf30bd61fcc3f582950efa1db43af82bd14a616e4106817b0cee19ec39182e8801f000445280ad00262ad401d88df0dde0cc44578861002a03e403380b10566177c466800f0a9e130444e86bb07522a5c032884b109214543c787ef17ae0a5a00bc001156a00ec46f86ef08ce225c45780150a520acc466801710fe004418380191446196a00cc30706de085c260854f1026207c40e89010f9a24dc3af87ef0902067c211876e802f03e404a803f084e000455a803b11be1bbc1988015090e21dc002801704ba020424c808d0411005e4668427083e333c3ea816d0806287c0a78171113a1aec1d48020801f03e404a800501ea1b5c033852909360f8405881ed001d005609780018eea1aa44578000800b06343548004802714fc36c4005915e1dd400088810002229424a88df10e2225c09786ef000a25b40088373060e004c1058071074a0acc511875d0bca2332009c8a512da01442668373092a237c37782b3119a153c1ab80c302061c0c0e689ca800b0004452849511be1bbc4388897025e004c2438a57156a21dc0ff801501f2001410583450ee608fc1a14015956a237c438848710fe15cc0088217060e31e45118070800b1334452849511be1bbc07c8005015a0acc466823f023224c458587290b9e0e8c0d3889c802722bc35f87750003336c4708013002a33bc00b889711be1bac00d84db03e2006453e887f01f200043ef839d135e20cc49b802b005a18dc403889d006202040848ccf0fe2076c42f815701060c9c421403181f2001404785e700ee18ca016c0f9012a26243ea8ccf10be0482015c13b005500660f884db11be1bac00a833119de00641cd8603014e01044d7887f041620cc41f80f90fbe0014480877d011e31d403b80c30c6609942f389c28033136c46f86eb066200e41ce80190416044c3bb8501018900661ce86eb06621abc015887f114e00640618ccf0b8207dc3b988ef0f1220e44d78b7518d217b40a6889d07520a8200cc4db10c2076c095801900be02c4016850103f2012c44e402d818a0aac10483b9132500ae07c831d00320a2c0ed825d199d006e00b88df0dd6225c3578013002a33bc00d8a7d10fe03e4000802b02760e6c4d78833107a24dc3f7802d0a2e33cc1a1402d856600c453388cc8057237c07c80010dd61abc6778005011e01dc016839b0c6626bc21385e7106620f44c489370fde333c015803181f202544c487d50566233454b8999113a0e8c0b28384805b03e4305831d17260a2c113825f04ba0ae4466401b91be1bac00a833110c2006c1058075008209cc07b81e3022604f444e80890079006e46f86eb002a0cc4430812d19de121c00d839b0c06029c02089af10fe084c110883f107a03e404a80050efa1fbc04788f500ee030c31984270bce26243ea80af01ca00ae28b817719e60ad200dc6eb10c2006c28b802383f2190a00dc0f703c6182c00d8391113a00f415680930e4e05ac168401b90fe004423386eb06622184357812d090e008c4d789ff106620fc480877d0ebe0d1c47a820f04d6006a011c6eb10fe119c2f685f100be0f9401184c10685008e008833110c204b42438023106620fc41c89010efa1d7c3d2834711ea105c107826d0035008e0f180f710c21abc53689250a02328c043806d119a2fac44e811b075212d42c64019811e032405840178d5e004c00a8cef0682193406c8035112e0cc400b86ed004600ac53e820b10fe0344194810901020e6c05780eb003228a4419883f107a24dc3be87ef069a037406f802d02ee13ec21382b3068600fc1138b1f074618dc1c587ad050d00b628b86ed0d5e154c06284a7119a12e4037854f00620be42b4401981b2078c00c86b702720434016806680330acc466854f03c60424075832901a2) (q (ReplayFast.packedGroup 6 0x21c41b980070012003c00688e10dd622741d4833900b6180c005899709ea22ea004c8970002231c470868f000a21fc4388373000e13ac004800b001b043c001400b8b962384375889d07520ce435788af10c2016c301830701d22c4c45d8b2510661184235857d0c7224dc55f4009883e0004463800711be036406385ed00120acc03d40098026237c001841f000203640638025009e229400380050ff2286403c86670cbe0f4c4e1841f05ea098c0048014800f21c4002887f000623843578001118e1a3c4528897115e218400980070996002c28e80d5001e1bac00883e50222003436289a11aa100462e580d5099601441b984910f821f2c3e383630e1e1e9c36d827515ba3252007c0130002237c06c8139018e019c173846f028e10fc4c18a1a8017001443f8871000e2294001889706e623843578001118e1a3c00987f90016237c375835100360c1c301820b01760e94018891d0ead002e00080d90272030405c8028800f22940018871000a21fc47088970002231c45788610026107c27580070016237c0068603022204c417b8356801b172c37584cb01aa14741b986af0d1e1b1441a863116de20cc1f3872b102a21141b1802700c1002e00080d9009e030400680ba800f109c00d8169069e0d42002c097000723843578001118e1a3c44b88af10c22ad4198800510fe0dbc0058007113a0e441d480030dd6029c19a8a4b03f224043c481a30a120042001c87f002e225c1d4839106de0cc43578001118e1a3c4578861001e14740708591059e187c3b9877911de0954129801f0f121c2438a837b0bc205540ac80190542000c1f380630092086c37f4019842e054c30682bb008628b2007c8df027203640098001001e14dc063400f914a004c46f80d902720b9c43f86af0002231c3478897001e00fc080863706ee210c237814710d626a42a5826f0b7d005e44b83a907220dbc19886af0002231c457887111b62b6c5048c6f0ee61dec08b811512021e2439887a90f9206dc619837b003e132c4eb8135002e0f6c01b879b15ba1cd200bc4cb004606bc42940078026229455a889710fe0dbc00088c706621abc00386eb14961fe405385d4801f260c26a801c80172ad444b887f06de0cc43578001118e1a3c457886109d6003c44e83910752002c37580a7066a292c0fc89010f12068c008c5190b1a23bc48a8a828017225c44e8391083e21fc1b78001118e1a3c46f80d90022005c28e80e10016187a00bc013114a07c444b889d075213ac1b78001118e1a3c2938315119a11e400b85bf042e1dcc23e83371202218c14d829f0b1a029408e811b18f5005e06c802a8023225c1d48032801f2ad444b887f06de0cc435788a50002231c00980070dd6029c52587f90a4e01340b4806b0f85002e2f680c6800f229400980fa800b2ad447086af114a225c00088c7115e218400786eb0016001444e8391006a001c48f8907005d001e1d483910dd609a419886af0d1e008430180e9132e22ec419883f09ea06944808789126e1df438a833f0cea033c1a682210dee02d45128bd501361d4c20e40058dd6193407c8897156a0cc43578001118e1a3c4528861002600b40f880050c060e6c363883f10721df43b687c5005e005c00c85010a6e210c2ef803903ba233423c84bd092609ec45680e3000e07dc109820105820afc02e82fd032203f4008403981ce03cc08481be805f03e444b83310002231c347801301c2302c1a688cd04161354017807f015602da017c0f90c960a4c07880550e65005e00988a503e203e400c801701ce03cc084825d00fa262200bc1f10032077400b400582560012016c897156a0004463868f10e200b4301839b0d8e241c436402d82560492005c8e1001e1bac32680f9156a1abc00088a5083e109c017800b113a0e4401a802d0042229201ac89707522ad4019c001118e21c46378a4c805f2ad400088c70026149c070839d18162932005c427083e193407c800111c2002c016c633018d002e07c8ab5112e0004463801302760c74002800b16d2295c14981f1003201540c5400f914a003c07c801311be0ca40a38843027227aa007c013114a237c07c8329028e00040078025018d003e44b88a5001e22741d48ab511c2004c46f802d07360ca407c8001118e0acc466803f18de21c44ac802f125a0f2a007cab511c2004c46f802d073603e41948147112e0004463873710e221b43bd87c90566031c4668025179e003a018c0ed036500a60008067018e1a0c014853702ca065a016c0f90057000405440278d5e10642f886390cea036c36f83b10fcd008e1f68026804303e4000831d0276014c05b4019876a0c4200bc19502c202fc3258b17136d004e3ba8019112e000446388a5092a237c37780130252025c438887f06e620b400b802d1139005e4528017004202b40b489628043000446388a5025221c4264849511be1b5c28082b3119a11e467987d10281004e00c88a5092a237c37788970002231c4578861156a22241988023005622741c683a90d7600c4096801310fe0dbc4e485cb0ee6074c4808789126e16341bd8a97023d004e45280f90056227435d88970752008c1c68ab5066200044448019092a237c37788c7115e008405684eb0566233423c854f152e250442588450f1e1edc38a833f053e004a018c02b113a) (ReplayFast.packedGroup 1 0x18d0d521dd400080030026283c0004003815a1b4a000c0030252001443f8001118e238434788a5112e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375672 : (runProg 6 (evenMask 217) (s2375672,get4 s2375672 0) p2375672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h51 h60 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375672 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z830 1),(R Z1791 u51 51),Z2767⟩,⟨⟨(R u71 Z331 71),Z4000,(R u71 Z331 71),(R u71 Z331 71)⟩,Z995,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨Z484,Z1186,Z2329,Z3327⟩,⟨Z675,(R (R Z1494 u89 89) u94 94),(R Z2484 u128 128),Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,(R u101 Z1892 101),Z2792⟩,⟨⟨(R u71 Z365 71),(R Z4072 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z520,Z1222,Z2351,Z3397⟩,⟨(R u7 Z714 7),(R Z1521 u32 32),Z2563,Z3652⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,Z908,(R u101 Z1937 101),Z2839⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4134,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1101,(R u36 Z2228 36),Z3172⟩,⟨Z583,Z1288,Z2375,Z3456⟩,⟨(R u71 Z751 71),Z1588,(R Z2643 u113 113),Z3707⟩⟩,⟨⟨⟨Z264,(R Z3933 u60 60),Z264,Z264⟩,Z956,(R u36 Z2023 36),Z2889⟩,⟨⟨Z459,(R Z4165 u60 60),Z459,Z459⟩,(R u7 Z1145 7),(R Z2270 u100 100),(R Z3233 u59 59)⟩,⟨Z628,Z1358,Z2434,Z3524⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u89 89) u113 113),(R u36 Z1822 36),Z2771⟩,⟨⟨(R u7 Z337 7),Z4028,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1017 u92 92),Z2124,(R u57 Z2928 57)⟩,⟨Z488,Z1198,Z2335,Z3335⟩,⟨Z682,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2493 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,Z892,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨(R u71 Z369 71),Z4088,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,(R Z2169 u122 122),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z529,Z1226,Z2361,Z3432⟩,⟨(R u7 Z723 7),Z1566,Z2567,Z3658⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3885,(R u36 Z157 36),(R u36 Z157 36)⟩,Z912,(R u101 Z1941 101),Z2856⟩,⟨⟨Z444,Z4140,Z444,Z444⟩,Z1109,Z2236,Z3181⟩,⟨(R Z596 u92 92),Z1311,Z2380,Z3469⟩,⟨Z765,Z1595,(R u36 Z2663 36),Z3713⟩⟩,⟨⟨⟨Z285,Z3943,Z285,Z285⟩,Z970,(R u36 Z2029 36),Z2904⟩,⟨Z469,(R u71 Z1161 71),(R Z2275 u100 100),(R (R Z3261 u125 125) u128 128)⟩,⟨Z635,(R Z1366 u59 59),Z2456,Z3530⟩,⟨Z799,(R u36 Z1724 36),(R u101 Z2736 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,Z868,(R u36 Z1839 36),Z2780⟩,⟨⟨(R u7 Z342 7),Z4036,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1021 u92 92),Z2139,(R u57 Z2953 57)⟩,⟨Z493,Z1209,Z2342,Z3372⟩,⟨(R Z699 u94 94),Z1507,Z2544,Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z899,(R u37 Z1913 37),Z2802⟩,⟨⟨(R u1 Z389 1),(R Z4098 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1064,(R Z2193 u59 59),(R u57 Z3110 57)⟩,⟨Z548,(R u57 Z1239 57),Z2367,Z3437⟩,⟨(R u71 Z736 71),Z1572,(R (R Z2589 u113 113) u122 122),Z3666⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3905,(R u36 Z161 36),(R u36 Z161 36)⟩,Z917,(R u37 (R u7 Z1973 7) 37),Z2863⟩,⟨⟨Z451,(R Z4150 u60 60),Z451,Z451⟩,(R Z1124 u94 94),Z2252,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z600,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2392,Z3505⟩,⟨Z776,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2680,Z3719⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3957 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,Z976,Z2057,(R Z2909 u128 128)⟩,⟨Z476,(R u71 Z1169 71),(R u37 Z2285 37),Z3278⟩,⟨Z644,Z1397,Z2462,Z3550⟩,⟨Z803,Z1729,Z2755,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z877,(R u37 Z1885 37),Z2786⟩,⟨⟨(R u71 Z361 71),Z4051,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1027,Z2143,(R u123 (R u121 Z3026 121) 123)⟩,⟨Z503,Z1215,Z2346,Z3386⟩,⟨(R Z703 u94 94),Z1517,Z2553,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z904,(R u101 Z1932 101),Z2808⟩,⟨⟨Z410,(R Z4123 u51 51),Z410,Z410⟩,Z1076,Z2223,(R u57 Z3117 57)⟩,⟨Z569,(R u57 Z1248 57),Z2371,Z3446⟩,⟨(R u71 Z745 71),Z1583,(R Z2593 u122 122),Z3675⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3922,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z943 u51 51),(R u101 (R u71 Z1999 71) 101),Z2884⟩,⟨⟨Z455,(R (R Z4159 u51 51) u60 60),Z455,Z455⟩,(R u7 Z1135 7),Z2261,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z609,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2409,Z3510⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2691,Z3733⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3982,(R u71 Z320 71),(R u71 Z320 71)⟩,Z988,(R u57 Z2067 57),(R u57 Z2916 57)⟩,⟨Z480,(R u71 Z1175 71),(R u101 Z2304 101),Z3322⟩,⟨Z653,Z1469,Z2476,Z3568⟩,⟨(R u1 Z814 1),Z1758,Z2762,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),(R Z1813 u100 100),Z2768⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4012 u51 51),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z996,(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨Z485,Z1189,Z2330,Z3328⟩,⟨Z678,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2485 u128 128),Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,(R u101 Z1898 101),Z2793⟩,⟨⟨(R u71 Z366 71),(R (R Z4074 u32 32) u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z523,Z1223,Z2356,Z3401⟩,⟨(R u7 Z716 7),Z1553,Z2564,Z3653⟩⟩,⟨⟨⟨Z153,Z3881,Z153,Z153⟩,Z909,(R u101 Z1938 101),Z2841⟩,⟨⟨Z440,(R Z4135 u51 51),Z440,Z440⟩,Z1102,Z2230,Z3178⟩,⟨Z587,Z1305,Z2376,Z3458⟩,⟨Z758,Z1589,Z2647,Z3708⟩⟩,⟨⟨⟨Z265,(R Z3934 u60 60),Z265,Z265⟩,Z964,Z2025,Z2895⟩,⟨⟨Z460,(R Z4166 u60 60),Z460,Z460⟩,(R u7 Z1146 7),(R Z2271 u100 100),(R Z3234 u59 59)⟩,⟨Z629,(R Z1363 u59 59),Z2435,Z3525⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R u36 Z1830 36),Z2772⟩,⟨⟨(R u7 Z339 7),(R Z4029 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1018 u92 92),Z2126,(R (R u57 Z2929 57) u59 59)⟩,⟨Z489,Z1201,Z2339,Z3337⟩,⟨Z683,(R (R Z1499 u89 89) u125 125),(R u57 Z2497 57),Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,Z894,(R u37 Z1910 37),Z2797⟩,⟨⟨(R u71 Z370 71),(R Z4093 u51 51),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1056,Z2170,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z545,Z1227,Z2362,Z3433⟩,⟨(R u7 Z725 7),Z1568,Z2579,Z3660⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,Z913,Z1957,Z2858⟩,⟨⟨Z446,(R Z4142 u51 51),Z446,Z446⟩,Z1112,(R u36 Z2238 36),Z3182⟩,⟨(R Z597 u92 92),Z1312,Z2382,Z3472⟩,⟨Z769,Z1605,(R u36 Z2666 36),Z3715⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,Z971,(R u36 Z2030 36),(R Z2906 u128 128)⟩,⟨Z470,(R u71 Z1163 71),Z2276,Z3266⟩,⟨Z637,(R Z1367 u59 59),Z2458,Z3531⟩,⟨Z800,(R u36 Z1726 36),(R (R Z2748 u113 113) u125 125),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,Z869,(R u36 Z1842 36),Z2781⟩,⟨⟨(R u7 Z343 7),Z4037,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1022 u92 92),Z2140,(R u57 Z2954 57)⟩,⟨Z494,Z1210,Z2343,Z3382⟩,⟨Z700,Z1508,Z2547,Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z901,(R u37 Z1914 37),Z2803⟩,⟨⟨(R u1 Z392 1),Z4099,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1067,(R Z2194 u59 59),(R u57 Z3111 57)⟩,⟨Z549,(R u57 Z1242 57),Z2368,Z3439⟩,⟨(R u71 Z739 71),Z1580,(R Z2590 u113 113),Z3668⟩⟩,⟨⟨⟨Z181,Z3906,Z181,Z181⟩,Z919,(R u37 (R u7 Z1974 7) 37),Z2868⟩,⟨⟨Z452,(R Z4153 u51 51),Z452,Z452⟩,(R Z1126 u94 94),Z2253,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z602,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2394,Z3506⟩,⟨(R Z779 u32 32),(R (R Z1656 u94 94) u128 128),Z2684,Z3721⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,Z977,(R Z2058 u100 100),(R Z2910 u128 128)⟩,⟨Z477,(R u71 Z1171 71),(R u37 Z2287 37),Z3317⟩,⟨(R Z647 u69 69),Z1402,Z2465,Z3563⟩,⟨Z804,Z1732,Z2757,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z878,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨(R u71 Z362 71),(R Z4060 u51 51),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1028,Z2154,(R u123 (R u121 Z3027 121) 123)⟩,⟨Z509,Z1217,Z2347,Z3388⟩,⟨(R Z704 u94 94),Z1518,Z2557,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z905,(R u101 Z1933 101),Z2815⟩,⟨⟨(R u65 Z415 65),(R Z4126 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1080,Z2224,(R u57 Z3118 57)⟩,⟨Z570,(R u57 Z1250 57),Z2372,Z3447⟩,⟨(R u71 Z746 71),Z1584,(R u123 Z2625 123),Z3701⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3924,(R Z191 u100 100),(R Z191 u100 100)⟩,Z944,(R u101 (R u71 Z2000 71) 101),Z2885⟩,⟨⟨Z456,(R Z4160 u51 51),Z456,Z456⟩,(R u7 Z1137 7),Z2262,Z3211⟩,⟨(R Z621 u5 5),Z1341,Z2412,Z3512⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),(R Z2696 u100 100),Z3735⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3991,(R u71 Z321 71),(R u71 Z321 71)⟩,Z991,(R u57 Z2070 57),(R u57 Z2917 57)⟩,⟨Z481,Z1177,(R u101 Z2311 101),Z3323⟩,⟨Z657,Z1470,Z2479,Z3569⟩,⟨(R u1 Z817 1),(R Z1760 u100 100),Z2764,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),(R Z1814 u100 100),Z2769⟩,⟨⟨Z334,(R Z4014 u60 60),Z334,Z334⟩,Z999,Z2086,(R u57 Z2926 57)⟩,⟨Z486,Z1194,Z2332,Z3333⟩,⟨Z679,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2486 u128 128),Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,Z884,(R u101 Z1899 101),Z2794⟩,⟨⟨(R u71 Z367 71),(R (R Z4076 u32 32) u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1051,(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z525,Z1224,Z2358,Z3412⟩,⟨(R u7 Z720 7),Z1564,Z2565,Z3654⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,Z910,(R u101 Z1939 101),Z2845⟩,⟨⟨Z441,Z4136,Z441,Z441⟩,Z1103,(R u36 Z2232 36),Z3179⟩,⟨(R Z593 u92 92),Z1309,Z2377,Z3460⟩,⟨Z759,Z1590,(R u36 Z2659 36),Z3710⟩⟩,⟨⟨⟨Z267,Z3939,Z267,Z267⟩,Z966,Z2026,Z2898⟩,⟨Z462,(R u7 Z1148 7),(R Z2273 u100 100),(R Z3236 u59 59)⟩,⟨Z631,(R Z1364 u59 59),Z2439,Z3527⟩,⟨Z797,Z1712,(R u37 Z2719 37),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,(R u36 Z1832 36),Z2773⟩,⟨⟨(R u7 Z340 7),(R Z4031 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,Z2135,(R u57 Z2951 57)⟩,⟨Z490,(R Z1203 u32 32),Z2340,Z3338⟩,⟨Z685,Z1505,(R Z2511 u51 51),Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,Z895,(R u37 Z1911 37),Z2798⟩,⟨⟨Z386,(R Z4094 u51 51),Z386,Z386⟩,Z1058,Z2183,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨Z546,Z1228,Z2365,Z3434⟩,⟨Z728,Z1569,Z2586,Z3663⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3896,(R u36 Z159 36),(R u36 Z159 36)⟩,Z915,(R u37 (R u7 Z1962 7) 37),Z2859⟩,⟨⟨Z447,(R Z4144 u60 60),Z447,Z447⟩,Z1114,(R u36 Z2241 36),Z3183⟩,⟨(R Z598 u92 92),Z1313,Z2385,Z3500⟩,⟨Z771,(R (R Z1653 u92 92) u94 94),Z2674,Z3716⟩⟩,⟨⟨⟨Z290,Z3947,Z290,Z290⟩,Z973,Z2031,(R Z2907 u128 128)⟩,⟨Z472,(R u71 Z1165 71),(R u37 Z2278 37),Z3267⟩,⟨Z638,(R (R Z1388 u89 89) u92 92),Z2460,Z3534⟩,⟨Z801,(R u36 Z1727 36),Z2753,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,(R u36 Z1843 36),Z2783⟩,⟨⟨(R u7 Z344 7),(R Z4045 u51 51),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1023,Z2141,(R u57 Z2955 57)⟩,⟨Z496,Z1212,Z2344,Z3384⟩,⟨(R Z701 u94 94),Z1509,Z2548,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z902,(R u37 Z1915 37),Z2804⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),(R Z2195 u59 59),(R u57 Z3112 57)⟩,⟨Z552,(R u57 Z1244 57),Z2369,Z3443⟩,⟨(R u71 Z740 71),Z1581,(R (R Z2591 u113 113) u122 122),Z3670⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,Z922,(R u101 (R u71 Z1988 71) 101),Z2880⟩,⟨⟨Z453,(R Z4155 u60 60),Z453,Z453⟩,(R Z1128 u94 94),Z2256,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z605,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2401,Z3508⟩,⟨(R Z782 u32 32),(R (R Z1657 u92 92) u128 128),Z2686,Z3722⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3975 u51 51),(R Z298 u69 69),(R Z298 u69 69)⟩,Z979,(R Z2059 u100 100),(R Z2911 u128 128)⟩,⟨Z478,(R u71 Z1172 71),(R u37 Z2291 37),Z3319⟩,⟨(R Z651 u69 69),Z1408,Z2466,Z3564⟩,⟨Z806,Z1755,Z2758,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,Z879,(R u101 Z1890 101),Z2790⟩,⟨⟨(R u71 Z363 71),(R Z4062 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1030,Z2158,(R u123 (R u121 Z3028 121) 123)⟩,⟨Z512,Z1219,Z2348,Z3390⟩,⟨(R u7 Z710 7),Z1519,Z2560,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z906,(R u101 Z1934 101),(R Z2829 u51 51)⟩,⟨⟨(R u65 Z418 65),(R Z4127 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1097,(R u36 Z2225 36),(R u57 Z3124 57)⟩,⟨Z571,(R u57 Z1251 57),Z2373,Z3449⟩,⟨(R u71 Z748 71),Z1585,Z2627,Z3703⟩⟩,⟨⟨⟨Z247,(R Z3929 u51 51),Z247,Z247⟩,Z947,Z2011,Z2886⟩,⟨⟨Z457,(R Z4161 u51 51),Z457,Z457⟩,(R u7 Z1139 7),Z2265,Z3221⟩,⟨(R Z623 u5 5),Z1347,Z2415,Z3514⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R Z2699 u100 100),Z3739⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3994 u51 51),(R u71 Z327 71),(R u71 Z327 71)⟩,Z992,(R u57 Z2074 57),(R u57 Z2918 57)⟩,⟨Z482,Z1182,(R u101 Z2317 101),Z3324⟩,⟨Z665,Z1473,(R Z2482 u128 128),Z3570⟩,⟨(R u1 Z823 1),(R Z1761 u100 100),Z2765,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R u36 Z1819 36),Z2770⟩,⟨⟨(R u7 Z335 7),Z4025,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1015,Z2117,(R u57 Z2927 57)⟩,⟨Z487,Z1195,Z2333,Z3334⟩,⟨Z680,(R (R Z1497 u94 94) u125 125),(R Z2487 u128 128),Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,Z891,(R u101 Z1901 101),Z2795⟩,⟨⟨(R u71 Z368 71),Z4086,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1053,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z526,Z1225,Z2359,Z3424⟩,⟨(R u7 Z722 7),Z1565,Z2566,Z3656⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3883,(R u36 Z156 36),(R u36 Z156 36)⟩,Z911,(R u101 Z1940 101),Z2853⟩,⟨⟨Z443,(R Z4137 u60 60),Z443,Z443⟩,Z1105,(R u36 Z2234 36),Z3180⟩,⟨(R Z595 u92 92),Z1310,Z2379,Z3467⟩,⟨Z762,Z1594,Z2660,Z3712⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3941,(R Z269 u5 5),(R Z269 u5 5)⟩,Z969,(R u36 Z2028 36),Z2901⟩,⟨Z467,(R u7 Z1149 7),(R Z2274 u100 100),(R Z3237 u59 59)⟩,⟨Z632,(R Z1365 u59 59),Z2444,Z3528⟩,⟨Z798,(R u36 Z1723 36),(R u101 Z2729 101),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,Z866,(R u36 Z1834 36),Z2776⟩,⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1020 u92 92),Z2138,(R u57 Z2952 57)⟩,⟨Z492,(R Z1206 u32 32),Z2341,Z3339⟩,⟨Z687,Z1506,Z2541,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,(R u37 Z1912 37),Z2799⟩,⟨⟨Z387,(R Z4097 u60 60),Z387,Z387⟩,Z1060,(R Z2191 u59 59),(R u57 Z3106 57)⟩,⟨Z547,Z1231,Z2366,Z3436⟩,⟨(R u71 Z733 71),Z1571,(R (R Z2588 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3899,(R u36 Z160 36),(R u36 Z160 36)⟩,Z916,(R u37 (R u7 Z1971 7) 37),Z2862⟩,⟨⟨Z450,(R Z4148 u51 51),Z450,Z450⟩,(R Z1123 u94 94),Z2250,Z3184⟩,⟨Z599,Z1314,Z2388,Z3501⟩,⟨Z773,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2677,Z3718⟩⟩,⟨⟨⟨Z293,(R Z3955 u51 51),Z293,Z293⟩,Z974,Z2051,Z2908⟩,⟨Z473,(R u71 Z1167 71),(R u37 Z2281 37),Z3272⟩,⟨Z641,Z1396,Z2461,Z3545⟩,⟨Z802,(R u36 Z1728 36),Z2754,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z875,(R u36 Z1844 36),Z2784⟩,⟨⟨Z360,(R Z4047 u60 60),Z360,Z360⟩,Z1025,Z2142,(R u57 Z2956 57)⟩,⟨Z499,Z1213,Z2345,Z3385⟩,⟨(R Z702 u94 94),Z1510,Z2551,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z903,Z1931,Z2806⟩,⟨⟨(R u1 Z402 1),(R Z4122 u51 51),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1073 u69 69),(R Z2218 u105 105),(R u57 Z3116 57)⟩,⟨Z558,(R u57 Z1245 57),Z2370,Z3445⟩,⟨(R u71 Z742 71),Z1582,(R (R Z2592 u113 113) u122 122),Z3674⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3920,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z940 u51 51),(R u101 (R u71 Z1997 71) 101),Z2881⟩,⟨⟨Z454,(R Z4158 u51 51),Z454,Z454⟩,Z1129,Z2259,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z606,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2404,Z3509⟩,⟨Z785,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2688,Z3724⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3977 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z980,(R Z2060 u100 100),(R u57 Z2915 57)⟩,⟨Z479,(R u71 Z1174 71),Z2299,Z3321⟩,⟨Z652,Z1461,Z2472,Z3566⟩,⟨Z811,Z1757,Z2760,Z3771⟩⟩⟩,⟨⟨⟨⟨Z61,Z3832,Z61,Z61⟩,Z880,(R u101 Z1891 101),Z2791⟩,⟨⟨(R u71 Z364 71),Z4063,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1032,Z2161,(R u123 (R u121 Z3029 121) 123)⟩,⟨Z515,Z1221,Z2349,Z3394⟩,⟨(R u7 Z713 7),Z1520,Z2562,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z907,(R u101 Z1936 101),Z2833⟩,⟨⟨(R u65 Z424 65),Z4132,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1098,Z2227,Z3158⟩,⟨Z572,(R u57 Z1253 57),Z2374,Z3451⟩,⟨(R u71 Z749 71),Z1586,(R u123 Z2638 123),Z3706⟩⟩,⟨⟨⟨Z261,(R Z3930 u51 51),Z261,Z261⟩,Z950,(R u36 Z2022 36),Z2888⟩,⟨⟨Z458,(R Z4162 u60 60),Z458,Z458⟩,(R u7 Z1141 7),Z2268,(R Z3232 u59 59)⟩,⟨Z626,Z1355,Z2433,Z3515⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),Z2700,Z3746⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3996 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z994,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨Z483,Z1183,(R (R Z2325 u105 105) u125 125),Z3325⟩,⟨Z667,Z1487,Z2483,Z3572⟩,⟨(R u1 Z827 1),Z1765,Z2766,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375672 ok2375672)
