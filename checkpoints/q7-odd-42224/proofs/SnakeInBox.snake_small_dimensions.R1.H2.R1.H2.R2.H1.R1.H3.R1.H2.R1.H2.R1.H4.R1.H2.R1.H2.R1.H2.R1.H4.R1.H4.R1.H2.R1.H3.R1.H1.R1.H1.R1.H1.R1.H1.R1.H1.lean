import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2264141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (lf 53330676293649) (lf 34638576115739) (lf 123709890977949)) (node (node (lf 95118293049477) (lf 3195197) (lf 95118293049477) (lf 95118293049477)) (lf 96218610196643) (lf 105015911309471) (lf 7315726405)) (node (node (lf 47830433718291) (lf 3457381) (lf 47830433718291) (lf 47830433718291)) (lf 102816082649251) (lf 57729796874309) (lf 892973)) (node (node (lf 120409073901723) (lf 1409068) (lf 120409073901723) (lf 120409073901723)) (lf 35737416572945) (lf 679955) (lf 7315628093))) (node (node (node (lf 4630814725) (lf 3391773) (lf 4630814725) (lf 4630814725)) (lf 106113677861009) (lf 33539064438813) (lf 12913153249393756520478)) (node (node (lf 5435957261) (lf 3227975) (lf 5435957261) (lf 5435957261)) (lf 31338833174565) (lf 35738356162593) (lf 130857454854342)) (node (node (lf 118209782145171) (lf 3342703) (lf 118209782145171) (lf 118209782145171)) (lf 90673421238057828838834188) (lf 8560226109437932765320) (lf 69826438324327)) (node (lf 121506840682651) (lf 106114751766673) (lf 1540282755446358038) (lf 140203773386943))) (node (node (node (lf 40133852209157) (lf 3326247) (lf 40133852209157) (lf 40133852209157)) (lf 11476967587) (lf 106115557073053) (lf 1585320401457348688)) (node (node (lf 7674638256168252833928) (lf 3244369) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 89464347826477860678582308) (lf 1153027620231151776) (lf 62129453998121)) (node (node (lf 10330320810210796666888) (lf 3375485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3288719403) (lf 14027432133) (lf 1974385)) (node (lf 2080595991) (lf 11289668611578869858322) (lf 123709622395033) (lf 3195139))) (node (node (node (lf 756688309946753156) (lf 3178801) (lf 756688309946753156) (lf 756688309946753156)) (lf 95119098552453) (lf 69823216705583) (lf 9445746397716005191888)) (node (node (lf 15944596496389) (lf 3490139) (lf 15944596496389) (lf 15944596496389)) (lf 32438747504683) (lf 13691822212) (lf 16040960235)) (node (node (lf 972865490711117960) (lf 1245208) (lf 972865490711117960) (lf 972865490711117960)) (lf 16040452267) (lf 53331750363153) (lf 132507057856721)) (node (lf 14966841503) (lf 11437260579666835849238) (lf 1810525) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 1204357) (lf 1204357)) (lf 88521357631641) (lf 11584825526706189451290) (lf 121510666272924)) (node (node (lf 918828892453707908) (lf 3277119) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338443943) (lf 140200551833775) (lf 1603340847951921188)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 1053944579064422562) (lf 12101532526851584983048) (lf 132507057627309)) (node (node (lf 981886983952621714) (lf 117660227125306) (lf 981886983952621714) (lf 981886983952621714)) (lf 91880723694654925561987088) (lf 6241804309) (lf 208914457788476))) (node (node (node (lf 11074084997) (lf 3244321) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 4362575917) (lf 123710025195735)) (node (node (lf 5436088337) (lf 3424585) (lf 5436088337) (lf 5436088337)) (lf 57727649128487) (lf 96716463925156082222497824) (lf 1071984270166769830)) (node (node (lf 963870386419859607) (lf 3457393) (lf 963870386419859607) (lf 963870386419859607)) (lf 103915460059301) (lf 876635) (lf 13503584177088541540398)) (node (lf 121506572181645) (lf 132504104607913) (lf 122610110881943) (lf 1153061708313116862))) (node (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (lf 24741763391523) (lf 35738356244535) (lf 123710025212121)) (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (lf 89464347826477860678565896) (lf 1613893) (lf 132506789159081)) (node (node (lf 10330428900450345582600) (lf 3473789) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3154468903) (lf 15906480325) (lf 62129722499121)) (node (lf 6375596055) (lf 1351829) (lf 123159866572952) (lf 3285391))) (node (node (node (lf 24740152582149) (lf 3359031) (lf 24740152582149) (lf 24740152582149)) (lf 1368103) (lf 96114251527134608588390430) (lf 9445746397715736690848)) (node (node (lf 10182728842672787832836) (lf 3277151) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 32438747488291) (lf 179227241021511) (lf 1941613)) (node (node (lf 50031738724379) (lf 123155772080156) (lf 50031738724379) (lf 50031738724379)) (lf 8781505959783715651750) (lf 12396716465226405969936) (lf 132507057660081)) (node (lf 35736342749209) (lf 12752183462) (lf 761947) (lf 3244301)))) (node (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (lf 123705863954585) (lf 104466222637210) (lf 69825498701915)) (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (lf 127005875298467) (lf 9371810785588483047582) (lf 1892455)) (node (node (lf 87421443301523) (lf 3539303) (lf 87421443301523) (lf 87421443301523)) (lf 59926672416811) (lf 114912455614601) (lf 131957301805228)) (node (node (lf 51131384602653) (lf 131954818023496) (lf 51131384602653) (lf 51131384602653)) (lf 106114751783085) (lf 186923151409172) (lf 210015244632158))) (node (node (node (lf 13221601413) (lf 3391779) (lf 13221601413) (lf 13221601413)) (lf 2617548835) (lf 12953559227) (lf 140202833862815)) (node (node (lf 11879456909) (lf 3162443) (lf 11879456909) (lf 11879456909)) (lf 26940786647049) (lf 11806208975238511067168) (lf 7047274569)) (node (node (lf 13745439023113) (lf 3391859) (lf 13745439023113) (lf 13745439023113)) (lf 130303739076749) (lf 1925339) (lf 140203907735783)) (node (lf 8117414157133615939724) (lf 8855234388183685070992) (lf 999917878962077846) (lf 141304358772929))) (node (node (node (lf 110510650499205) (lf 3244331) (lf 110510650499205) (lf 110510650499205)) (lf 3020234789) (lf 35738356211759) (lf 123710025179345)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 97318121824393) (lf 4899512325) (lf 1925227)) (node (node (lf 88520954929289) (lf 3383707) (lf 88520954929289) (lf 88520954929289)) (lf 7449468967) (lf 15906480269) (lf 13577312604388730732592)) (node (lf 10805829783) (lf 34638441930775) (lf 6241869851) (lf 3424517))) (node (node (node (lf 42334217805837) (lf 3506487) (lf 42334217805837) (lf 42334217805837)) (lf 56628003282983) (lf 106115691405471) (lf 811043)) (node (node (lf 86321931657349) (lf 3408225) (lf 86321931657349) (lf 86321931657349)) (lf 10994736874783114616866) (lf 15436677319) (lf 7315742765)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737416622121) (lf 132505178579089) (lf 8892402629997261095088)) (node (lf 35736342732825) (lf 104465886920854) (lf 6510321693) (lf 3244303)))) (node (node (node (node (lf 2483134469) (lf 3244315) (lf 2483134469) (lf 2483134469)) (lf 123705863938201) (lf 1548349) (lf 69825498701855)) (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (lf 1035927981531660455) (lf 35738356260913) (lf 13208364209916567371814)) (node (node (lf 118208171548823) (lf 3211631) (lf 118208171548823) (lf 118208171548823)) (lf 59927477723173) (lf 128107132035269) (lf 62129856929839)) (node (node (lf 85837127663780156267462668) (lf 131956831289446) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 132504104607919) (lf 1761367) (lf 1720444884026638398))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3422904355) (lf 12685107357) (lf 1144037465621479582)) (node (node (lf 14026940553) (lf 3293515) (lf 14026940553) (lf 14026940553)) (lf 57728186064937) (lf 141300197744817) (lf 57731273269289)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (lf 8707709976289488486540) (lf 7315529805) (lf 140203773452463)) (node (lf 2214846491) (lf 3691405347) (lf 122060220711062) (lf 141304291655872))) (node (node (node (lf 92919001391241) (lf 3391789) (lf 92919001391241) (lf 92919001391241)) (lf 95119098552483) (lf 69823350956063) (lf 141302345474265)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 1044928033423917192) (lf 5167947781) (lf 7449960547)) (node (node (lf 720660063086346376) (lf 3506559) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819243183) (lf 62127843418185) (lf 141303419363561)) (node (lf 12819095707) (lf 93694038668630720082395158) (lf 14967087323) (lf 3522821))) (node (node (node (lf 95117487743109) (lf 3359035) (lf 95117487743109) (lf 95117487743109)) (lf 56628540203047) (lf 140200686117047) (lf 7315726435)) (node (node (lf 702645114753925252) (lf 3539297) (lf 702645114753925252) (lf 702645114753925252)) (lf 102816082665643) (lf 40136939708425) (lf 7584194605)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 62125695672361) (lf 132506252353681) (lf 811091)) (node (lf 53330676293661) (lf 35737953443865) (lf 761933) (lf 3358995))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 286725) (lf 286725)) (lf 87046200935750735069642768) (lf 11584834534455804051498) (lf 123709890863261)) (node (node (lf 112711552966797) (lf 3244349) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707747) (lf 140200551866551) (lf 7046996005)) (node (node (lf 30238650343447) (lf 3506533) (lf 30238650343447) (lf 30238650343447)) (lf 129205167022243) (lf 44535120437257) (lf 7315497005)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (lf 62126769446953) (lf 6107619411) (lf 25502253148))) (node (node (node (lf 78582687194285503361908741) (lf 3522845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123705863905425) (lf 4094124077) (lf 12913288357932669026334)) (node (node (lf 2214731785) (lf 3342663) (lf 2214731785) (lf 2214731785)) (lf 57727112241189) (lf 35738222010417) (lf 130857454854310)) (node (node (lf 118209782210711) (lf 3375473) (lf 118209782210711) (lf 118209782210711)) (lf 90673421238059478307602444) (lf 8560262138234951729288) (lf 69826438324271)) (node (lf 86322065875085) (lf 132504104607917) (lf 1540278906820018198) (lf 140754603065566))) (node (node (node (lf 22541666230281) (lf 3375401) (lf 22541666230281) (lf 22541666230281)) (lf 11476983971) (lf 12684992669) (lf 12986944728738600452128)) (node (node (lf 1204243) (lf 3293521) (lf 1204243) (lf 1204243)) (lf 89464347790445215167578120) (lf 9445602264933595480224) (lf 132506789404873)) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3288719399) (lf 14832771277) (lf 62129856946257)) (node (lf 4228112411) (lf 12684927125) (lf 123159866687688) (lf 3227907))) (node (node (node (lf 900803498022609028) (lf 3211569) (lf 900803498022609028) (lf 900803498022609028)) (lf 11342749829) (lf 69823216705567) (lf 8302034753247350751392)) (node (node (lf 1946361877) (lf 3162463) (lf 1946361877) (lf 1946361877)) (lf 32438613270563) (lf 1630279) (lf 15906726059)) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (lf 12819226791) (lf 62127843385361) (lf 132507057856689)) (node (lf 1318945) (lf 11437260579116744491030) (lf 6510321755) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (lf 106113677910173) (lf 11584834533905444192282) (lf 123160135041180)) (node (node (lf 253969) (lf 3326271) (lf 253969) (lf 253969)) (lf 127005875314855) (lf 140200551833759) (lf 1603338648525766692)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 1417261) (lf 12101532530700077023240) (lf 131957302051020)) (node (node (lf 1286173) (lf 1523770) (lf 1286173) (lf 1286173)) (lf 91882494582086001678942224) (lf 5570600981) (lf 208914457788476))) (node (node (node (lf 13221568645) (lf 3277089) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 4362575901) (lf 140202833862875)) (node (node (lf 5436219409) (lf 3457353) (lf 5436219409) (lf 5436219409)) (lf 57728185999399) (lf 11806208975238779568176) (lf 130857387475110)) (node (node (lf 963870386419851410) (lf 3482023) (lf 963870386419851410) (lf 963870386419851410)) (lf 95119232770189) (lf 181426532859980) (lf 13503584176538450182190)) (node (lf 6936696433977169445004) (lf 132503030800529) (lf 119311441649815) (lf 140203706269886))) (node (node (node (lf 9740205143287027277828) (lf 3506473) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 2751766563) (lf 35738356244527) (lf 123710025212113)) (node (node (lf 3422740499) (lf 3424597) (lf 3422740499) (lf 3422740499)) (lf 97318121824421) (lf 5167980613) (lf 131957033582792)) (node (node (lf 88520954929301) (lf 3506557) (lf 88520954929301) (lf 88520954929301)) (lf 4228243499) (lf 13758931085) (lf 13577312605488510992464)) (node (lf 6375858207) (lf 12617810068) (lf 1794139) (lf 3293443))) (node (node (node (lf 24740957921293) (lf 3408183) (lf 24740957921293) (lf 24740957921293)) (lf 30239321546787) (lf 96114251522628260181950494) (lf 9445746396616225063072)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (lf 58827026554915) (lf 179227241136199) (lf 7584194667)) (node (node (lf 50029859659795) (lf 131951865233436) (lf 50029859659795) (lf 50029859659795)) (lf 1450033) (lf 132505178579145) (lf 141303419117745)) (node (lf 53328528793625) (lf 12752183446) (lf 6241869853) (lf 3326221)))) (node (node (node (node (lf 872488965) (lf 3490073) (lf 872488965) (lf 872488965)) (lf 123708011454623) (lf 855787295844155546) (lf 53332690034719)) (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (lf 127005875364007) (lf 9371806279240076607646) (lf 61029942616135)) (node (node (lf 100615582834835) (lf 3359083) (lf 100615582834835) (lf 100615582834835)) (lf 59926403964965) (lf 128107668906183) (lf 1957999)) (node (node (lf 85837127537679366701088780) (lf 1638472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 132503030849709) (lf 186922480205844) (lf 210015244632126))) (node (node (node (lf 11074183301) (lf 3457315) (lf 11074183301) (lf 11074183301)) (lf 2885984291) (lf 106115557187757) (lf 140202699612375)) (node (node (lf 14026940557) (lf 3195211) (lf 14026940557) (lf 14026940557)) (lf 57727649128485) (lf 11806208974138999439392) (lf 7047274537)) (node (node (lf 31337759301653) (lf 3424627) (lf 31337759301653) (lf 31337759301653)) (lf 6936768500368374268044) (lf 15705260236) (lf 132507192058031)) (node (lf 8117414155484147122316) (lf 8855301943827497320592) (lf 122060287959190) (lf 141303419248833))) (node (node (node (lf 92919001325701) (lf 3309867) (lf 92919001325701) (lf 92919001325701)) (lf 2751766533) (lf 35738356211743) (lf 123710025113761)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 97318121808009) (lf 4899512325) (lf 7449976939)) (node (node (lf 119307817394327) (lf 3408255) (lf 119307817394327) (lf 119307817394327)) (lf 7449600047) (lf 8707854109071898083468) (lf 132507192107241)) (node (lf 12819112095) (lf 34638307680279) (lf 6376087579) (lf 3449251))) (node (node (node (lf 9887797112474236461060) (lf 3522871) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540153895) (lf 140200686117051) (lf 7181492323)) (node (node (lf 10537345173) (lf 3440993) (lf 10537345173) (lf 10537345173)) (lf 10994736881380318609451) (lf 15436792007) (lf 7315742765)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 62126769446959) (lf 132506252353737) (lf 9445818464107209818288)) (node (lf 53328528777241) (lf 35737953558569) (lf 6510321741) (lf 3260687)))) (node (node (node (node (lf 4630618117) (lf 3277083) (lf 4630618117) (lf 4630618117)) (lf 106113677893777) (lf 35738222026797) (lf 69825364451415)) (node (node (lf 1140957193) (lf 3547567) (lf 1140957193) (lf 1140957193)) (lf 1035927981531652258) (lf 35738356260897) (lf 13208337187768711561254)) (node (node (lf 118209782161559) (lf 3244399) (lf 118209782161559) (lf 118209782161559)) (lf 90673421238059478307651620) (lf 128107668906181) (lf 69826572574823)) (node (node (lf 85837127663781805736230924) (lf 1884262) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106114751766697) (lf 52232641372183) (lf 141304358887647))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (lf 6644129827) (lf 103916399599773) (lf 1144036915530088606)) (node (node (lf 11879587985) (lf 3342667) (lf 11879587985) (lf 11879587985)) (lf 57727649128457) (lf 141300197744801) (lf 7584161865)) (node (node (lf 31338296188949) (lf 3449251) (lf 31338296188949) (lf 31338296188949)) (lf 8707709974640019669132) (lf 5436448781) (lf 1080995317913796782)) (node (lf 2214846487) (lf 3691405331) (lf 123709622509769) (lf 141303352131776))) (node (node (node (lf 110511187435657) (lf 3440941) (lf 110511187435657) (lf 110511187435657)) (lf 11342749859) (lf 34638576148527) (lf 123709890961569)) (node (node (lf 15944596496403) (lf 3539287) (lf 15944596496403) (lf 15944596496403)) (lf 1044931881915957384) (lf 565253) (lf 7449960491)) (node (node (lf 972865490711134356) (lf 3539327) (lf 972865490711134356) (lf 972865490711134356)) (lf 16040468655) (lf 62128917192781) (lf 141303419363537)) (node (lf 14966579355) (lf 11437260579666835947558) (lf 14832853147) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3391803) (lf 95118293082253) (lf 95118293082253)) (lf 10846928735012546469922) (lf 140200686117039) (lf 7047241797)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 102815948431523) (lf 57729796874311) (lf 7584194637)) (node (node (lf 120407060603027) (lf 100067101294636) (lf 120407060603027) (lf 120407060603027)) (lf 35737416605713) (lf 1008921229187940496) (lf 811059)) (node (lf 35736342700049) (lf 1405154423445192728) (lf 6241755165) (lf 3424531))))) (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (lf 87046201075363972919820304) (lf 11584834534455804051482) (lf 123160135155916)) (node (node (lf 918820095555379332) (lf 3277117) (lf 918820095555379332) (lf 918820095555379332)) (lf 127004935774371) (lf 140200551866543) (lf 7315431461)) (node (node (lf 47830836387863) (lf 3539301) (lf 47830836387863) (lf 47830836387863)) (lf 1053937981860438178) (lf 57729796874249) (lf 7315497005)) (node (node (lf 981871590655615122) (lf 1490998) (lf 981871590655615122) (lf 981871590655615122)) (lf 62125695639569) (lf 5839151123) (lf 25502253116))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (lf 123708011454617) (lf 4094124061) (lf 12913288357932668993566)) (node (node (lf 5435957257) (lf 3375433) (lf 5435957257) (lf 5435957257)) (lf 31339370061863) (lf 35738222010401) (lf 1071984270166769830)) (node (node (lf 819742003801809042) (lf 3408241) (lf 819742003801809042) (lf 819742003801809042)) (lf 97318390292645) (lf 8560262142083443769480) (lf 69826438291503)) (node (lf 121506572230797) (lf 132503030833297) (lf 1540282755446259734) (lf 140754603065534))) (node (node (node (lf 40133852274697) (lf 3408169) (lf 40133852274697) (lf 40133852274697)) (lf 93469629776035) (lf 864795044787617948) (lf 1585320401457348640)) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (lf 89464347826474012186542088) (lf 1153027620231053472) (lf 132506789404841)) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4228259887) (lf 15906513101) (lf 62129856913489)) (node (lf 6375596059) (lf 1548453) (lf 123159866687640) (lf 3252619))) (node (node (node (lf 900812294115631236) (lf 3309873) (lf 900812294115631236) (lf 900812294115631236)) (lf 11611185285) (lf 69823216672815) (lf 9445746397716005191840)) (node (node (lf 1677893637) (lf 3211615) (lf 1677893637) (lf 1677893637)) (lf 58826892337187) (lf 56630687899719) (lf 16040943787)) (node (node (lf 32437673631771) (lf 100066027552796) (lf 32437673631771) (lf 32437673631771)) (lf 16040452263) (lf 62128917192721) (lf 141303419347153)) (node (lf 18144022470681) (lf 105015642742935) (lf 6510321755) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 105015911211163) (lf 1826911)) (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (lf 100617059360931) (lf 7084410014100092207262) (lf 1603340847549022244)) (node (node (lf 10256777031044749778962) (lf 3457383) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 26941055131685) (lf 12101532530700077006856) (lf 131957302050988)) (node (node (lf 18143888187405) (lf 1572928) (lf 18143888187405) (lf 18143888187405)) (lf 91882494649641645491191824) (lf 6241689621) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3326241) (lf 10000375941) (lf 10000375941)) (lf 8265006124671624741008) (lf 4094009373) (lf 140202833862871)) (node (node (lf 9731940489) (lf 3490121) (lf 9731940489) (lf 9731940489)) (lf 57727112241161) (lf 11806208975238779568160) (lf 1908841)) (node (node (lf 1253401) (lf 3539313) (lf 1253401) (lf 1253401)) (lf 130303739125925) (lf 1794253) (lf 132507192090855)) (node (lf 8117288054694580748428) (lf 132504104607889) (lf 122609976533143) (lf 141304358904033))) (node (node (node (lf 9740205152083120300036) (lf 3522857) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 3020202019) (lf 35738356244511) (lf 141302345490653)) (node (node (lf 5570224147) (lf 3473749) (lf 5570224147) (lf 5570224147)) (lf 92919941079177) (lf 5167980613) (lf 128108541313192)) (node (node (lf 84122774184073) (lf 3539325) (lf 84122774184073) (lf 84122774184073)) (lf 7449468971) (lf 15906611405) (lf 13577312605488510992432)) (node (lf 86441664369572614550798358) (lf 1499191) (lf 6376104027) (lf 3326211))) (node (node (node (lf 24740957888517) (lf 3424567) (lf 24740957888517) (lf 24740957888517)) (lf 56627600613411) (lf 106115691405495) (lf 843875)) (node (node (lf 10268876947) (lf 3342687) (lf 10268876947) (lf 10268876947)) (lf 58827831894059) (lf 127008023060679) (lf 7584194667)) (node (node (lf 50031738707987) (lf 1277980) (lf 50031738707987) (lf 50031738707987)) (lf 26941189365801) (lf 132506252353741) (lf 9445818464107210014928)) (node (lf 53330676293663) (lf 12282282134) (lf 6510321741) (lf 3162383)))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (lf 88521223381137) (lf 103366643761306) (lf 69825498701911)) (node (node (lf 1433759) (lf 3473729) (lf 1433759) (lf 1433759)) (lf 819750800968704162) (lf 1581121) (lf 61029808136231)) (node (node (lf 118207768879251) (lf 3457387) (lf 118207768879251) (lf 118207768879251)) (lf 33538393350181) (lf 119310502125705) (lf 62129856929895)) (node (node (lf 85837127663781805736280084) (lf 1753174) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106114751783081) (lf 1531274456344330260) (lf 210015244501054))) (node (node (node (lf 13221666949) (lf 3522851) (lf 13221666949) (lf 13221666949)) (lf 2886000675) (lf 106115557187741) (lf 140202699579551)) (node (node (lf 10805715081) (lf 3244363) (lf 10805715081) (lf 10805715081)) (lf 57728185999397) (lf 106115691421873) (lf 62129454243913)) (node (node (lf 18143619768329) (lf 3506547) (lf 18143619768329) (lf 18143619768329)) (lf 8707709976289488486564) (lf 5436448837) (lf 140203907735727)) (node (lf 8117414157133615890572) (lf 8855301943827497287824) (lf 118761685827734) (lf 141304291786976))) (node (node (node (lf 110511187370117) (lf 3326251) (lf 110511187370117) (lf 110511187370117)) (lf 3020201989) (lf 69823350956087) (lf 141302345490593)) (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 792726454291169416) (lf 630853) (lf 7315742819)) (node (node (lf 119307280507017) (lf 3441023) (lf 119307280507017) (lf 119307280507017)) (lf 11879702699) (lf 1712209) (lf 141303419363565)) (node (lf 14966595743) (lf 30239992635415) (lf 6107586587) (lf 3482023))) (node (node (node (lf 9887797121270329483268) (lf 3277113) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239724199971) (lf 106115691372719) (lf 6913024035)) (node (node (lf 10268876933) (lf 3490145) (lf 10268876933) (lf 10268876933)) (lf 10994736881380318601250) (lf 1646665) (lf 925805)) (node (node (lf 87421711769747) (lf 131952670539816) (lf 87421711769747) (lf 87421711769747)) (lf 35737416605737) (lf 123709085524113) (lf 9445818464106941382832)) (node (lf 35736342732817) (lf 35737953558553) (lf 53332555702301) (lf 3293455)))) (node (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 35738222026781) (lf 69825364451359)) (node (node (lf 2214731789) (lf 3162439) (lf 2214731789) (lf 2214731789)) (lf 1384489) (lf 35738356228145) (lf 13208364209916567142438)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (lf 90673421184014633310388236) (lf 8560262142083443769540) (lf 62129856897071)) (node (node (lf 88521223397525) (lf 1966192) (lf 88521223397525) (lf 88521223397525)) (lf 97318390276241) (lf 1540282755446358086) (lf 141304358887615))) (node (node (node (lf 13745036271621) (lf 3260711) (lf 13745036271621) (lf 13745036271621)) (lf 87650737709102135901454371) (lf 12953559213) (lf 1843297)) (node (node (lf 14027071633) (lf 3178833) (lf 14027071633) (lf 14027071633)) (lf 57728185999369) (lf 869299194305052832) (lf 7584161833)) (node (node (lf 31337759285257) (lf 3187075) (lf 31337759285257) (lf 31337759285257)) (lf 8707709976289488437388) (lf 6241755205) (lf 1144046262788374702)) (node (lf 4228128799) (lf 3959840803) (lf 123709622509721) (lf 3162371))) (node (node (node (lf 110512261177481) (lf 3457325) (lf 110512261177481) (lf 110512261177481)) (lf 11611185315) (lf 34638576148511) (lf 123709890896033)) (node (node (lf 1677893651) (lf 3359067) (lf 1677893651) (lf 1677893651)) (lf 1044931881915941000) (lf 112713432342661) (lf 7181459499)) (node (node (lf 972861642219094152) (lf 102264782405656) (lf 972861642219094152) (lf 972861642219094152)) (lf 11745452199) (lf 53331750395921) (lf 141303419363505)) (node (lf 12819095703) (lf 11437260579666835947542) (lf 14967070875) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 3440955) (lf 112710479126669) (lf 112710479126669)) (lf 10847144907794660253730) (lf 140200686117023) (lf 7315677253)) (node (node (lf 17044108140563) (lf 3391845) (lf 17044108140563) (lf 17044108140563)) (lf 129204227498147) (lf 44535120453641) (lf 7584194605)) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (lf 62126769446957) (lf 712787) (lf 679987)) (node (lf 53328528744465) (lf 1531963) (lf 761885) (lf 3490067))))) (node (node (node (node (node (lf 141839281831940) (lf 3277079) (lf 141839281831940) (lf 141839281831940)) (lf 87046201075363972919787536) (lf 11584834534455803985946) (lf 123160135155868)) (node (node (lf 918828891648401540) (lf 3326269) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059377319) (lf 140200551866527) (lf 1603340847951921220)) (node (node (lf 47832447000599) (lf 3359079) (lf 47832447000599) (lf 47832447000599)) (lf 1053944579064430763) (lf 12101532530700077023300) (lf 132507057873069)) (node (node (lf 981886983952629915) (lf 105565599039546) (lf 981886983952629915) (lf 981886983952629915)) (lf 62126769446929) (lf 6241804357) (lf 25502122044))) (node (node (node (lf 10000343173) (lf 3178785) (lf 10000343173) (lf 10000343173)) (lf 123708011454609) (lf 35738221912093) (lf 12913288357382577635358)) (node (node (lf 3288604689) (lf 3408201) (lf 3288604689) (lf 3288604689)) (lf 26940786663433) (lf 35738221944865) (lf 127558852591782)) (node (node (lf 963857191877664914) (lf 3441009) (lf 963857191877664914) (lf 963857191877664914)) (lf 103915728511147) (lf 8560262142083443753096) (lf 13503521126143666995246)) (node (lf 88521223348365) (lf 106114751733905) (lf 12617996332616565440534) (lf 140754602934462))) (node (node (node (lf 40134926016521) (lf 3424553) (lf 40134926016521) (lf 40134926016521)) (lf 1351717) (lf 1564735) (lf 1585320401323032608)) (node (node (lf 1812111379) (lf 3375445) (lf 1812111379) (lf 1812111379)) (lf 89464347826477860678582280) (lf 1153027620096835744) (lf 128108608430249)) (node (node (lf 10330428900450345598984) (lf 3441021) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7449485359) (lf 14832738501) (lf 62129856716849)) (node (lf 4228112407) (lf 1548437) (lf 119311374549144) (lf 3260675))) (node (node (node (lf 1155085) (lf 3277107) (lf 1155085) (lf 1155085)) (lf 774711505958748292) (lf 69823216672799) (lf 9445746397716005126304)) (node (node (lf 1946329093) (lf 3244383) (lf 1946329093) (lf 1946329093)) (lf 58827831877675) (lf 179226167279687) (lf 130857723322538)) (node (node (lf 32437539397651) (lf 117658213859356) (lf 32437539397651) (lf 32437539397651)) (lf 16040583343) (lf 12396644407632368042000) (lf 141303419347121)) (node (lf 35736342749213) (lf 104465886920854) (lf 53332555816989) (lf 3195149)))) (node (node (node (node (lf 10872832132) (lf 3424537) (lf 10872832132) (lf 10872832132)) (lf 106113677910169) (lf 104466222637226) (lf 53332690034775)) (node (node (lf 148437157003280) (lf 3375425) (lf 148437157003280) (lf 148437157003280)) (lf 127005338427555) (lf 9371810785588751483038) (lf 1603340847951675428)) (node (node (lf 10256777044239291965458) (lf 3506535) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 26941055131661) (lf 119311039013063) (lf 130307833036972)) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (lf 97318524526761) (lf 186923151409220) (lf 69826438225983))) (node (node (node (lf 11074117765) (lf 3359011) (lf 11074117765) (lf 11074117765)) (lf 1335331) (lf 11658630518499585654812) (lf 123710025162911)) (node (node (lf 10805715085) (lf 3539273) (lf 10805715085) (lf 10805715085)) (lf 31339370061861) (lf 11806208975238779502624) (lf 7584161895)) (node (node (lf 18143619768341) (lf 3359091) (lf 18143619768341) (lf 18143619768341)) (lf 130304812884139) (lf 1925325) (lf 140203907735787)) (node (lf 8117414157133615939732) (lf 7084346957107568115856) (lf 122060287959238) (lf 141304358904001))) (node (node (node (lf 92918464454789) (lf 3195179) (lf 92918464454789) (lf 92918464454789)) (lf 24741763391493) (lf 69823350956091) (lf 123710025212065)) (node (node (lf 82814444134824463330082835) (lf 3490133) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 128104447402149) (lf 598085) (lf 131957033337000)) (node (node (lf 119307280507029) (lf 3359103) (lf 119307280507029) (lf 119307280507029)) (lf 4228243495) (lf 14832738445) (lf 13577312605488510795824)) (node (lf 10805829787) (lf 34638441930791) (lf 6241869907) (lf 3350935))) (node (node (node (lf 42333143932933) (lf 3473719) (lf 42333143932933) (lf 42333143932933)) (lf 30239724216359) (lf 106115691405487) (lf 876643)) (node (node (lf 10537312403) (lf 3375457) (lf 10537312403) (lf 10537312403)) (lf 10994520702001000833058) (lf 14362935495) (lf 893035)) (node (node (lf 10404224882845128286226) (lf 139648446742556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737416622125) (lf 123709085556881) (lf 9445818464107210014896)) (node (lf 18143888220177) (lf 104465886920854) (lf 794717) (lf 3211535)))) (node (node (node (node (lf 1409392645) (lf 3195163) (lf 1409392645) (lf 1409392645)) (lf 106113677893785) (lf 104466155389082) (lf 53332690001951)) (node (node (lf 11678236816) (lf 3506497) (lf 11678236816) (lf 11678236816)) (lf 1035923583082487970) (lf 35738356260921) (lf 13208364209916567371846)) (node (node (lf 100615985504407) (lf 3162479) (lf 100615985504407) (lf 100615985504407)) (lf 59926672416781) (lf 128106595147913) (lf 69826572574827)) (node (node (lf 85837127663781805736280076) (lf 1835104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 132503030849705) (lf 186923151294484) (lf 1720444884026638398))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (lf 6644097059) (lf 12685107373) (lf 1008928926708973726)) (node (node (lf 11879456905) (lf 3260747) (lf 11879456905) (lf 11879456905)) (lf 31339370061833) (lf 141300197744829) (lf 62129454243881)) (node (node (lf 31338296188951) (lf 3539315) (lf 31338296188951) (lf 31338296188951)) (lf 8707655931444491223180) (lf 6241787981) (lf 140203773485287)) (node (lf 1302559) (lf 3959873587) (lf 999917878962077846) (lf 141304291786944))) (node (node (node (lf 110512261111941) (lf 3375405) (lf 110512261111941) (lf 110512261111941)) (lf 10773096719422698307588) (lf 69823350956079) (lf 123709890961617)) (node (node (lf 84672462880915) (lf 3424599) (lf 84672462880915) (lf 84672462880915)) (lf 1044931881915957412) (lf 5167947781) (lf 7315742763)) (node (node (lf 88520954912905) (lf 3473791) (lf 88520954912905) (lf 88520954912905)) (lf 11879702695) (lf 53331750395977) (lf 132507192107185)) (node (lf 10671579287) (lf 34638307581975) (lf 12765570287955625000986) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 3309881) (lf 86321394720901) (lf 86321394720901)) (lf 56628540137507) (lf 106115691372703) (lf 7181459491)) (node (node (lf 10537312389) (lf 3514795) (lf 10537312389) (lf 10537312389)) (lf 96218878664867) (lf 44535120453701) (lf 7584194637)) (node (node (lf 102815008792731) (lf 1376296) (lf 102815008792731) (lf 102815008792731)) (lf 26941055115281) (lf 132505178546321) (lf 9445818463007429755056)) (node (lf 53328528777233) (lf 31339772715033) (lf 6510321693) (lf 3326223)))) (node (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 4362575931) (lf 69825364418591)) (node (node (lf 3288473613) (lf 3211591) (lf 3288473613) (lf 3288473613)) (lf 26940786663461) (lf 35738356228129) (lf 13208364209366475784230)) (node (node (lf 118208171532435) (lf 3309935) (lf 118208171532435) (lf 118208171532435)) (lf 90673421238059478307651596) (lf 7969930299079227113608) (lf 69826572574767)) (node (node (lf 88521223397517) (lf 2080894) (lf 88521223397517) (lf 88521223397517)) (lf 132503030833321) (lf 12617996332616565440534) (lf 141304358756543))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 22541666164741) (lf 22541666164741)) (lf 11208532131) (lf 12953559197) (lf 53332690051153)) (node (node (lf 14027202705) (lf 3211601) (lf 14027202705) (lf 14027202705)) (lf 89462576903014139050622984) (lf 1153027620231151792) (lf 7047028777)) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1433647) (lf 5167947789) (lf 1144045712696983726)) (node (lf 6375612447) (lf 3959840787) (lf 119311441666201) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 3522861) (lf 110512261243017) (lf 110512261243017)) (lf 11611218085) (lf 69823216705591) (lf 141302345474209)) (node (node (lf 1946329107) (lf 3391835) (lf 1946329107) (lf 1946329107)) (lf 1400875) (lf 13691846853) (lf 13355938164705535475754)) (node (node (lf 972865490711134344) (lf 105563317338136) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819226795) (lf 62128917192777) (lf 141303419347177)) (node (lf 14966579351) (lf 11437233557518980268054) (lf 122060556427418) (lf 3178761))) (node (node (node (lf 112711552868493) (lf 3522875) (lf 112711552868493) (lf 112711552868493)) (lf 10847144912193109418018) (lf 105015911309487) (lf 6644342821)) (node (node (lf 30238247673875) (lf 3424613) (lf 30238247673875) (lf 30238247673875)) (lf 129205167038635) (lf 57729259986953) (lf 893005)) (node (node (lf 102815008776339) (lf 105564659515436) (lf 102815008776339) (lf 102815008776339)) (lf 62125695672337) (lf 745555) (lf 203416228479026)) (node (lf 53330676293657) (lf 34638710399019) (lf 6241755165) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2264141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2db61d58b6b80ba0b6a5b4c7310d861a8a5b3c5830c1e16725b2c9470f052d8e03d821503691ef649e87bd000d2d86083814496bf017c16d4b5d81f6168a5adc0ff02891f8649c87e091af1cc435047d38c8a1f4c46b4b59816a009c0ab806296af17dc3c348bb917614aa5aac26907e12d4e0a38aed09652b7633686b315ba2c5c3444b518ac2142a523c3ed07d60d8c52345158b6614542dc4b4f850e0fa25a6cb4315461e1a5a5c43f07952d263bd878912021a225a3c05f0a452d16339867513692d0e2f785909683040c07f89bc95c3107c5704b3f84d20fb2519c4cf14652cf63c48b3b9546164259cc26d0d352cde3c28b35941e1d42599c28314352cc608383dc965f139434d4a5787420e4404b438987122186430808e94971a1c480ca571201204e5258812902b1bd43c2480f9276203a3edc7db10291fbe3f7808e965b076c0c44849912621b457447d58faa2122595c5691653023c45e893d0fd92c9e44c84ae964b0d541834b2385160fa2423c93b108d2c060718b009643285432349c1896227044234b1f8abe191a58ec12107d92c6e20e8b18916b22d42954b1983e212b24f9c84912562042464c9f311912c5e47e8844962b15f42c74a338cda1a1a497c66d0afa164c51988c712a224ba589c11b0b692c4626786bb0d1d2c3e0ff8142961b17c45814b0b8cda1be43444b098d161de42c94b078c1a190a582c4cf14792c0e2678596960307cc57fc04902912bf610b81b495f7046c1f5415182a20b5257cc6c90eed2bde14183e895eb093c16448b7883612aa3e4c52b0f9222da579c2690d352bc6041833c86130d74121830895df23dc4094aed9382203a4f5c21113d52bae08d83ec95d309cc1ed4ae786fa1bf45704ae588be2b8e53d878495c3112456fc785139e12aa56ec6b304e60b02469c95111a52b6e236841095b3176c0c24ad784420e9c2624889811e11ac3f9891d11112b5605d809695a704642d94ad18e5a1a82567c6290b5d2b3608b80969597115425549ef93de21e2564c9c512812b1e1cb8096958b13b43504ac3875a0e6404b48b18aee025a3dfc7bf116214aa560c11b14bd2afe1ee83db021209e413b89bc957b0e1c55dc5650ea12ae627986c709dd2ade20885dd0f552ad636986d90d0d2ace0ed85dd0c712ac62be85a0955f09a4145899b155b19b434c4aab80f62a42554c36506b60b6a553c4490f0e2a964e784ae9547251c465c93b11952a8622f83dc95232a4404b8a9f82ee12042084a9185f22a4254ec36305b52a6e2bf85e90b292a6627685b8952f22cc2954a95876e11242024a93886e1042548c47f081d2a3e2428487012d2a3631687a6951709641224a8984b20b523eec7dd10f21012543c2fb082929462378a50950b18543ca4a83839e2a06208841514d3074c5344a7f871e025a140c2810602091253ec48307d529ee3ca8a79929e250253bc47b08fa025a53ac2db047e0b72539c5ef0c8d29c623683ea94df0a1c04b4a6d85f60cd2535c39705b529a61af809693ab27540cd4821928a2082533c6e90ee1299612f839f05b9298e24583ea94c30a2c16c4a5f89da16d252ec7010f09296e4e3869a94b3111c20b485d864621743c24a579256252252ac28307d9294e19983350aa20212528c471012d293e480892b119929361cd825f05b929161438a44949723dc4a54a4986b2291e0e98096948b11d41f348238fb6208a42ec94912562172521c395012d290649288fd928a23f251fc473082128be3808323145e1a3a2a0c5250a46150427047d38fa623ca51ec57d0b2528ee27686a69473200c40bc93f102d21664a28858942328444644a378736097c16a484f927e213a4eac9d5104128d6364899c946715f43bf4a318ae61492517c85b11ff24ec47f4a2d8afa1652515c5bf132928a61d48774907b247441e4a27929e23ba512c1db0309288e22f879490d321a44a8880a94431c7438a8a1f811e14ac3f78a1d927e22ca50dc3e907da07740934a19939e12ca50bc645142b225c47ac8f711e9284e3228943928628464a288f0941f27344924a0d929e248a485c93b121521ce3ed8872941717c40fc8644929f25444a74a0987f212c2503c90b12762552502c1d701aa0492501c6150c8928060f884b293ff18343c849fd92aa21b649d886c93f70a2c35349f98b4227de4aa89f59276235a4f9c945101927c63bf8787125e27be4a8894093db17f43c349eb8446025a4f4c92f0efd279e047804d0fda24f43ef49e58bc21e0a4f1c07b06791fde45187cf811e1f3c3fb49e18bee19124efc07b01812776121829a919f0eac02c82da8faf1f5c46749db867a0ce4120830893b307fc4e949d7939e12b24eac9451121274e25689d18f0e273e44889cd928a250a4e5c5790ccd2726336825104e61a2434c89c791f6241e4a88906938b254443449c38012003413349c19276224a4dfc19b032a01b40b38165137b001c04787c1127e1fba4ddc19b032a01d40b387e90f8b001c3e1c7c50f8526e6495890091331f6c44c49b7928a23224dac0070a561f0c49c88b4936715e41d5877490c31fb449e8860936310ec2068338841b08741068096935f1b1414582da935b133c2c749ab8ef60f6a4d4c1070b45269e13c871d0d312696085861708a6268e2d0877d07b917d62ad85f50c8d26862f3860f0c89) (ReplayFast.packedGroup 6 0x18442eb4c4d83923132638c1bd037e1e52102cbb1040931be1de8c6a98db18646264c6b849619c45cc89e898d31184633c71f0f2531962c984db0f81318e375868f09aa237a630c19b0b2e019c264803898bf1c4c3514c5d9066255262dc265079520f622483b7095a223c4e28879129e2a841ed8403080a316c3ca879301fe040c1a882350ba605c413e883d1035316e2278c1c98b311dc5614c57888e1e4a62ac83b04fd314e38d87908dd71bac337868898a315fc2f18590989f1c5c375874c989b118c3ca4c4b812a02441da4a0d941a1d3258dc44f163531260b38408988f0c8c18d807305ce1efc3f24c4584d203ec1f84c4389c61c4c3504c4188ae11643e84c3f8ad21efc45e4c398f9a2312580c0e30be230e45804c3d91fa229a61dc9050d1530e640689b7160530de2278a84986b09443444c338dc21cea618c3e907da0774617c0d1024d30b6469880a985726dc2cb4a4194821d32614c0e30be21642613c363052d3096006800b01f1308e3c889f70b393086267868a983f178c2f688ba983b1c6c3c94827820e15f41fb886b10e226dc57788d90b2205140a18bdd0b9a010c0df82050c4622744134c1b8fa222842744c1984e61acc60a4c179152249a60ac66d0d35304e04787f310a6206c1788171081530463088619143d303e02181fd0291303602486c10591302e1fb81490286010c5a04c0985c619d43fd4c07807e0b12602c7131391033e2c080ff019d300e1bb806b064530062c0859097ff09bc38f83db13fa1e4a5fec0f701de003a5fdc6f916212fe636d808f123e1c9a5fbc55b143d2f4e35f8bd297eb001c42982f097e706d40d880ef03112fc64e28ae8916f0dd445b4bef929e1e4a5f6c45f076e0fdc5508be707b52fae3c987130d552f9e1378be6928b116c4a24be985c226f25f3c26b16811346268859697cb21c446c85a297c70de43a84bab84d609241624b0b8fee13aa54bc25116152a4604883b092a309441644945876e09bc1ed493f8bee07e40ca493d83ae0354095493b887601ec19949398af21eb4335493786e61bb450f49358af21eb43bb49338876278a498c7cf11d924ae2368433097a295c08b83ea9253120c20b491d80b615dc06048e391c6104248bc1770902104a48ac483081d244e02780c091d710cc1c883a111d5243633789e891ef19c44f448eb94a2025c0bb841291c7060c00748e188762eaa446c43b15211f3644687cc911722344454887911a221a42ac88d10a921064468840905b2234416481d911a2072404c88d10111fae44687ea8fc722343f1452b91d614aa047c8eb011d001e4758006918723ac46147c7923a1f1a41dc9391075201649c8804900324e440048a19272228246fc93f152d1f0649f87c0910324fc44047e7927e1f9a3ecc93d0fb1237649e8916913b24f4471489b927a227211ec89b0479073644d81cc8047226c011484d9136213242fc89b10bd20ce49d88328fe324ec3f847cb92761f2a454c93b115120c64a288308ffb25143fe47f5928a1fd243dc94510f5209647b88248fdb23dc3f648d991ee2362456c8f7115920be495882e8ff324ac3fc48b9925624a2455c92b1219219e49588aa8dbf254436f45d792a2175a3fdc9510ff5033e4a880ce8eff24d43bf4835926e1dfa419c9330efd20c6498877e8dbf244c36f482f922a1b7a2ebc8dd0bad209647085d68ffb237c2eb452b917214aa1e0c867078108f641a823c8ff720bc11e47f9906608f23fac8310479073641281cc819f1fe406747f18ff6033a3f6c7fd019d023e3fa808e8fb31fb404747d18fe2023a011c7d900451f2e3e88022800f1f2c00347c78f8e001a3e6c7cd000d26fe21089be954f107c5534aab88762aaa573c42915cd272635989c8973b08245ce4b6d8d922db2550c3b715412dbe3628b6e97c3120c3d549dd86ba27725bbc36116ed2f7e38d8aac97bb15f408385a0968f13b45a347f38fe6023a5edc02d01812f663108a1d8a5628744724bd7820e26223e0c7c1000d2f5602782d497a7133c2844bd184e60b1243fc89b10fd21e64a88878949302ec5244bcf82420faa4f4c95113d10e4e1d28393012d2f3607d826907bd2f2e17d840e93bf016c4ef481985fa09123e1c171000e1f0c40c48b38a561c9c459893f12312f262e085730cc52f1e2068332978b048c1f54bc38a9a153c19c4bc18c5a1eaa5dfcb3b0f0d2ef608d85b09777017c0b04bb9830a10425dbc61f0c36287a5dac7930f061c4c374877297672e642c74bb19762023a27bc64109ee16725d8c7ed127a209a5d7c0930122124a2dbc4ed0b6d1fce48e87f2975b0e8c10d89de9757176c20849df8aee277a5d4c07b03552e9e3848772974b111c2614ba38d861cc43ba4609831618225d0c72f0e0e1dca5cfc4ed0b5d2e76075811102b52e6e223840e97331de42c5868a972f04542d94b958afa16425c9c57d167929be1f583e9022e29ba5c2c4e317092e460898158971f1dd43bb854d0dc214ca5c6c1dd012d2e2e2ec85ae9713151c2a1851c93ff1c4c4ff4b8788ee11d404b4b85899214725c1c44715d1290e1d38a428917122424580969703046c0af4b7f80b203025bec4e30c1715f42d146078c1614b43034b7b81f62de630685b296ef1b941824b7584b20bec1994b7385f609125b8c179035d2dbe14487330d45)) (q (ReplayFast.packedGroup 6 0x45c5314e118e6a1e92707c9cd0f1138360f181489c1729e43c94e0986d60b6a703c26905b13816379878489f313e44f34e038f9223a43134e018d5e30f26ffc9cd1bfb17bc3c34dfb8126018a4dec26f04d626f2092c1df024937e607d84e30b6936761fb8d9c9bef07fc6fac5ef0c8937ce3be85a2944f1e5451386449be31bbc12589b49bdf1e4c4fe83e09bdb041c272860a941b28343c94d6f8dea35ba6f5c1451bd3037407287c09bcf17a450f4c178ea2305c2864de5974e0f7a61ecc1d0e362832283c687187a141a6f1c4471bc3078c25e4ddf870208042594dbf8e3636fa6eec1df0255376e30b860f143d376645588cc9aa318346a84dd78bee2cd26eac1d107d52cd659a878a9ba7115c22c8a1e8ddb1bb43c24937926e1e126e8c71f0e2e287a5a6c57d0bde2d32509ca130f0d373e3778a1e9b9b12b457681469b9700ac01b82d89b9307cc4f04dc78f3a37161b3848e90cf219c2864d999b3223c26e1c6f50d762cda6e0c9cd0f0936fe60e8dbd940e1a725efc6af17bd36ee2f0878693af1e1422a89d69b73147c6dbc4c90d0d36d621484aa8b4b361c2d24db38b6a16bc0ef80d1024936c643988f89b5f151c2704dad8e8e1e4a4fcc86d12aa2a123cbc3e907da111c07d89f90f2d36ae3ec87e500e536a60b080d102552846508858e9b4f15f42ce42ef99120bba5fbc56517ed36960838b310efa16826d1c7790d19368627185a49b3f35e42464d9d8efa32e26cdc6f90e9936664db8590941307fc5044d978d2e365648589551a95364e10d8d91874e131a6c7c9b711a9293e3438a4f0b1d36360f885911192050a6c5c5a1185a050a6c4c1f30285361e46c890e9b0b098c12d800e981b0fe41c18c0c9aa335443d14d839066251a6c0c45303da12b2593c94d03c62c9a6bfc1e302c12cee07185fd167633d26bec37d0dfa12bc6bdc9cf0f0935e61b183650f4935de2be85810d361f0444f84e68ad715ac2a94d75899e1afc5818a4f0d1d35c61ae8d709ae705e42084d2d966234b45ee4d7184860c12563c3ab158d35be52086869adb132428f4d6b832a066c0e180750fce1fba6b4c60d0cd11fde34c869704e21fdc2734d6783a204926b2c5730a4d358e455886e9ac32e1c6afc3e907d60a4c5664d098de234222c1c5830b0a26d26aec3030489356e08281011379356612883790df22b725d3c3b907761f022b8c3a50ae22e9a3e9c7d317b9355e50c878a9aab1e14507874c9aa7203c4794d518e261a5a6a7cd410e0235364dc89490f09352e30a87909887234c4a7859d18861e4268dc3f71a3535262cb8c510996287a635c5ef0f0e251c47f88cb1282133c35f8b031a7634cc2c786ff0dde1df42c08b99117631ac12987cc9a8f038c2fe8d0d19e935161bb8b409a870e8c21e84c69a831c0461a4d3f86ca0a5269ec8c9028934ee26786bf1a731a1c3bc858e9a6f101406486d78806101436b8171103a22ea69ac3f901c607c457f4d338afe17a4698cd0b0f0d34be37e8379166d341621e8d049a5b2364438496592ca34ae07b800e9a53048452f4d278bde34343c1486790ce2332500c383140134962b281fd14e5348e0b281e5032934862af8d1f83e629ca510c7510e9a15942ad8a209a331bd435e8049099e346268ec5ef0afa18545a185a1025e191268dc45f076e2a144fe8b309a3317bc2af87830a1a345e45489469a2b232c47f868f0d0e091c3bc83cb01b2164a4ecc5ef13b1344e1db845f15d227f460e4d1188ba116c3e84d0f939a1e1a686c9471196165a685c9471196163a65ac7ad1969278e1d089e29a1319bc61a4d0780f606d2285c4eb0a15341626084c7074229da681c1c102e134060dd81c90c8906e622681b9095933fe4278cfd92321c9a67dc3bd0ce220c267cc3bf0b0220c267bc351068e0b0267ac42513d906e60dc840499e706ec0a24cf1868e22ca677c66f0d0d329e1db8103194d33b639787a299d709a41f44ce9916a19c43e24ce786ea33960ff84b299c70dc422b84aa99c3213c3f74cdf8d86337614886a2997b32f425e4b0991fa26dc26d82531611336e22f879299b3117c205438d90ca0e3266bc81702e133562bf858e99a71c8c3c94cd1870207ec2594ccf83d6040c0a34ccd8e2e1e4a665c4bd178a295a664c43f087a258a663c1c1080933162fc86fb0f05330e1c280a90ea1330622f83da991319c46444cbf8e2a1a5a65ec9e3170d328e1de8ca298b3131c62c84c095eb32ec3e2803f15e932ee124826b058132e61ed8be707b932de0fd87d0996b18b44e5848b0f5132ce01f8253059132c629e88ba995f0b2411882c6995b1b6c1784cab808609fc1634c45988a0b1a654c31b063e093c0394ca788ba0f72631c6eb18c61bdc46f4ca588f20faa651c3bf0f8932863a6875106a2327e5948566993b18343ca4c9b83fe12b264cc3770591325e2b68666992b010c0f78148992701cc18e4c918ae6199a647c36b0985323607d83ea9917119c23287ee9913092c3444b55888e2d52643c04303f605220fbc1f70c8d32161608015058d1c663e087c50fde1c6445a4c83889e22da640c5e30c8931fe29b85350b2d23de45d87cd077a23da63ec8df0a7b164429e859298f714d432341918322164263cc1e9089a12b2626cc71189a050a63bc1e90392050a63ac57f0b9a1642639c57f0bc6) (ReplayFast.packedGroup 6 0x3cde27786aa9e6b0bec543843b010601ec2998a51151e10540ec888d092238fc1b383310dcd3cc61ac8f309e673ccc35986bd13313cce4ba86af12e53cc647584909e5f1bd43474f2d933e265c3d6899c96a3011c5a84a87887605f45434b0981ca2c22600c0dd18013cae239840e9e5311bc2094a418e3629022a2c7750a8a1dba793c7090e0e14ca792c2e1080d3c8e2678e369e4317bc2cb4f1f8e02094442e4f1d8a2a019278dc79506a61e4278cc1fd0086051a78bc4c709820eb453b47dd82c61f7278ac7011e27133c69c4f11939a1e0a2bdc6c90af53c3e12e800e9e1b05f42084b8d898e13041ac80b717193c2e076843904322dc2784c7f3100e043a783c5fd0afa2efa5d8cebd07d209141af848e90d32ec410146c190d20f72285c6c1070601241fc84b11382224c139826f04d6203c4548149028e03946f481071682227c2b1850a96232c5c5884f0584b22dca4a8c6bf12a127064e082c69de73bcc20a4c5f84d2317a781c2ff0e0e1cb43734d8d80b2056241ec3f5107935f60718d8c8e2310a46be40cf81ba033a27bc5ef0f0e25044a78d4b11a615f430a859d128e232c2c7894b11ea13dc54283531562071c322864101521f4445084e90a6a1f6445e871b0ad11c36386852f0e2124de1c389369aef1de46bb4af587ee2bd265cc3f719713abe3588eae928710ac4a14eff877a3bfa560c5bf15813c062128b569c3f1c2470f4cd187f23342643c3f9190d30261de8c08819f0eec067493f885624fa5eac39d17a928ce3588a329ce71ebc73949e38882278a541c0911505389e3618e269dff0b8c2054efd8b82359265fc57f0b021f3465f4efb84860a5a65fc8a31176139c65f4ef98d6e0e0c1604ef796623bd643988349b1b17f46c64ef386be1242778c2f9081d3bbe2ec863a9bb319b42be84e5099e1a6c6ec859297e30edc2248bf09ddb13942be866d0d62133c34588fb1206234c45687d70b4614242c980fb007603640ae4eeb909a0b02774c0b500c93b9e17f84149cf707740944d89820e3622729caed0285280604880590256057a3a4c7cf11da188a2a9c7491ca50cb61fc8a00865319b43588688864b01e4004803700520ca4192832d082203042a981a10309238e2d685a90a3d060e0c1800d001214c44718e7b082932f62208cbc9dcb0e9c72a4ee380ba013c2788ec3001d3b8626785929dbf11b41f44bd584c22f52289c5b90a2616ca76ecea505ae09640074a3b85161b1c51d4edb9216255460e4ed9970e2f1404b4ed7850e11fc1f4486790ce163a76acadb1da739441f54ed1874e3b3e02782dc98471ad438d8c229d9b251c47f8b109d9729e460e4ec9850a1a8a763ce6112a530563588c14966700345994ec58c1a289a761c1210b713b062b082010c8d3afe21d817903652cbe358866d165d04ce27284cf0d6219b4099869a9d7b0fb40ee83e88267242448789b711b228f4099860a9d7707842dc4eb989061e9275bc8d90efd3ad62be8e849d6723644814eb18abe3aaa69cc789128e232c47f8d388bbf18042ef4eaf8bde3ab451949438bee07e44a14ead92021e2a755c1f30bee250e32389430f153aa672889289d4f0a1c24483e89d4b0b5c01482da9d470e740278ea184c20b7274fc28b07d93a7637e87849d37155401d85209ca303547284dc785161a8c1f483ed03ba371a74cc71b0dea1abc700874d088e248c1f4890704d2396a74bc6f50bde1d34507878293ff13b456289ff0b5d3a563368907143e1f4437787210dbe20ec34f823504f53a4e22b87250f2536660fc85f11b31380637a8e009d23185409b4e8f88be2a12746c6f51aa93a1607185fd167939f607185fd177d31761db8c5c826f15f4742813b026e39f45a14e8b893e284a744c1ff1d093a1e2148a5c9d0b17bc32288ef11e2234c4db8ab102662e52741c54909c1365638986a48f2f15f430a8d950e3609a43cb4e818dea35347384e7f886a387425e4e7d9b1e2ac273dc35f060939e647788d3156139de23684be9ceb11e41f484c5050e3872739c47b1c2139c637a8e6a9cdf322c3f786190f2939b63c1894711fe1a342c589f09cd719b435786889b3336643224e698c2a234c4a78ab107a22a12733c6f51cbe1e0a72ccb871cb1399622183ca9cb3396404b4e6390260502730c9cd14b9397e38d8941120e396a6cac71b1b2a396a72ec3b708be0f8a72dc66d0d5e1a6272cc11d07d51b5e36b87849caf017c16e4e5580ba0b72729cbf70e8e1b7a728c1d7024d393e31587a69c9b0a441f64e4b8e361e146aa8941093a2fba015c02b09c139262fe8b949c8f0b5c05b82d89c8b17dc5094a11942219026cbc6f50d76283438b871f0f0a370c4a085590ac6253c5db87949847139430a8d970ef2308a721c1cf15a91aa636384ed0d51390664e85de9c7f0d7c1b182449c7b10842024e3b81a6177a71cc6ef0f0938de2c98e358ef21a1a2f3c5e70c221912719c26905a933a63378ce89c630e9c1ca8b87012e0fbe08b83ee9c5f17ac3c34e2d822e057a715c16103a20572714c34706861a6270ec21b1c39389e3968ac49c4b0ea416b4e238e5a1a8a710c4e31b4d387e1cf8af09137226c45e4e1d8416025a2a7c1af0356153c04348b1974638644584e1b8c5a1eb43d14e198e621e8c0f087a49c2f2ba4139877b0d3138562aa87749c27))) (q (q (ReplayFast.packedGroup 6 0x3eb427b4ab389e2170c75d8a5512da3eec0fc85f1156636141e584190b723fae3068a129fd314841318e829d7703cc75d4fe780b208540ac4f95885613da104c2091f29327664e85b89fcb1e4c7498fe38e42304275dc11b07d60fb469b836302b2016475d80969fc313dc2158fad12d93f7e1c9833c984f0fb461383ea9fbb103c1f48efb86ba3bea7edc4ab095a0e044344fd9841206aa7ebc0a310d12ea60bc8ba9012d3f561b38f809fa707e42158e449c2b1c4c1b58e149fa333841784fcf870231027e6c1e703ea1f426d3c6151b4d3f2e12587c49f93133c47e89b717662c0a7e3c1ed0c893ef67db828b07da046c08981551b0a298436385c29f6f265c4c6899f1f6e25b40fc8fbd145618547e2c5f10c8a23bc469894f1f872ac407d83eb088e2a127decfb712da264c4cb898d1f7a25da7e0c09103a605647dfc02900c93ef62158c6a9f7703b47dcc0f5001d3ede4cf898d132e3eb47db84f714553eb60798fac9f6f03cc4c6899712ee264c6358fad883210a420f83cb1302262c1328fac9f6b17f47a44fb392021a3a7d8c28b0d8a1a9a7d7cf1b11661e4269bc1531a6d3eb6101888d001e085403d8fab82f206aa69bc215148d2ace09080d715663b0a663ccc71a6d3ea6145825b17613e9e01480370a41286e0068a1a9f4b05e406b4fa3881e104417c8177012d38c61458e309f4317a462345458a8a14ca7cfcf43001d009601281589f3b088410780969e4f3c9c4c04f9b822a05727ccc15b02c2046402c80969f2f11441b984aa9f2b085404b4f93842a05647c8c0f101d6003a7c7c7391f012a265ea839d1512003a4efc3a5042a277a7c6c2910d4d3e2e04b848b17893e262458a6e9f0f22743f24d5f8916357a7c2c05b012d2d562558b55057d36562718d949f072f3c0074f818d562ae43514f7f8d8a1cc43524f7d8e6e1aaa7bdc1cb111128e60e08a389d731c4c75c422d89060fc20d9c1af03660744057822c9ef316ec3344f778ad219027bac0d902893dce3988e1a973f16ec5cf4ba1974214ca50dc29114353dc639886c30ed93dbe36188d69ebb17bc7ae4f6d89161e9c3d286351ed71cd404b4f6989e216ba7b3c1c7028d3d9611f82949ec70df46724f618e621a8a092c1250b5d3d7e0418333178600cc0da4a8b97aa2a2c0074f5d9e8a2d0a7adc0b9017e0b6a7acc6bd0d1128e606481711472043a46ec8dd1179132e265858e906f20ec62041f78aca07da12bc7cd1145001e003883704ad2a96552878a9eaf13942ce46fb8df61e2a7aac23107bd3d4e07b808103653d461c184aa9e9f1bec2ff878a9e9b170403245378a6e287a7a5c27317bd064610b84bc831f063c0c84f49899e1bd42c78f4595461e0a7a0c0f316953cfe33887fa9e7b090c14a4f398852353a79acde90fdd3cce08983ec9bc709cc1f04d7b84c200b419e4cc184be0f2a625c3b719812a1e30a8a851bc6191252dc30b0e1d290633684e514b628ca4f9c381095d270606283de92e70dec50f49179af62b2a48ac3bb01fe0f7a3f8c87b10d51fb675e8ed7012d161e21485ef1aad0ed62148db5139e2972101c43b05f63cd41da87ed081e121c3f8899d08760bec2c38f051e7a103c4bb844704062632416c6bd13391fb62c38f451e7a3c141da843b05f63cd412e833306760914384835718963d222c3c43b05f63cd41da8587122e1fc43f68447179520a65208e6a8fe30e4c38483388fdb10ec79a82fb0b0e245c79c89151e660974199833b06d61ba44ce899f187a266a2c3c3b508760bec79a87f11052161c52487ed04b23ce419d81771e81161e17d8b7506721c242c3482988762f2a3f8c29d0fdb10ec17d8f3504ba0ccc122835705310ed621d82fb1e6a3cfc79a82fb0876097419988eb131a2a1c2998707133a10ec79a82fb082a05dc79c83b512ed161e12e844705f60ccc1228e3f06d60a6448a8972876b0ed421d8f3505f610540bb8f3917960e0c17d843b04ba091471f8299122a267c74c899a876b10ec5e5844704071bd41c186bd0e823cf4782843b05f63cd412e8333048a0ed405d82691e9610540b1820307960fcc07989611e222244435884509620f8409a82c687b33c44448420384d2026437a822f0bc217e42f4820307b206d2285c7d710950f6606c84cf07e60e0c35e80f312c201244f9850b1a2a0b1c0dd80ff124e21143a68b090e31080e2f08099045e062c134823f066602ec0da80d90bde17e41f986f507061af410188fb120a23fc4e2884d124e0b1c642875107b2159a101c5ef0bd217e41f986f507061af43ef858713820b1c4218847138a249c1f087510e9a06ec2b38719118a033c41682028fbf1af412984db1e5d161e2c3892d0ea2159c46088bf07b21f843e28ba710e2012c2c080ff0fd9161e44c8873096226ac343858707b2159c3a88923124e1fc43de87df009604d41f047f18776033c3f8804b03761f84414820287b3230445f87e10f8a2e9c02580ff07b13d2e7a28984876b0ccc122835707693d262488bca93e7012416389f302893d1e42682c69e8b0bec148825d04893d0e14883e89e8315340d84f3f84ba0cea62acc5518813cf621d82fb1e6a23ac12e83329e77041c3104f3588763cd45e54f05850a3c1279ccb7514ff0e7453f497986720ccc37482470d1125d637a899c92e725d44bc8e0112e5) (ReplayFast.packedGroup 6 0x10642f78787129a226466b9019130225b451a80f31afe12ba80ac41909ee28ac2abc29d0bde10643c3894b11ea3f1c4a0894f129a22644c284550f26155c1858cd703f23f9680a84ae99af110c4b64557883217bc3c38941129e11543c987130f2a252c47a894d1132335c0fc84af0c8e264c4c0836b01560df42aa8557133a3f947cac7751cdf1b144cd4cd7883217bc3c38941129e11543ca8611129623d47e38947119621e44c9898112da3b0421c898b076e100c20282e105ce335a70acda3128d352612687c099af352473780c719ad368e47f88cb1b46163a3eec0c500de1ee43ee898c942b0bec5e584151c7e076424847dd9c2a26143ee845503f217c414e8a1500be10ac7e98b570c1a18644a0894d1296253c44c88f50f2612bc323834710ca2a1451a8995172e361270ad023130a263450a85bf1f2a265250aca15132610ac12f8b570796251c06c88cb1619285622a81f90be2264c4c0842b142a2d5c4ce8941129a251c2678701129e226468a89430f2612bc3568e14a04b03641e55023931a1f764c287dd203e40864c08995085213da3eec7dd203f097c80ec3cb203703cc4b647dd92da115407983cb130236142148fc5022a3a1c4c580d712820edc3ee4a3586d60df451a82dca03336141e18f9a8d531aa416c899b0d9230744ce4fc78c323f1a80bc4b1202b191c1a38864a027080425880ab0c8d28561be8b1f142a12ba808c8650c8d403e1f983830dea245a062c0c5132d3f662078fd908292dee4e28ab316f6378a806c1f9085612b25fbcbf70e4e22cc490855d0f9d402e0fc880292fb107c4be50099ba21e4a803c57d0b020432801c8c70b1d3f660ec818498b703d462d4e8b877604322d8c1190b6136b662589fd0f29308e0bc8ee70a65129625284971d1512963ca8a2712a6129468740c5818a2632556c27315592fae1398c4a818b03144bb4a6d868e1e4a432c0ab011e36b4432838a818b03140fc806f1ff6400c22a88038be2274a253c25d14d903164b689771006400c0378ffb08aa265430a857d0bde13dc5428a2712b6254c4ac81ed0402129c439884d136e273446c8b430b1e1e0c4d180c5003e1a1434088b7937a0b02401c97701e6400c22a8c2300de04b47fd88b70bde3f643ca860d10062e5c5f5841f0852262c4c0820318b6003a5f5c5ef0f0e31ac4a08beb1325200e30c860d08aa266c13986b30cda200c43785af1156138c34d4fd981e6256c4a98899139a3aec3c387831302107c374897513163f14101800f04ca020419e8fd90725200e33686b304e616645748de3077603ec08685b11006138c5d3869b138e2c4a802c541006e148a589c25316252fae4a789c509da16dc07d83e104d22faa801c06f13093f160758fc4a00309cc5974c23932e2634611897693a710ac4e94c23984601bc7fd898512da17c422a842b03f2274a611cc23132d1e063c0858e9fff226475d4c2380de308c7fec9771ff726347eac3f31309308e4bb898d00de266403780f3130a22dc1e58fd51456185427b8a85083e10a44ad89591316260443988d904ca308c07d89a29fab03cc45b83cb0b86264c635841f0852262c4c082650406003c7e2c1151f49095e12b84e89f7333146e84ebb86ea36d269fc6a70d4208fc69f4e2d815221a2400c80101d130de1ed83dd021226f2611cfa50406003a4e8c375076922de20c84390886262c4c088b70bde2742589c4db0d152ace4a78794942328ac4c9498388aa113c4c1499988aa26124c7c94f19391e5e453850880df267c4c6806f15661e5c02c898f1fc20a2c5378ebd1faa025a4c7c06f0f2e0164559898f01da044c523815a931f2acc037879700be13c4589899700be01640298995133630dc00782830fd91e5e55987971d76265a3cbc98f156601bc7fb899909e628444cb899513361e5c4ce4a118d9238b42a0826305b9266608d8ff314aa3ee24c8c6b11325263e4cb8ab300de13c45898fc5132a18544c8898f133215f4267855f0bde28424c8cc230f2e2642611cc2313393f167fb8fc51ff338b46c282dc9fef03b4089815c9c5b2b1c1d58117148e38b27e2c99b0d5a265430a89931fee03647fc80fb022e16945638fc49ff30fb41348dd89fef38ac0ae8ac701f616947e2c26905aa091c7764c37932630dc4c5409d86ea3a1c380885d076a253422c8457113212cc04e88688b4b2cbc27285a480df265c4c6806f1566266c75dcfe1132a185475d896d03f23f127f0c11b1fe639347dd4ebb81e63aec7f989949fb305dc7ec406f80de265a7e7cce31f9a12b47e784b280df01bc4c64d998226003a5bcc66d0d663502037cab300de262c227841f0bde13dc3c389951282046c4a78b790f2901be7f080d9156601bc4ca86150afa03cc6cc896c80df17bc4bb8691023616d41f683eb184e13c4134828d088e120411784f5012e3e1404c815f03c608544b6842b16ae25044a68947120e253c44c882311961e5425684af03363f9415c806f0a7e35dc2ca4fe195663f827fac4f713293f867f98fe113293fce08d8ff182ba056c05a8a46990318446404fef906621f2559cab3133d16162c280c50b453fb612c8a7f05a930de61b84e512b223646d34fbd850e0b527dbcac705b92ace4cb898d1f6e2acc08d8113029e26546c283cb083213da559cfb71f7a2acc7f08a2a9d77)) (q (ReplayFast.packedGroup 6 0x3424644831b19c20bd24c1c5d50b0205ca4b8c971089e262c4bdc437130125c622a844f088e1e3424a896119ca3fec4c1897b12e2097c50a8d499f760f2a672cc2b18be262a663c2651e1d317e60983cb01ea0fa42078243001d30ae4c0826504ba003c609c11307d52ed643d89cd08060c443c2410f821e265a590c1fb0fdd2c3e4e2894f1896317c3c94a6787f2250453389c504d6312a557c88f138a21e46638aa094cf0edc20f83f9128225344e28879129e22645508945194e100c20287950f2633440648a278db6174c60941b382f206cc06b49658dde1a2207ec0dd01fa394a3b7c3b7131514e6615880c8a0b0fe44b044a597fa25b2087c10f048e12943b785052016276429c8419083e0f2c432c98b0f73260481f896c8a0b091c2f7878d092a111c22a8505083210a421583cb01b2219420880d30f720fac07d8b0f101a26dc78886850b2d2196227898a8f73259450a897a8a0b116422b8455088e07fc3c38a13130a25044a6894b0f1e0fa41f5890711321f6c47a80fb19ca191c0a380ab002a0ac44bb89e70a0a2aba252c5ef021e091c3b783f507f23a44252898512ee265430c8a2710ca10a420f87b9131521960ff85ef0f0e25044a689471296253c44c88cb11ea1e4c2578c010c8e0d1c05588650fde09546a44a278c1a111c24b878f07d22bdc5e2878704d20a2c14389411336025c483866d0d32399c77186ad1f6e26723b7c4950f1a1dba087c78d092a043a50cc343068e37ba504c9f70f2924ce072902e8ceb04842d9416f911e22444a789cd0f261e0c3898a66821f01bc087816f088e1154227849f092e25841fc8985131625dc2f78e9114261e1c4ca878f1282251c4a58bc507d22bdc76b8907119623d404b826905163e0c60086470132266c0088c410f8a228433a869f0d3213ec273416f82de1dbc0ff85ef0852289c38887870c3225344a5889911ea12bc1b7837b1ae905be3b781ff07ea0fe44c285ef144e18643dc816f13151ee62f781ff144e18644c0897704be10dc1e587b91122254c3c9903f12da10ac257834711e240423dcc5ef1bfe3c4421586e912ea40c44b6476f80de25822bdc283176105be20f8787128225344a5894f113223d47f28792821f01bc3dc810f02de111c22a844f08b2115c2bd830b12c207fc2f784290f0e2614810898b129a252c5e2889911ea3b5c04b8f63013235d22bdc44f08aa111c4b089811316261412f8437079603641f58af7152603ec5fe8163161e25b449f8821101905be0b7853912c105be4b081ff0bde27644e98419083e26044c5896d04be05bc47788f911e2253c44c89cd0f2612c43c1871306d61ba44ba8af10ee61dbc499857a82df26042f7829d0c8e1554504816f133a0e7c50c901712a627343c186e90ee60cd43bb82ff05f21b1439f4a19911e22444a789cd176905be513861116421bd48138a790f05043e037810f12c205bc4bb81ff06ea17bc214880794321e1a24cc2df081d05be4bb81ff08ae11640b7842b1bfe22444788ddf065a35d20b7c1ff08ae11642f7898102de1e1c4a6894b113223d46728ddf070635d20b7c455130a113c4c5896d03fe115c22c8499100e200c2f787ef102e35d447788f1136e2734600878302de1bfc3778c73143d35d63e788c50bde32043238a09143e15a43778c9b899e2d9670a878294131bfc81a8b64900f17bc37a86bd0f063a5c4a5878f11ea37da401c0991119043e03787b912c2043c29cc42913b1043e0ff89771006412c0ff810f111e22444498897129e26dc4e6884711ea32044ce85ef0f261e0c60086470e261b4c37485550a721dcc3b6852b11760dac356891f196633dc160872704da1f32087c96d2096326c504838106e207fc08783cd1aea254c4ac89cd11ea32042f7903d100e1e0a6baccd308322a144c0899504062ff41e58265001e05e47d28d73023e3bca669c41f1315043e5048371070207fc087895312b2273447a8c810bde1e0c7e388078c8e14e46e7410f83fe28241b883810f2a18643f988070fde1e4c542810f209e17bc3ca86190c22349c7888d7509aa23c46698646821f17bc30c8371070207fc06e8de9021e4134827c6d30dfe3042826c783129a251c3ed88ff028e0aec644504b92ee07fc1c18a090bde223c4488a271642253c4e68611198a409a80bcfc7202d412616f831aa08f0d844ed5045826a0afa616c60b185a0512729ce530961410e035819aa0833af456382d4a07f080c5fe4b21870e159459084b0a07b07fc30c8a26a0772e9c65c5039802636aa81bc6bf1f9140d629a85391b45334e2b488bf117a237c66987d89ad7038c1fc880d101e20844db88930336165c25984ad19c6334400d853f06ea35aa7bbc7cf182223147bb50278f26409c3ca49739c0a25ca819c5fd13a540c644683a5126540be01f8148a05b16044f4486190c20e2a815c4d50b2d40a62f6855b0c8d409e30c8dd0a02f405c3c950238c221e52037c06f133d39960798e64a03338ac5634ef984e63be26bfcd7f0c15405626e80389aff227c2744cd78e02275a037c06f132d2afe26b87dd81ce16522abcba7157d031633689e880df1f74062806f0f72263420c84f7202a155c4c28995083217bc3c38941129e11543c9805f129623d47e3894d11320a7466b81f9095e191c1a39019146a219266bc45500be) (ReplayFast.packedGroup 6 0x3ec0688bfd0282003c4b680110bfa410c4f341338542266c251899d07f225dc27a84cf202213c44c0825f073e04cc1e5843715c904ce8088133083e10ac432413385420fd44c283f912ee40444c08133078e125c12f878d092a376437483351af6263c14182fb1761263e5fe800f12da03444f6898f128104ce0968995186209a40994497888e125c1f58af71bb203443748d7b001d2b96221898b1a8e25b2251c2a10946264c3a0812d07ea26141fc897712ea2b944cd828b0d8e28ec1f689fb132a30c407d84e30c1623544e68e870f0a260420c8cc095cb1abc61e84971c95128e15083f5130a2b944cd83f912ee0a2c1f484470e821e344ba90270d76128c38f8e9712da33c41e5841908861aa44c0813b0e2133c64b686bb092a03645fe86a91f5210a43dc4ae58e8225d461e84971bb11ede35d8d4c8d531bd42678785128e232c47f8e368543126415086a912c23fe408787b713261704363805f1c6a25b44f6842b129a2264572816101da3eec6c2828505b12b960f189eb095e0a2470447b7930a3fe4348810f099e1edc4ce86c515ca25b410c80f319e2056c6b48f99022a0a241cb8d8505ad35a67fc810f130a133c3db899d15ca25b43488cf11c6a016436284f5092a3fec27789950afa35a424e82cd173a1a94399809699e33fe408785bd132a15f46b4824704be260474384290e0225044a689471a66253c42f88ff1b461e4c34685f90cde22cc678834d063535a60798e650796260420c84391d0e34cc4c58941128e0edc43c894f119627a420187930b1e19bc1a685f911652b967fc86c5021e408480b89ed132a25044a787950f2618343898b971b0a3b247dd800f00a6406416e47b79ff212547fd810f0f1a1d0437a86bb0f6e128c38f90271b2e3a5c4b6821901e639941e58981083210e41be898b1b862b942aa8d689d2f1aec37a84cf13da17f421589471a9a232c47f86870ef219c42ca80e701be001c3e28fcd0e21365e7fc9027099e16f480b899512da3a5c6cb50278d76091c12f8d4d201710a44c04d979cca0f2c4c0841906fa365a71ac21901e605826e0ce350b29128e3c98a0d12a6128c6e046a98932402c4b086a913353bf6364805f0b8240bc16c46a9a04e264c02f810f0b8230f44ce866d0d9228c45328efd09e626042648e870e0225044a3894f11fe1e4c3468713048e1aa4817c2dd06ae2b1c4f5811902bd409e27a84f1021e133c808898104be39944b689ed1282253c3ca860d202e40842d78994a04315f477950178b7a3bcc2be8994a0233a1c3808dcea0170a847fcc4951ff93f9602c8160982b0df46cd4b3f920e2cfc60a4b278bf22eda150c961021e0a846e28b271f8f0fec4cd828b07d20fb475e81131f020d9c04b89931b0a1b1c7234fb39fc2266a593c49912c20a846e2810f133625dc7d989930b823edc14983e908fe0d9c4c586a30d56107c3618517133a25d40b08383164e1e127dbc5c113d6056c0b081171f093ece079878d092a0f247dd896d0522091421589ed17620b7c4a682fb10be260438083751ec7094418d4dc5821e3d8c1fd899b0516133c1f483ed1d7a044c6c289950afa1e3424a8ef31d2e25b41e584391b8a3e027b1c10f133625dc26786bf1e1e3d5c4ca85bd1fc13d5e27a857d1de625b47d680650bc234c2787ce870e0209447d94e9781b203cc74b896c9de717f468589ec9a9b133c37a8d4d1e5d3a5e2158f068bf717ec26a858e9b77109c0fa837b095d0fee2de811b1fe629547dd42a192c212640878c3d05420fec43b4a318d9228c243bc993133a170402f86c91fee3fe21fdc2a1053a25841e68499021e0fec43b8dbb13da3a1c729c96d13023856221901e9b771a4427a84f11282251c4a788ff0f2a1e4c519860d0e421bfc6f7852b0c362652150c49905422582265c42b0bfa27cc26542a18542366635989768543043c6dd82a113da3a1c579c993130225b42e08d98854319b40878941129a251c483894f113223fc3ca87931d261834390897716f2264c4c085c115e62654150896d1b3308640798e6502b6099412e8d98854310ac15089f30dfe2eda4f9c1f513e50a86306866d0d0e1a2426a82a1055e1a6c25784e303ea2ef45db899495e7046c5de83ed09c62bca6ddc10f09ea38544f68e8712da01947d68dba80cb25b44c0821901e63994221826504ba2d8c00780651721385634884f509e225044a38907129e23fc3ca860d12ee19b4267868b05422cbc4ca8def8b7a2ef26ecc7851b9f251c47f8a32987b1abc37a8c3c9b2b097c7324d8788523a724f6c42b13d930f672584a3187935d62fc88de99cb15f47ab4ce1885229744a088d3129e182c6ca87928f031e045194b858cda1e144a08947120e23fc34d8b850d0d2ee62f48786899715f42658bb695b31ac46ec49718e361abc74648758a622ee234ec4e50c16361c34e482984a21be441444998932266224ecd8512ed12664b0887512e2111c24b849d089e262c62f824714ba1c044a6885f09320c6a50ac66d0d6630d243ac44f131625844b88439142a111c4b0845908ae11544bb83fb14de21d404c87f2942b111c24b849d08b2115c227810f12da17f43c3894d128e217c47f83eb07d2044c08b82511e3e1c0418d806b05be285420b86bf0d7a1acc56c8185132626744cd85dd052627ac5e44a1584a2)))) (q (q (q (ReplayFast.packedGroup 6 0x33143c185e910060bba61ec9770266043c31e897512c21af461e84190852107c2158981131625b481f8fad0432080c4c28455190a17847858c41836a02040074c3d8d7a0e0c746900f0f0a2cdc38f8985129a226425584b3088e116405483e91c5a310413485fd0fc230f26f3ccd11bce1e1a6f5c5f90dfe1e0a4cccded133a37ac4cc8e009bdb267474c8deb870625da6cbc57d160a2cfc4634b5d88aa04cc50c888f112227144a789cd1a1e0f843c98e390bf2365a50cc455159612b450c8dea8da71c0436981e913ad2cfe27288d316ba2cfa590c4cf0d7638dc34380dd01ca33a213dc1e9164108c638d86f50f0a3a044b88941070e0dcc483894f17be1e4c118845504f534d612387b6963734d45768b1a9bd707ec4304b27911e2ec2369c10708aa0ed47438a1906f625043e889c510762cc41f083b904f9029e22a81331bda236c46a89f5113227344aa84ab095a1e143c387950f263a4c05386d3164d370e0f48a1e995b1f143e18851080e0d34656459b915e256c284859b0f29365e1a888b29af722643ed884d19a232bc3f78d5b1bd535ae58885368f03133c2be84e50a12229c4db88fd0f0135a640681448a6f012444788a51282334463c8ce30a1a1e1c71c85369a9b10340d54cb783e2038c40989ec995707a465b4c3b88aa04cc3c289d7122e25044a381e903f60dc44e2894f11fe1f3c3f7903b0f26248426d82530e4e1b643464c1783e217f46b58d34981b25044a6894f11322ec43ca4b11876e271443c894f128a10143c987950ba622ca454c403107f08d413e4559941a12c438f81e903f615647dc85e90f0503f61c186bd112a22e43a8889111fa32243ef8893108e283438f85590f0617a466287170266043c31e80fd1176237c45a8841117e22a465585668ab31af41c18133021e18f44a689471292226442688cb11fe22e42588c890ea207a40fd8cf1058e023c41f855904fd22a635e888f1122271447e87df19121f1407f83bb07b915664a0894d138a226442684b1196607a40fd903b0fdd03f61c186bd141a1c7c38b81330092133c5888c17049615642b188a90f0617a445a8a1f0f8a07a407e48a9928225344a3894f113222a43ca84b10a122edc0f48b0a96232c4460648398d7a25344a38c3b0fb623fc1348c8907e209fc07d8839107e37a40478043027d30ee35e894d128e252442688cb11fe22e465982c719121d440218c3b0fde17e426a8de90f8216042ca4c558dea0e0c3c2894d113212cc668894711fe232c426845908ae115435e8c89166e33c462a82c699e304e463f8c3a99c325044a6894f11321e4c3ca84ab095a1c7c0df838710d1327e0bc8c23035d32163c18383141a1c7c4a0894d1292253c44c88b909621d446388e2c85df115c22c87ef109e113c1c18dd31ba2313c3378923124a1b7c47e82ee987b1bd43c1894d128e213446588ff190a0b1c69d804a97b301241634ab38ace1d3a4abccc508aa2b2c7cb84ad0f0e1bb41c381e91bcd1b5613984550266043c31e8bd919c612b466881e90f9e228c4768c3d156625043c287870bf2287c36986d50f26256c4ab88731156378c70b869f020e1ae42734ab3938a2acc79d8de2987b17a42bf8787128227146f1812f177d2f664478891138a253c55989cd1bc61e4c3c3810702061c842fc85e917b130ee0218049193d2a0603d8a80984718043018c229763338c25681bf1fb5204e4098142931f07c481948378cda3ce2414c6b710511fb61388f348d2710ac19684a3939e27b21e3c603036909ee41b827a854301b412a8041004630ea099c2a1094626741fa898507f225dc09986c505160fa41f68ebd088e03ec56382d7093a097c58e898119c22652099c2a1094626741fa898507f225dc4cd813313261b241e3869304be0e7c5328b8505ae015c141800f023a035c0ec83ea8d270a844cd83c7021e128c4ce89930ae60fe44bb86c90cda0fd44c289810e023a1c4a0894d128e253c44c8823119623fc74987ed0f2a18344c7824704b61274131868d09aa136c349498f970a3af4141898f132a16ec09185b2931f06dc1e584290afa20cc73e896d08722b944c5800f077a0efc4c74b858d922b1c51a828705ad2b9608e817501ad28d63648ac71caa025a4c7c01100ae1f1451a87d103f612ba3f6c98108520fd44c283f912ee111c227849f07d22bdc4c587ed12da10e41e588659ae612723f6c0e30bfa06545ca8163132a105c5e28d7116ee2b1c37187708d271324061894f1326266c34984470f261e54390860d0fda16ec33a47ed8992264c4ca84f30afa186c5db852111ee026416687ed13151a4e1f48f83059a13cc29043c78542128c4ce83f912ee264c36483f5130a03641e483c7073e299416b805700ba0a0c1438bfd001e025c4b680d113da17f41f5894703c2232c28a8b9513290f1e4c08429078d125e57b8f82878f26041508e871282253c749894711fe232c4a688230fb6036408784a3133a264c2b983f912ee1b241fa8985078e1e4c3ca872118ea125c349886512da2ff4141825b1d7a2b1c16b48659d0e25044a78e93129a208c44c81f10bfa36ec0cd819500e2071474a44978e0219b44c28977025a1a24343824d04aa135446f88bb10721f3413d8581170a39f42dd896d16662ff21e3c0d907ea26141fc8977088e116424f83eb15ee) (ReplayFast.packedGroup 6 0x864079841f0c7a04cc704829d181a1e1c2f085f9070e2604732844316c6331c13281af01aa056c7a68158870f107c6418e051622223a1a3c41f076e04cc704903313da079c0fa8941129a271443c894f1132312c201879315960d0c5fc42ef813a262c20f8065130a2584087863d02660634177896d068e25dc729838709310d1e1db827315d236b44e28b26813b01944c2818d013905ce3008532813b0ff44b0810f0c7a04cc04e869102e625b4079843904320f2c2ab898108521c041da8e8713ae0dec1b7894110d2253c6384173821e18f40998e09085640cc2fe89ed03ce07d44a0894d128e253c44c882311961e4c3ca8acb068e1fcc04787ef11d2206c48f87270a521b64310857d13e20eec5d3817301ce165400d8198813b2584704899d021e18f4099899b05de25b4079843904320f2c12383fb09e6155c4c08429202202744c9897700be17045184557993e331a1fdc66d0b7a3f1424e8cc716f61acc4c088fb1a810bbe4b08e09133a043c099842b206617f44f681e703ea25044a68947138a253c44c88cb0f261e547498acb0e4218347e6880505de26542de83fb12ee21845cb849d1dfa1266808899287f72ba47458de285df1fbc2be8557157e2eda032c96105de0194704899d021e1e3424a86911b8a264c36183fb07d23af4642848e87f70a441498fbb1f6d01961778961021e06343c6849500ca265408d8afb0b7a0fec1f68ff306c603d44f5848f0932057c3178f1c80cb266c17789611c12043c0c68a2d00ca21dc8088e5280cb262c516899b083e2584704899d021e18f40998977181a1e1c2f080650f2a256c4ac889911b23aec6728af280cb25dc4b0896d0432266c31e860d17622f24448806511fa2de2516c99b12c2043c0998e09206627b471a81f51282251c4bb894f11fe1e4c3ca8e930e422edc33686b309aa132e37f868685df2584704899d021e06343c682ef090211fc4f584cb0d2237144c986c30b823e147db8fe11aca03d4270852d0a8e18ec5e444cb92c2043c0c682ef08fe27ac2408097133612644ca84cb12da03cc7db89932022133c7298f5689972584177847f0902025c08789eb093226544cd80990c7a04cc70490330bfa27b471a81e7128225344a38977129e226446587930f2a3a4c39084cb145a264c06c8fb68933043c08d85bd02be3fcc02d80f309e225b46f789ed0c1a29ea177c10f0266382461582ef164627444bb42ef95f62654615849912da10e41778fdc893327b471a894d1ffe25da0c6c499089e262c22a8447021e18f44b0898518560634214896d0872317c6098247013a12720c6c447089e262c4b08455130a30ac57d8995085627b44a688991c762c8c4bb83751e3e12cc0c68f069c77113c4c58455130a25844f6894711fe111c6158afb132a3824087899b1c6a2de44bb4e358afa21dc2678ef29857260421b8c2b18bd0d7e0bc8d73082a0d7c17f820d092206c464f81e1010638ec29941c18382032478446c187ea1b0424d4e2d8b7613c270ac6f51e9217e45904e098e8203f26e0c1211f4931067c88c4091530edc4548c4a89af135c2cb4c67929e319a65fc94f168f07143ca48258afe209237bc4d50dee3702516cc750f9e23b450f862109aa28b24b9c57d197d0c961b78972854314b419240e181c20a82414c3791051274e3638b4692e710a44b944d38876274a192c09106490f1e21d83c68543134c15047818d621e025ffc46517fd36b622f8dac8137026c81c4ba988762ea2700c1dd1f8129063588a40993f10ec64f4ded87e63be2556c6b315592d1e2df8b469b1b1ebc78b4c238876308a253c437094d361e2218f529a9308846c64ce1887a33021aec35d1e79289e02c82d492af1de42ca483d8246025a2bdc1f5096515665d383dc893707c40718142870f17042ac40fd81fa2672118c1fb070e12c207ec133093608c44c7883901fa0a743c68495130225b412f844319c2262c20f857b130a0edc41e81e903f6255c4e28879144e312c11a840292af223c4a08956944f0edc4e28879129e2a8420284030f2a1e4c63480ff144d15ee1e5857b17f9338609982311072126c4c78c3d01f932161b386a298ab16340a149d3840618043018c230a66003c17f8081082a0ccc0ec8f30878f080c786840f1ae60be417f800f041a0f1c2994231893608c407e436985f20da21e3c081078d08c622a844f088e0a74099898b130a274c591899b187a10a41184c3d92da10e44c087b91981274e0f880e3085617f44f6894d1132208c259819506fa26660b186939526260224dc0fd09361a4c087863d026625844cc898b083e33844e98d871301274e70a896c933325b421c901f130220e61be83b48d270a74099842b0bfa27b44e98941129a07d40f389c5129e226460e879309561c7c1be899b12c226043e8880510761a4c4c2880313162a8462583b7200e09f411b89f09007097c21b8f051a911a4e0878dc51f8d156602f8e34893703f422b8455089e111c099810f12c2262c4c283fb132a15f41778419086e10e44c0896d06fa361c37e85fd129a355c42f8fcd0bfa3bcc5df801f01be06343e2885d04660c7a177cc5f1826361207ec99d12ee30f44cc83830266043c31e89750d7a0bbc07e855885df1af4349896d0706111c227845508ae116462a898b130a10a424d89811072)) (q (ReplayFast.packedGroup 6 0x12544bb89d1031a26044c58443207e22a234ac98b083e0edc5508d2d138a187c4478a18839301940838455085229743698941138a2fbc40d869507c103160998e09133a02742b98065025a07244bb8b331082263c4b68bfd135e03144c08443198103164c5841f026601944c7809d1c12267436489950afa125452e83b506de25044a6894706d60dec43c894f1132232c3ca8793095a31e430d871304f61f3c48b8775102e371c0b8899b077e03124d7ced708722a7c1e580971b0a2db40bc8d7307ca035a420c13300ca04b4223844f07d6262c07d8e51196e104422cc43912d90726099863d1c12267404e806508b2263c4e889631316063620f813300ca263c4ca857d031a223c448894f139a33ec3ca8deb0f0a38e430d88b50392136c33e8cf90f89063609989950afa01946688ce3095a31e40c6827b0cda20e42f485f91082287a4b1c98112da15cc55587b90406223410e83a50182327c48fc051001d245e2be84071dfe0b9c6f48cb0831b04cc4ca8e09013a13d40328cd119c612b463c87cf0fa2306c4768921031a37ac71c8de6831b25044a388d3129e232c305818d020204bc1de87c509b628f2420ce390e42382a41ccbbf13e20ef46f4480580ca37ac6f34459826626542be8065013a13d4223844f08b2115c4c588771cfa21a41ba81b914ba09444a0894d11a622644268cd10966306c30580fb026a2d5229bc6150a6d027e04f819a8e47273440a459b887210dc4b1453793f228246d244d3806a0f2a240c6e308290fee4ec84ad095607a40fd836f0fe61f3c47483430c422b8a1afcc1d1d2621821a1c7050de622ea065c7db109a31140a240a78bd215fc5df409d821e18f41af898b01960a7420f844f1326019470484cf1a8e34cc1fd898507ea029c23f81e903f60d0c48b8acb0dfe1bbc4478a1f129e3a4c04e43439c12107c2278481013a250452e8deb1c7221843e4834311d218846d6447f876e107c22789d7095a1bfc55740a787ea107c2678d331a8e38242278107014e07243698c7916b90fee1fd85990266264c03284cf1a8e25b420f8d331c12267414e844f025a11fc63c84ad095607ec1b5848113360a2c3628837135e3a946fd44819c1219b4358901110c23a4c5038e2888ff019444788911126253c4e6880f0f2a29746f58e3913021f2412f844311d20f2c31080d918ed0fee099899300ca133c6a3896d083e34cc704899d053a113c09689950afa34c42f081c918f212b425581e303f60dac1fd899b1d3e0a2c36289af1ca230c47528063015a06b21fdce090d62404427288610e4a0d0c1fd41c98afa223c4488879129e26dc4e68cfb0f2a1e4c51e8a5d0c3e03740728cac81970d7c4c5899300ca25dc0658985083e403c35f83f9089e133c36a8c3b1a661bfc3778d6a81970f341af898b089e01941fc899300921afc20f863d1636133c699853710f2253c0e4847f0b32032c0f481fb0f2a1e4c31088e711d222843f984eb0e4621043e440cb87f2107c2568dcd112228e44e68b09080a37ac71c80cb077a26d223fc06507f2264c20f86bf099e34cc29b894f0092113c09689950b8e15f43ca87931a62183430f85e10bf211fc0f186630aaa143445788a7113223f44e68ce3156a379a23fc41f089e12b46e688990b3507262678d3300921afc1fc8dd91d261e5437f86ef11be239413d84ad1b9a22642cd81c90c410d7e4c9847f0902261414e863d100a03f64c0843704be261422a806507ea1e3424a80fd131e0e7c4b687b904060f1c1af84d3001e361c0408bc6900b115403283f508523a1c36c8839076a25040f481fb06de253c04787f30f2a1e4c48f88e920221b4c39385290c41120623f8993100a28b42404a318cda36da516ced700ca38244ce883713364044099898f187920de14e8e9f05161b14090883d093a391a240c993132a13bc07e84811f62266a402c993088e2c8c4cd83eb01f601940999011196e30f2240c4cf2022408461e447f92ee01941fc847f130a11544e88981092a1e3421b8a2d12ee11fc4c28455132601941fc89d1130210dc024898f100a25b43dc80fb07963e94663447f92ee29ec41b899300ca0fe44e88981086e38244c78a31133a25b43dc848108fe37041c9820d012e331c03d893b9a9a24ea53dc447132625dc518c8770d7e01942678c171e1e21a241bc99300ca25dc02483f90f1a12544ca8837130a115408389d1130210dc4028a2d885625b44f5c7b911530f2c663835f98460d7a402c06507f227444c08437100a37344b687b903c6155c1e54837906e264a43bc429085621a64c0896d0f720f1a420c4cd0dfe142468b8784906f265435f80fd099e4084787896d0f72260421d83c7090211fc1c98097041a01ec2ab8bc7035519ce33986969037041c4e288d31be62cc2402c1f107f237345a98147070220344e687851c7238bc37f8dd28db310a466b4499870215ea01bc037001d0fee6de8792870f0dd41c08fd0868f19b477a8ae885df12ac48b888f0dfe1bbc58841b98d6620da0c6c7930f2a1c9c29486db0db21884201857d1fdd02761db89c510f2253c62584030f260d4436d88a90e4e21044904065813a262c20f8065130a0edc4b0810f0c7a04cc0c682ef068e0e1c4bb8e530e020ed474389d706f60dbc5da894110d2224443c81b8870f043c4b0834712da) (ReplayFast.packedGroup 6 0x22c36c81c7196d022e1a285fd01c6253441181950336070c18b87ef102e260c74240158562027400a84b3111e22444698859139a2ee4702846b027e1bf42c386fb0ffe11641fe8447081e0b7c18f831b1176006404547ff813a114c5ee8749943a188a37dc09d0966224442c844708b2103c16f831f063600641fe86fb1176022e3f5888b011601ca37dc4b3112221642238459112a22e42288453081e0b7c18f831b003236ac050874f0e2619de4cf856f932e2f044ca446b8bf21c146ab408b811a022c23544f99e5a0c065468994827f0ac400a84b311222734702888f11a60c2c1808dff0b3227345dc8447013a04b409f845317ba188c47288df0bf2343a180c01509662244158830b088e027409683011bfe0ed64cf8997027e3cb45464301802a12cc4488dff08a6114404e82b1002a12cc44889cd10b2224c3c3844708b2103c185899f06420c04208880f076a0264181c097045b05dc4b6413f88b210442078e51133e13e42528243045a261200ac01505620d141bd837d06d60c2c1fe809d0cee04fc3c3894b11ea3dec6fa413f88b20ff4223812d133e265c208840f111213e40db81c701b2034c252800b06020c0c07c809702fa068c0ce85330ade030401d813f1a1e203233bc34507fa111c2f78889038e2974185899f09f2036440944f988b2103c190824107950c8622c8321081d135e432896c802b0ac41ba834506f60df404e84530cee1b644a0894d128e234c3ed88cb002a15f40838b950b46163c0a380e509f1005600a8459088e135c20746d997720c9436bc7050f15135e1858447128e252c46588f51bea1f3c3f7860d11da189c6288de9045e2ddc099c7ab133d00564a5844702661f3c20888ed02c618941fd8343002908de11b83de802b267c2238133081e251c465894d002a1b5c07284d68daf250422381330822058c067840f0fde0c2c3e0822f06432ddc294401585be1fbc42f87db002a03946f48dab049a0c8233bc45305620d141bd837d013a17bc2f485f9064a25044a6894711a61f6c42f83b50e922f721dac7cf0fde17e42f485ef088e04cc20788bb06860ed400ac2df0616050c0a4809b064200545a0822f16ee267c294cf2d0f490ed607285891bd22e9c33b883282670ff421c813312de25ac1da89688563111c15880e30bfa260429489ec8dab17f44108999032914a64a688230a520652369c4a309650ac615883f909bb30f44bb42b1888e0ac41a284b3112227346fe84548563111c26e82b08a53058c54943fb8bd22092158c09d187a25dc1fd83fd0a520ac444446958c1a2f721e9c0a70a7a287a158c3fb187a25dc294808f10a60ff42278941129a251c44c87db11fe050c0a4893307ae0f4c5a084b305620aec79f8c890dde0bca227cbb908ae113a294cc8715da33421fdc44707f613760e5845508ff17bc509445590d2265a1fdc09d07fa0fec44483fb187a25dc07280dd08aa25044a6808f0fde214c23f85f9137a2e9c26e8de888ff11fc3f78de901ca2e9c06e89bd011e214c26ec3fd0ce2092c11e82f30dde39b223fc7ef01ca03742f4858919d2072222ac45508af17e437f878a88ab0fec5dc844f9c72287a1fdc4470132166c4c08fa312d90ed63d68a8c870f17e437d4381877a0b8c201435f80ba0302177c1c119d21a2c6f88686854f03bc75f8a81193d099604082651fbd09de214897c82df1b240b740e98ffe03a20e4cba713d107062f48cd4831b1b243ba416f80be2992099c9890872259a087c3db07ba09e413b8b4081fb16ec360810713290316141800e813b043c704899d013a15cc03280c50b3216ec0e08133130a0fd44c7896d031a25dc0e4898101fa097c221898b1c3e05bc4cd84ed1c4e2b3c299416f876e107c4bb8e09133a26041cf809d0d9201941fa898f0cda0a9c447889102de271443c89cd19f217a42fc8ca70dad0a9e1db841f00ca0fd456584ad18f207ec1af886112b60d0443f8402839301941fa8e0908521b6452e83b506de07a40fd827b128225344a387cf129e226446589210f260fec29485e90afe1c9c33689f107722e9c6f48386831b01944c283f5131e38243c6849513a206344c5841f14ce1b546f587871c720bbc2f483710702370c23f418d92da260422189ea8267070404e85bb0b3238244ce857300ca06344cd866d0266263c4b681c912ee1b24153898b089e260412f839f08860b5c1e5828317f9113e20f813300ca29741da836f129a226425683fb04f617a42bf8838870f136c54d42a792ee10e454f89af07922e120e4c0650266263c336863d1c12267404e84f513a21acc4b1898b083e07244478891120e23f44e68cf9162637ac3c38e390bd222d445087c509ce2ce20e4c41f0d6604cc336806519a2338c2558c790392250471c88048393027427a87cf1146139c476841f10f2241c4a787f70d361e54390826d0c420e1c2e98406838302742dd85991c1226742b98447089e115422b898b130a06344cd81c112ee125c5e28263170907063368877013a13d403283f90d6606e443481f113da038c2fe8941129a241c44c87db104633442598fcf032a22840e084e7027e0a9c34d418d89da34a43618f8d0a3a149400784dd005503167048065132a04cc062898508aa041c0c6829d039203f434a418d8c7a03143c6813300ca261422a898f12da))) (q (q (ReplayFast.packedGroup 6 0x2de46558c1b107609fc31146dd86ea00542548891139a1e242fc86dc8de707a4380837504f61f3c50f87e7124219bc1738ca910ae216c36f88ff16f21ca236ec375002a12a4448889310b2273440789331f421e22311c8d5108a41142cf45a3802a02744b689850872110c4c58981076e27642d1857d1a5a2cc4435887b136e100c20282e705c6174c0e286228b4700544c589d9132e02744c28ae71e5a26744b68495132a1b7431685a28dbb00544ec8997013a13e21e9c36b07a60dd43b985330db31c1c4c046d789563aec1b583d31742260211dc5d3038a1b7411d86238c4623946f48c7c878f40fc1e346d38d9226ca33bcc910b8e19922efc4ad095607a428045a39c361cbc1b3848d041a07642d185df0a65189600a89d88b47180c64b453b841a272c30083210e5e14ca280c387177224da192c98106fa3cb200cc01917720c9227fcdff132d0d8637283610e7513ee2bf859084db1af412882c0849309241368c0889bb01e419b44d78be20652250cb051b1e339224fc69f0d3213fc27342379bd22e9c11b883088d71acc5bc82511dd624121e9c36b06ea1dcc196c70913010c8610686031395032e3d687a70f4a18c47b54015813a00544cf407d812e04b407d8e51185e35f44b6820d0c0601f40d64015802a262c224844d0896111c065411d81c62d32065c98b083e02744c280cb12da07c40718cf50bfa25344a3894b1132208c46588f5033606545ca806702d204744cb847f0c8e189c0508930823b265431e84f907a615bc3a0832d12ee097c5918ea71f161cec1ce86e10dca0cda065c9851316107c24a812d0196265c0ff85ef14261e1c3068941129a251c3d387ab11a622643ed88cb0f7630043ad87590eaa1d7439887350e5e0fd44bb83f91bbe24cc19087d113021f14221822f13b60a5c040807b07e2003c08e809687eb266c13283eb132a171427980fb0afa168c2c784e5099214744c9432187f2339a132c4971f16098c76740cb930a262c20f809d025a18f40dc84430642265413283b507ea1af41fc83830f0a253444c84b3128e232c59b8cf1019603946bd43f58e8225d21dac443031625dc1da825f01de0f2a132c63d1e5a26743d387a51c9e18c41324321888618f404e8599151a0ac427c87ad070625d43c28a0f064106e60c5841f013a04b44c083d3132a15f40dc86fd06fa1e140268941129a25244698899117212cc1fc83eb12ee03ec558860d0f561c4c18f874c837318f4796899d0f4e1e9472787310e6a1cbc318899b041a14cc04b856d0c0601f433585c706be06e44bb435f958e0d7a1e9c9810c7a16642b784f90e261bf41be8785129222e43a6831f0d7a25da18fcb230d5e266a026c41f0f0a251c465894d10be07ec13d87e707a60c7c02680ce87a70b9c1718de907a50ed64bb849d16660d1625283ca864316642b787130e9a1af4158cbcf12ee12741e580f7092d099639a872f041a025c299860300fa2fca09fc5dd1449005600a813f085625b20e3c40f05fe2f2c20881771ae63c3426e8d2b001e26146638533010222340e3899d1a32264c0289014838f1c24132413f888e005420c813f1ae640fc66383ca827f402c00a40a597c22adc51240198bf21b5a00ac447002a07c400c81ff08a902364a6885f1ec501362fc853f0b1d00661858015094207fc0fd81e903e20ff4223809d025a01341da86fd014a15f44448019177238141c3834b06a622ec3df87c90fd622f447480cf0c46215c42c88d3124a16743a7874d09f6023200cc34b06a615f437e8941129a251c4a488d310be232c45c831f06361d3c3a680190a7601cc3f287e7113a22fc09f808d1a6628f427d8623025e167a052c12d088e0c2c1da86fd07fa1164444841102c602943c240cf863e0c6c00c8072814b0d2c1a986fd129a251c4a4894b10be232c47f88b9063e0c6c3a780190a7601cc3f287e7113a22fc312808d07f62c82026c447002a128424f8451014a041c0f884590822103c0b182df0e0207ec0f4804d177238143c585f9143d01364a0894d138a217c18f831b195609ec00c804d174e3d52052c09d03e207fc0fd81e9195609ec3e787f311d2189406786fd06161164208840f02c60b7c052822f16ee19da067c30b08b2267c208840f0642058c16f822f014a0d0c5dc83fb129502960268bb91c0a35d43c5404d92822534067885f0f8a0c7c00c831a802b0ff4223809d056200541fa83f90386022c07185fd038e37fc23f880d11e2072c32383eb01f60504052888906a60d2c2fe80e31bfe23c4323880d0282029446a847f068a15f45ca860f1d0a23441a188230c161f8c0cd84fd00da01321a2c0e3013a0d1438286f308d62ee4701446b929a251c41188cb127e2d0c6288983103a0d0a1a2c5fd01c61e2c742894712921de42bf88cb105e189c63f8a1c838f027422382b1002a0fe40e1808b0bfa038c1858447025a071c2cc857d172a3a1446886fd104606540b18417133e25dc7968b33062f2ddc3d241c78bfa038c0c5830b088e071c37e878b129a208c0ca8163082e19dc4bb8af716ed071e4cf8a7d07d215bc0e3841703ae03540c285dd1e5a1e9a0e3c6e51ae1022e22c840f01160fa412184a483870fd44c2408d811a0d4c559413f811a0d4c3a7874d0a02159a045c4d70795005600a86d305620dec00a85fd07fa) (ReplayFast.packedGroup 6 0x17a42fc862310b2311a03ec7ad00261cc43d1862b041a261402285790082265403e86ad0d8a1b0c4bb84ef13260f4c3558b05009209a47a388d080fb08344c287ad00261cc43d2848313161e8c30680450af2024404c8041132a15f43a08015013a235c3518cdd0eda1dd44d984e304d21ba41b580bb072602c44bb8b3d130217842f485fd0bf209444b684a50dba06b431186f302c621ec7924013841a261402280930f5a004c071896d00fa33b4065407d8026038c4b680e5133601041068985008a15e404c89950afa1eb400a812d0c1a18ac03e87a10906262c082813507a608c425481e9027204bc55888db11aa213467d87ed058d08c6447889311a6211c2d0813104e104d610e80930f5a0ed44bb898106be1b4c38085e11e26264a082c6ad0d6626cc4bb407d808a024404989950afa18f43a0809d0a521cbc03e4013933619b4020820d130a01140498099132a15f43d6810519da1e9c065848312da262c0f885fd061e2cf446388d10e021bfc4f487db10460ef40a4801303350416020820d130a01140488093132a15f431581050e5e1e8403ec53300fa0faa082c041132a266c30684a1132618ac1068985008a15e404c87ad002a1e94241898b0da625dc1e981051562236c44c86d6820b1acc00a8231095207c409a810511a221346598270820b041408086b30afa2e5451e853d0bd2136c1388843108a21e447b8cfb0f86356c176840684e332bc16382711ab508c608281010d6619b42be888f112221e448389b711fa33ec584830f172a2de46ad85e904e232b434c420d8082265431e8015013a19dc11d810712da262c118860d17ba236c43983e104d2083413cc99b0e622da479b420d8082265400a867712da027431e823b131608c43068d2d077215f45ee88d5136e0eec13f8863020e236c43983e1139a22643d6863102e6087404980990e8204b410680e50f8a378c13c897719560d7c25485e1071609ee380878884631eb467687a30f4e1cd40658a8e841b041c2be801517ba34b46c588db11aa0eec1dc8873136e09fc1f0827904f505ce04b8a8f1c210106020817303f700544ba899703fe17bc25689cf0f1505ce316804112ea26740b981fb13362e7c4c984cf0d7634cc3438779102a2a8c70a41fb808226740b989750c5a18f451989930b7616bc2d984e301f61abc33681730d0e136c26a8e6b048e28cc10681e903f608c44478891112a241c4e688b90a02328434d4231996e25b400a84ab1ea20df41b9850113ce26044a684430fb63dd41e5420d802a12b44488893139a203c62a878a82e7005448288ff1132251c2ef4041894601043d6862d19da386c39a8f6d019625b42fe8f73133619b43898a8d02e616ec2d785b309c603ec1f2849b16da202c4bb89070d661a5a0b9c0e309e2264c2dc84cf01f61b042cb40cb841a0c840b989ca808318944cb862d008216640658691173e25d44c2899d1326005426786bb1a660e1c44888a7095a3e5c11881e91616113c2848947129204e44dc88cb1c6d0e1e4db88fd139a0e1c59040cb808218b400a8975130a266c4ce86af0cda032c2dd85b301f603f425684ab1f2e07a413d85011282251c4e288ff0ab2136c34340fd8e462242065c99b1bb2264a020c625132e01047b98e1b01961c4c2fe898501fa25da020c4a31ee6032c3d687410b32261424f8040894718944cb40cb8f5a386c54687350946032c106896c89471cd431687ad09e216e40ee80970a7625b223fc6f51aad0fd650b84ac868320344db830f81c6392200cc9970be2128c36a83f912ee07c400a84950f7613fc23f87411122235440688f10c1a12bc323855501560c3c4c5848317c22c8c3ac8018861f038c67a8b3b128225343be88791046100c0cd8d2306820c3c430401986d6265c07181f108fe17c41fc89771d4e04b41f583f504ca03ec46589950282251c30b803b003220865328980903708cc20146d581c600540f884ad1122206c4ce89cd094617f467a878b13161bf424186d48947070c251481b8f5a13fa409c7310d8a2b1c7ad8774900b15dc57c46c19192126a27cc09709161ce43d242bb857616e2009c0131375128e0f8801509450aee71685b281fb266c07181f1002a03f42c888c711a2271448388990fb6385c25482bb029101064ca898513160edc2fe899d0c7a038c0f88015013a125427c8e1b1ee61cd44cd80fd091a16440e988c711a2032c4e287db132601040a4449f893e265433bc57d020e35f224fc29d0bfa267407181f1002a16645468e1b1ee62a3c389899b013203f46be85910206231c46889c5120e22643ed8823095205240cd867710c2004c13c810f1356127c5d3889e8cef17f40718701167903f631680150efa19dc36084f101f603f42d94677802a1df42dc80fb0d81128e25184ac86bf19dc3158631012e2b1c2bc89390b8e1b4c364835f0e5e24d43ffc5510a6517b62f6902a8fcf183469647e583a612323f1cb450d321b6c3fc47bf80ba14823aeccb50b8e24e402240cb8f5a15cc3168f78808b122c0654041808a010408746b78d6e2a5a153c17918460a9a3a7cae91ac63062394c48307d108ee2be8107076e0f746968ef710d621ec4db840304761012382c66d1ded1bee1be86fd15bd09fe6f48c64811b1c0412886dd03d215f41ba8947139a023447f82e305c2)) (q (ReplayFast.packedGroup 6 0x142e0898fe71f11142620289ef0f09140667f82f089ff10c4207434f909a226425582c1059206f41a78fd684af1bd435d8686820316842ce810104ad13860fe80430c8e02ac16444dd80be1b1c16c44d18bba2cb2018c0310a961382258c1150b69128e2fb831688c311845bc44a1898e12fc1108a50893f1014201816502ce2fa224dc4e50e9d118e7638a8488c31c047564455965e271c194444f8dda38bc7a78a1f126e15ea1f8c14b01a2359a1ecce0f10d50f4e38183230a7e1a3a1c3c66d04e60e1a1e3c5fd0f06252c07187d70b2d049e0ef88e3024d0ed607284d087171ae45ec4387906a21cc1ef432788220c9c20b4173951e05cc3d381db08210d064798a0284630d04118437381a6104211bc5ef0c2a15f429b81070fa62f74233846503fa236c46a87ef10e626dc5a180e5046d0d7e4808b78864b220421743219b061e2218fca4b0f050c5e37e842d0f150c1e3778782860315dc3ba42ed860e091215dc46f1de10ac62318b4708090a9e3808c9a84ff1c5433942779c5e12ac25681e7126d09c617f88eb067109b621d8e1d05f23ca2132c3e916da122a118c0e31b1108762308403069a1e4a106c52d0a621c3a0ffc11103f703b40ac410b8b4216740858c1a83e30de413641e985063fb20e3c6c511ad06e61448f8e83671afc1ba82510e0225440d6cb170d1d04f62218d06827709dc4bf8423130d01be1118f9d00dd04e60de8f66826b11441b78db4825f0c5c494412988923c044e7900c81170a2c7bf401589aa376a009c09d133e004c00a83f9038610ac6698483011503f64ed807b012d033e143848907e1032e39886c50d45011651a870a802b004c20c812d085610a420f896d1302262c81f80cf002a0f2c66381791ae6035c2438128802b12540098419085610a44b68981083e262c0678985207e00540968599019625dc1e58247198e01140bc8d73054e3e940d98415151e265c07d85e106ba02640ff80fd133a25d41c183d9096103f64c9874116d2266c1398de30cda1acc435886f10e223f445588f50d121a6c32386ff09ce226c2b440cf879a120c0e38454808b012481f8013083212540968247198e0a9c7d281b3132e03ec2f081ff0089032e009842b083e262c2148c3c809b18cc2d94045a06e20340a34019809e098401c4013813a267c00a849500260fe40e18977003225d44ce8045132e1eec0ff85ef0f1625044a6894b120e226447a84af1bee29cc58f836b06fa18343a3899313021e9c12f848b00ba0b54134828b1cb6266a022c013003226744ba81c307f2005409680450b3215f4742896d076a26041be80cb0906122c4c58099102a1c444a0894d128e07a409d887910be232c0268a3d0a7a0b8426d80cf0806328c3f440cb802600644ce812d07f201142cc81c312ea15f4742896d076a26041be8977002a2c8c045899b13161abc6aa87110e3a07a40dc40458c7a004c00c899d12ea070c1fc89771d4e005404e89951f1618b404c804501fa205406589471292264c47f88b90b7628ec02e85b30cea266c1f2866d0d5e2a243438981064a13543888c150ea2159c0f4871d165103f64ca899d1d4e15bc59184970e260c7c39d8c3304c61b946aa836b09ba0c92022c62d0026070c1fc89771d4e3e2c00c899d12ea2a343d18815129222e4022899b173e264c065c6bb099e20544a388ff11961aa46998d390b123852022c713133a25dc34886af0e760aec60a86e502420f9454589808033004c0e183f9002a04b43a08045132e07fc2f780cb132a15f407e801912da0ed44c087010f1625344a3894b1132232c47a84af0b1e37dc323836f06f613542678617165503f600983f90196265402289970bde07fc0e189771d4e04bc2458a130f0e18344a587a311ea1cc4323899b0aaa03f2097c7a70c1a3a22065c013008a265c2f781ff07f21d040e189771d4e04b47c58837013202441d5899b019600644b6812f09061e7c3ce898b011a13d451a8b6d0d9215dc3c382471b0a097c13487711282251c4a580c313021ba447a8c091b46191c26a84db187215a2097c97704ca0ac4364844313262604082c7011d5d032e00981c307f225dc7538837133619b47c58045132e17bc0ff812d14261e1c306894112961e8c48388f50e26191c2aa808d16da032c13484e30d3d02362e48f68808b070c1fc89771d4e1eb402280910af2023407e899b0516204a07ec57d0b321a4427980cb1326139435884cf1b2e2cfc09e88a50a11032e1d58091146a017440286c91fd102364bb804507561eb4753808d132a18b47b982bb19da032c07d812107ca25b424e8b6d03e2038c2fe82d5132600ec2678539028102363d6830080fb234c71040418d761aa2009c01303f6004c0208015025a26744ca89750afa3a144b6807d102a253444c84ab1ea20df41da898080fb25b402089950c7a005404e89850b461bec11d8981131603f481f83c7151e12ac10e807b06d6155c49d401389461eb4020812d132a15f41068985008a15e400987310f4618ac03e80e312da087404686ad0d8604d427789930eba0f4c35584cf0092178413482c70a16163a046c07d01ca038c10689850f5a004c39887a50906262c3d1860d008a15e40488099008226542be88d70d461db43ba89b309c613bc13486e906d60e4c4bb84f51302023412887890dba) (q (ReplayFast.packedGroup 6 0xdb46a24a078d92281a530c7770f3a1dc252fcac70ee90c9e53f84870f56076c193413d843604f250dc11b044a057c02d8b8715f518e62ee8638932f10fc10f8c58805715cc36185bb09da065450d866b0a4a2e2401541958f66089c109899681b7059c06d81949497089c1d684c28147028c1024297847e0a5a522c56d0cd528fe2be853d176d28f61138b8692bb312c1ef8bd712b928ee04a8a90927724ec62c4a398aea147a0c4c203197a12f423b8b8700f60ccc17e870b0a5a15340c44a2d8982131c23b8a5691cf18b44b34189831206c2472c62d0b7a16ba13fc62711ce239445088df09ce09fa513ced9170e2d3a512c575044e19a250ec25b05062bdc75e8b871486017416a4a1b89da16ec28e4a1981f6169a50bc28505b1282633280bd0cc1281e2b98776940718b45de4997812e2b0c37d87748fc71704112866a800b00143f14277885609da35cc42112c508de74882368ce71bd433940a58906029234fc6b90d3d14fe126853e92d3074c6ea47b58b7e25a2037c09300dd18f631e87b48b8718f42e145c98c7a17222e2c63d0b8908a631e8228845718f411546058c7a18123ddc63d0f7518e631e86388c6f18f431b46078c7a181a334c669132d198e33189968ccf199c4cb46658cca265a330c661132d19ae33589968447088c4cb4227844e265a108c211132d084e10989968c5318a44cb46018c02265a32fc65f132d196e32d8996844b08944cb45bd8b7a265a2ddc5bb132d17062e089968ca319444cb465d8cba265a32bc657132d15e62bc89968ca7194c4cb45758aea265a2b9c573132d193e32789968c97192c4cb462f8c5e265a32ac655132d18c631889968c5718ac4cb462d8c5a265a326c64d132d15b62b689968c07180c4cb47ad8f5a265a10cc219132d192632489968f671ecc4cb46598cb2265a3d8c7b1132d087e10f899693ff13b435349fb8c8e19140558dda9193117c46448eb886623aa4d7c3a30f5e26ba0a8cf9d050e054452249f9899e16543bc825693df0e6c21e84be93d713b46d949e7822629f24eec0591f1127663648e56866f0c2419b423d8cda1c0421185fd13b234e478a8b3d0f121b1448484db129a35dc171824d047927664e6842d0bfa1e224ebc25b050a39bc71249d3850a032a4e7c00b001a03e41e549cb850a13724e3c3610f5526ce1db89e8936308847f249af9b1a12fc1108a768fdb39cc39d8ac30fd9266e1ab8f649333016416e498f9a922e1c1f548a985162db45c388a893131b543d24987899e1afc756868e846708cc003498387e63d424bfc3f717d525f62fe8f45061d25be2fe8f1492d709445fd493b9276083e1078ac292d313b425849678daa1e8a4b1c381093d24fe52884109277316425f84751f390c665c384c4862b0c6418a874c927312e41f78a42926f158c585493585161372498c289012d245e272860b1d6628ca476c4c106ae074456a48eb8c4a12841078a5691c7003417d82031fb11c36185870c893f108424f42a18876150c2a6808102ee068452b8f5f067a26c417c82a1012d1efe30c8c710c8916d636485770f7d049609285b48d8b1df459e431f8bde1aec26786f50d8a1de418f46918862262a022c691008914e6348853886c31a441b041c7838e266a0dcc1b91335137626e899a8197032c4cd48d79ec2266a27cc4f91335022e045899a91932c3c4cd48bf95a2266a401c803133522c6764899a91532c8c4cd489d8d223f7244dcd3f13352256726899a911b38c44cd48839436266a440cd5f133521de7b8899a90d33e7c4cd48659efa266a431cf6f133521867c6899a90b7274c4cd48579f02266a420cf43133520e63488efa8b6f16dc4cd48379e06266a41aca99133520963488ee2902727fc4cd480f9582266a3f6c8b113351fa6562899a8ebb235c4cd47599c4e266a3a3ce2313351cfe530899a8e7738644cd47399886266a39bcd6113351cce694899a8e63337c4cd472d99ba266a393cb6f13351c8e5d1899a8e2327ec4cd470f94be266a147c28f13350a4e149899a85130a244cd4285850a266a148c291133513b6276899a8df71ccc4cd46f38e72266a376c73713351b96396899a85170a2c4cd46c78d8e266a366c6910d991b0e361899a8dbb1a444ee42998d220a6214bc691052d1b5e348873a85371a4414d46ab8d56266a352c6a513351a8e351899a8d4f1a9c4cd46a18d42266a36ac731133513ce34884f28da71a4439f46cb8d221b2a278c69109e11b162f78f488d8310c451f46a98bd213ea34bc7c50d2d1a7e0248bd083fb07f43234697910610ba268c7af0f4d034e06984d08cef240440a46758aca0e161c287508ce7252c3c141539f3a054c52246338b7e2e02312c4c709820e845284623938a0f8a2abc4350be6086c70e8a510aad17ce26084c704db0eb4528419f9c3a09b417c819f067117962f287828bbf1bf45f145a388ca319a014c029018115ee39389210c2218645fb88b30be6191c0fe87ce8adf108c74e41e5820607940a1455983de066a2abc399097d152e0b284048a7f19c413582e30ff50d0626d87c4827f131c2608477148502364658340808b0fac41e8bc5148612f41138af7179e2b6c2078875030a04fc182852d011a011419e453b81da2e42097c12f027e1e9a29cc00d0226309a29bc8ff04ad14a61418a271f11) (ReplayFast.packedGroup 6 0x58201cc015131a02744cf8f89002a26340ab893500a626041be86f90cda1abc06781e901ea033c029800b00121d0400a898d013a267c0ac803900ee02c416a83e5079611143dd812e83d315f426480350d0e056447d890311fe03ec46987d7124e16842c7863f0ea1033e357866d002a2634029800b13020df43a0809d133e08540578fbb00720f2c22287bb09923ae46b7401992ee07a4067800f04c207ec19b801913390cde1cf89d8803307a4007826103f624d400a898d013a267c7c48c5b00321064104c4c90d6907ee4c9826100a607ec1c7820912da055c2be84cf066e0b54134828b165e24244db85fd0b1d0cde00a898d013a146c4cf40cf92ee033c0ab8599002a263404e899f03f63e2411180590b863fda067c97704be25dc00a898d013a267c4f38f8903f6044c067820912da088c2f881570afa262c20e85991e660a2c53180c3061628d44ce866d168a039c74089f1077a001a0fdc1e9002a263404e899f066e044c7c4805903f507a600a898d013a267c4ee81e8866f003c28c800f04c2014c00a898d013a267c7c48a89073a316c00c8437066d146600a898d013a267c7c4839d00f23a8c5bf8519003107a6006828303d12b3627786aa959716f47f9491387ca0d8c04b8f8512252a4e7098a77813a267a537c1cf01ad291e7768ad9048e38ca3a4c283048a41041b0453d8a7a31d43a44a0380be170453b49b18c1a282a4c7c7c501ce26fa49cc16902ca287a446c5f10afa07e46fe8711169a3f4c4a5801f01be183c47a8c7b13691c466858dfc89bf1dec2024157932a055c2df84df09e22a4a26fc99509be223458e828701da1c42446c995023629540078995023616e402984df0c1a265449c888d0236295404e899f09163e4c7e9896c82af26c44ca898f02363fcc0ab8a551fee003a4d8c99501ea3fca4c7c4df132a046c0af805f00b22bac143828b131e025a49cc4df132a046c2de8aeb050e0a2c49c8a47012e0fbc4c7c1e109e22ef249cc0591227088c0af44df95f6265219bc33709bd223600a898c8e233fcc2de811b1596035c76181d90bba18e453e8186866f14bc2a4807f066d1ad6357866d0dea19dc343401981ea00620f4cf891d7a2f540f4800e803301e400c469d89de1c42322c5bd14050e3e1c78fbc8a37384c53f44b580a63a821f3c02f1225005614e8015131e127218ccf9d02b10556272860b1d66054633686b1184100560aa8151002a05641f382831f7500561f38151002a0164168831887df017c2e0815e82ab0f9c143801502a90f9e00a8151027e2cfc52184b507dd055608b83e515ae025a0a8c64502a1005600a815505060a1c7dd8f9d13622b340ad415592720b5402c8b8714dd054e3d9899c802b055402f801512720b5200ac155145615f444685c100be054c134828705060f9c07d8113022e053c0078a35012e3b444ce80990a3600e403b807912da26042f884a31282251c46989071196168472d858f0e2a1c7400a43e785063eec0ac415582aa2e1c25c805905aa0a0c1f28fbb1a9105560aa8afb0b85055644685bd0f621ecc4c98995133e267427286b50e362d740aa8269191a1a720aac93907ce055416a4b5d911a111c5c384b91b7e01647194b55897a11e431e4b538bb218da5a3c5fd1a1d2d165a68994911b0a2c4468b4505aa016439b4b45931e361259fc2d502a2016418c4b398446084404b4b338f461e9c2458a8f06ce1f92596c2230aea19a221dc37b06de1f42075c43b01d635cc5478485090e08545d44b27850a27fa591c6670cca15cc2e34b2181e6130426381af163f07645614b1b8ae619aa58cc1950ccd2c5e2e08bba8edb15cc3b64b11875212f2322c3951f3902a6054864487af09a41eb8da10d492b3e00e8ace8873178421c4b0f85ce0b8450f40a981521902555c3a915561ecc25f4aab8f662aaa57ec43d19c2097c4e7828314aa053408b8fec8147050c051814495f311943c94af387ee09445bc8b170d3d0f6e1458ede811303043bb8551011102ce05980ad0a4105fe49f817f012d08e64e683070f061bfc29588b5136a214c573823904d60bcc1a583da95db039c26d895716252b9e3e28ce904960ee413587f495cb29442614ae380f624fa56fc253180d2b6e3d98d428e8715543a18db895ab15d46b64ad18d9215cc293406f8c66046c0378a4694d70a245354acf8e061bc412689b4931f03b4089898e9597044c0758fe715ca025a21cc43916e12b166c08ddf0fa20dc422884aa95831e942bc848a957f1cbc6768631150125a62188c591cee25a45614ab794a2103a55ac62b12cd26665638999012d2ace4b3873b0c6d2a8e109862f0cd11e3e2118784893f026408742b18cca150c334401b929e21e421186f904a20de435e8d2f1a9e3c7c6848c8907a61a3c6aa877b0ef20284634801b056237446d5849f154617ac3c785d6955f12fc2608a831485160e2c185a095572e1c113813e9547059c0b489b4953712fc26082131485123e37d86d5091d212620f83b708920fcc4248f5094d30cf419a80af14d12a660798afc952f411c19c4a9385162baa296c52d0a621c2a548c4ed17152a362dd86608bcf179c61f462588da10dc31284bf12d2295a545c42b16312a061c9877294f7084c113809694ef15cc2924a678af219a2532c27300921a7c1c58bab049e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7160eb896c823b2aac1e5897512fa1292027c0a5133e25dc0678283017e007400c804f132a047427b841905da262c2368ed4823b26542798269048e097c16682cf13021c0422a89930b8a4012027c0a5133e01144c58977017e289c04c801d019e0a0c134801912c2013c123825f093a26040618bcf084629743368701088e25044a3894f181223fc63687950f261a3430887250e421f4450f84d90f89013e513809105da17bc3c38941129e013c0078497088e07a43ca899d0c1a2e142788ec2809f0bb42f78787129623d44a388cb1282253c48388790132013c768828b0d5a03642528bbf1b92347c3be877918fe08747f18698808b25dc05f8a27019e0a1c062801d003211b42188e7f179e12f424e80af008902964bb80cf05060a1c13480bf018a007400c89610f1a11e4130811d04fe09942cc8bcf092e12740278ed10d5a08f43d7879b133a07144c584311cfe029436041c585da07146fe42ed883210941a2423d88f227bc25f8e75130210c44b6898b01c608f2132c11d04fe183404880bf12ee329407d80c5019e0a1c23c8261003a09a400c89951ca230bc31b86c119c214c41848265133a1ebc10685a5100a264a08ec0bf12ee11e406280cf050e0984652801912c2025c7c581d1132a12f420c843f023a25b213fc0bf08f2134404880bf003a25dc23c80c5019e0a1c130878d050600644b0899d138e09942cc8bcf092e209424e8ed10d5a09fc20c83cb1e561294212898a84ff17bc4ce81c512ea1e2a0e2c5ef128225344a3894b120e208c46588f50516036425284fb03e6372469084d70bea071413f428b928e232c4a68823169625b407181f318c1099605f801d12ee329400c8961132a30bc1328ce11316260421188151d02251c12388cb16960c3c4b642659d5229f2130c7b114f6131212cce5f1029082625e846d131507ee765856e83d3111c23c8c1d133d06263d9818883af1c0475a40cf92ee02fc067849d163a265412f8981048e007476f83e907da262c5c380fb084605544c98b6d03133a044ce40cf817e25dc062801905ae0b5435680cf031233841e58b4b130210644b683e912de2e1c02e899283132ff401380f9163a30c2082c60d0cd1033e05f8977018a007400c800b05aa0b5c50e8edf00c6262c05a80ad019e26042118105087e25b44c089930d5a25ba091c1f31cc62d5a082c993139e364c36581050f65033e006843d15fa364c19e875f0311031600c8961007200744bb80c5133e290c23b8af7074e0e5472c800f00220e6c4c083a906d632944ce86af0dfa11dc07d812303be075c4ca89c70f4e24a43d8898b084615bc6aa8b371d02250438e87150aca156c12688d31bb6160a062c3a9133a0dac74c40bf8032022e01c8960803b00644b0801d0073004c4c6401d92ee00e400e899280730a2c36383e908ee2e1c5218b6a803b00644b08977003a00e44c083db1316108c04580d901c625b469a8b4a811719dc26786bb0df238dc4658947102900e61458039170e0fa201cc74100721b1c4c9839b051625840498bd507da0fa423c808b163a003c5448259103202d405680b9048a1cf435585ad0b5602fc1978b8d0e1618f42a68662817f1d044f1833d12da106425b89751d6219a2045c28b1862338201cc39b05163b7416d8b1d07d22e1c02e84ef0d4d00764bb899d1cde0a2c75e8ac705ae127458e801d131a02744cf808b04ca13ba00ece6f11521a7200cc9770072267400c828b1cde02fa00cc9770072267400c89930d9202fc14381570b3213cc00a898d013a267c7098b85158e025c24e82630aee16d40898e8314c20faa00cc977003200e400e899d02ae16644c08015131a02744cf84f509ca03141348287165e242448788fd11b22d9c7098ac7012e01642e18a47148205442c28ace818b25dc00a898d013a267c7998039133a3e2402c849d208100764ce81570b3213cc00a898d013a267c05d8993003a3e241f6805901f641041238154817f00544c6809d133e233c7c440bb8d92280a00ec26902ae26042728b2f1212243c4db88fd11b215f452084cf160a054467287030de2163c2c2801d049a17344da403992ee00544c6809d133e00e405d89e7093902ee00c8977002a26344c58039013a267c0ab8f8900b202ec0898f3307d60a2c223800d02263e4c4b68f3304d2030c4c0841b048e0df437c86af1f7605640f18223095e223c4488897120e302442c88fd11ea396c19183d313421c5403689b48177127401cc01912ee00544c6809d133e055c2cc80391d4e031405d828b09ba3ccc27781e9001d02ee0ab859909e6260400a898d018a262c20d809d133e3e2402c8741019e07ec52a8529017e02ec0a782090a3d02ee7c4852901760a0c02c809102ae166458b82450e921eec59287a30a6218da0fdc0c5002a263404e899f001e3eec28584450795031600a898d013a267c4f380c50e5107a643282ec807325dc00a898d013a267c01c8f88819f264c3a086cb0df2381c520403992ee00544c680390032260437c837d00a61cfc356828b0016055c2cc8fbb0796106442b87131aa900e64bb81570b32006401c81e90b86033c07ac05301ea05820f4c22312ee006401c899300a61d0407a815901f6055c4ba89168073014c00a898d013a267c0ab8599126a13cc01c85c11f12088c51c812f806a) (ReplayFast.packedGroup 6 0x1af44ce809d131a1ecc13482730d5a1afc4c98177130205d41b48433074609bc02784bd0e52294437786ff019a02646088fae887308dc1eb440b8866331c1e58cc7094e0cf4016800e846b02744c68433106e0e8c1018235081603bc299817d0872003c040833d006606aa21cc4331ae611c4237903f175103be2198083087203bc7d54439874610cc57880830406003c01b80330ad60a840d5440b813a26341b48433106e1ba438487290a66111c786423588660e8c11a43698bde1eca11ac19f1c3a12ec3aa8368819b254c4e6817713021bf44cf809d131a05d421983fd0d7a26743d983a304d61ba433c86810dde1bfc45d8887019a20c41dd89b50022129c007823512da10bc3dc819f08721e1a11ac953136e17dc3ee41a1886608d425e40cd8dfa267c35e817702ea19e4340809d131a267437786ff019a237c4ad887313021ecc1d182ab0efa0f7464581a112c2013c11ac2bb1f3906864ad87db05563c62066c953130209ac07d83d5106203344da8011046a25b410181a1001d08d64a989b7013a26344ce87b30bee039c2cb41a192da1ee47d241758dfa267c04e898d0d7a26743d9817713021afc4c982ab0d5a09cc135826f04d2262c1db845f034205d42f087290cf21bbc37f8235116622ec66d881d10aa256c4a982f110e621fc418840b154203346814235876e184451189530afe20c20d0c45f1e0210944a08879129e08d20bac09d131a10f44c587b3074609cc134896d13fe265468d89611e8203cc10b8a990d461d1c6638331035e1bec0ba80fc82ef09a413986ad05561bf44cf86bf13261af44ce8177034202744c687b30e0227fc4ca85ef0f0602fc4a041a1933e06844b6809d131a10b4231896113fe265427b85578ae61f8a231c3d703af10b40eb42a383e6185472241a1933e02744c6843f054627fc0d042a3842e2c820d0c995061602744c68961020e0684151898b08be108c550846310e2087c59188d90d290a8e21f893f082a0eb42bb821b0eee06c410686e30ffd068604e898d02c606842ab898a83430edc22f842315421fc420241778d7e264c35e899d0dfa0aac3568273054625b44cf809d131a178413487010dca111c22f898b02ee1ecc3c1894111a6253c0d083d793fe26520d0c6151a961c4c1eb4177813a263421f8411034205dc13f46e58e02178439487070dca262a394c09d131a1ecc3c18941129e2a143c989950e2613b43524707813a155c4c646e5884609ec46489408c0f1b9429942a38bc21bf44cf82a90546181c4c5845f08421c04383827a8c0f1ca437e899f013a26340c586bd133a181c3d947298dfa267c35f89930d7a26743568273013a2634218818b0c0e15cc0ca85f28e47041c69e8b948e3b10cc10f860102fa2b8c0d847079282253443c885f014a0c8a381cda713ee3a3a37ec2730d5a09a435e88d713391b6e53a829a831f063c4f046c18dfa177c507878a837f10b474241bb837e06ec4d1469d967219a2037c11b07d63294037805b170d1a5e1db845f08051a3654787aa8cef15d4331463f9e3602a43f7463988be2fac4fe87988bc717bc3c145dd88ce322c4de8de48a1703942854537899e1bd47a487830ef214dc4a345d18d7e133c4db88fd161217422eac0490d7e133c433850d114e26dc47e8b09066d174619b858e8b9f139446989071aa2339212bc4cf0afa26dc47e8b050b1e070412b80e501ba17e467445cd874626022d0c72f158216822e2c0490d762f4c49b850c8b5b10cc4c045ab92aa251c22f87950f0618342f086648b4b15f47a445a18e0e2afa2c2c7ef04a61f022c1c5f70b05150624583e8825f14942a08523017a04ba2c1c1f91aad0d6639a877506b21e9215dc433057514a630f8f35147d146e3e08c8a8a3317bc788450b81ba26d2280c5ef04a20a9a27dc4c1098e2ebc0ee8359012d134645d822f0f99132e33684cf09aa25ca0fdc45f03f512de3088790892f178c2c7445582b63ba40ae444585221cc4566443786fe2aea20dc01d13090f6e30680fb0b6d07ae1ae840e820707ac2338102873b1704112816083b717740ed86368217376c0854103820632fc30c81cc846b0edc66d821d08061b6c11a8500872b076c31c438f860e1e0c37f88ba8393185c0e487ee871308841d680c0868b1b543d543378ef21604197c4cb05dd0c861dd89c085db0ee434b42cf94860b4c0ff40ab8e9a02ac3a5428b8c1a198a143c3bb20590a0e2738c1884ff2b0c26142659f0a18ca11ec7b3098208f425f426191da12fa0e8c1d1012d08f61098ac284131ecc50340ab81560e220f4c7ad0e45062614886c313fd04fe3638b26823b170448940cf8f5a2622062cc0f1aa6349205fc57d0c2a1ce200dc423102a25044a6894710be23fc00d40a580da01ac044c3b712c5013e223845f0d2212f2022c045080a17442ea8320808b21f443c88331282173c3c4401d92ee007406280bf019e0a1c0278a7b008a091c12f82cd059e098c0448977008a097c4c080bf019e0a1c0278a7b018a106421182088113062474084c5027e26745c3843f0af20222022c0bf12ee033c02780a5133e0a0c134801d0032258408e8995008a262c17681e9155609644ce41e985da04744ca8a270122267c21e843f130225b467a894711fe0964380899d14662e144c9411d823a106421e843f1302)) (q (ReplayFast.packedGroup 6 0x28b63178ad2944f089426348f789aa136c47b46f18cde1bc43444939880638f417089388a0f19b435884cf0a0d287630086030a6516a60b081590b523772507c99f103b02744c64171876e117c66c902302e220741c7434390fa251c20184050f120b840b481650685280e2f7878a93fb03640798b0d12d927de04b828d0a8127be3d6866883d315cc0f449e3956a267a2c9c7790cf6164a153c5ef054d277e2958852843308644b64893971a056a2a9c30d0c32154a229c93d082902ae0e580aa889f19ac777866884ef224c4a38f971e9e113c229827693bb1ffc769433790be4122129c8fd136e17bc34f858f04a60cda10fc21f12d906863d98a7b0341276e36483008be71ecc2f9823c90eb10a413d47ed8af224aa08bc43108da3b7c538873718260a4c1488117081e088443a83050fd924d63d882251269275606c858d0796091c79749cf827e1ed40074867939a1c043c147ab95262bec08e8aea8db3221c45d413980920fdc38e8138854310a4730427192c2262c10b820310ce3e44041800f010206ac0be82a10a661b64138408382f2225c0d5807b010629443d5853290cf080c7c88b7110cd271e37a881512023d62192c3251915270e094898493831c042168e0e8ff323f44db8b090e3a0bba13ac2750ff126be33586670c52171a40bc21f088206d23f7c171102e1fba4d1c3ad04362ebc26143438f9e0d0a2f9ca51044e17ca4b7c42d12dd0a8e21682a28943066c0508569043a2ca2136c3630989083e218820f04da1282107c4c1041e12824c0c63107451b6e36d82da806b00d46d749798b02037c2c8408d811a2e52265c4db0995258e0fc85f713aa403219dc4a701620cea23fc38308fd173e2be866d099e173c801495f89c62f4a425c4cf0092211442589b711fa17445848aef0382322467785f90e3a26d249bc6f512f9171626785c484b30a7c12c49359a0a26020d0c1a1130101fe03f898082eb05d44c0440b88162602077c0ef130116862d08980896b12d44c04327864e2602495ca81130103ae075898092532a5c4c0413d827a2602475c8eb130118963128980922729a44c0430b861628ea487cc5b1301238e471898091db29fc4c048e7945a2602470c9af1301233e4f78980833f067c4c04837906e2602150c2a1130109c6138898085770aec4c0420d86160832454c30b1385153e185854e82770c2c09d40fd81fa260244bcee71301223e6ca898082df05bc4c0486798822602432ccc713012166732898090af2ea44c0482b93be2602101c203130120966708980903325e44c04809979626020c1c30b030520161858d709007350c4c047ff999626023f9ca5713011fc65e189808fdb24ac4c047e396ea26023eec30b16ed1eae470898087270e4c4c04799975a26023c8ca4d13011d2651b89808e7f294c4c0407b80f6260203cc07913010cae1958980874b0e944c043918722260217fc2ff13010bf617e898086630cc44c040818102260217dc2fb13010e6e1cd898084cf0c2c13340878616021a1d7c30b075d0ec618583b087670c2c1d9430586160c1239cc9db13010cee19d898086730ce44c040838106260219ac33513010cf619e898084bb09744c0439f873e260212fc25f13010e861d08980888311044c0444388862602394c46d1dbe29c421882608d3f17bc4db88fd17663c821c5c3b70892404c61b437780863262127c46d113904e613980490d3e29941c58bab049e378c1bb836d0f8a04e43e847238bba0f8238ec0dd16b5129e2538980893f111c24f8a508e1334343c4470790062602365cedb17bd0be617c898086670b5416b805f0d950c4e19989808623108c1db827315d221ac437887b139a1f54201878906260c4416046fd82be03440b0443d887a2602372c2250d3b2b6c4c0438d811e0e3234ac7e90e261e4a032c06512bd167675b859c8cf30de46cd45cb970e12fa0cac5730d8606522b8c571130115ae3d688e688e31b0c3f44463939a37aa21cc809068510ce2168e6087af15dc02d8526874715cc34e42078fe620ac1034369932601be0378994839b253c30c84671a0232fc63881cc85ef1ebc3f642ad820e37a46bf42ab9bd2227a0d0c3a30866130a0bbc5730b8206542ab85d90cd1033622f879880ff111c22f84bf0866262a030c07f0d7a267437e899f013a26340bb89810d7e264c15682ab0d5a09cc134829d019a068417b896100c20f5a17bcd431f3a1bec35140618012267c4c5845f076e02744c6843d07460f340968b3110da255417b86a50e261e6430686150ae606542618667175e36bc030852085ef138c11a41a18dfa09cc35682ab055a1af44ce86bf132605dc03f80cd130209a4663899f1316117c1db809d131a0684007824513fe0bdc4ca86a709c608d44b08f9d1a8508d62be810717ca2cc20d0c98b076e10f462d896107ae041c598887111b22df4353417596e6003a066c981133e02744c688eb12c220dc1d180cd0ae61ddc38485330e3a25b401585fd01c61c8c4ca40cd933e09a44c0809d131a23ac1b4407f8d7a267437e899f013a26340bb898107461afc4c986ad04e609a43d98175106e10cc11a896d034203342e586110a66013c25e879514a2254c03f857f136e247461489608343267c04e898d0f660e8c25d899f013a26340d0836988722582066c6fd133e) (ReplayFast.packedGroup 6 0x3bc3b886e90f16250c4a689471292252c44c88cb11ea163c2c889791416268429a80e70c2e30fc2b488c1117a1f143ec867105d60dc44178353095d03be04c80250f5e26341b583a50e0207e42fe80250f1a1e2c6ab894d12960fcc15a889910be23d4257831b141626840e5834b14c2222203ec6d50eea21dc1b586e900fa0eb43d2898d088e07e4552407d8e760d6404b405180a220b401286ad01fa01f427687b50a460154007407d806220b4356829d004a014407e83d702ee01f44b38025105a1b54356829d0062014407e83d702ee01f4346898b0e821e3479687af131a2204094407d932a1b543a0878d0c1a03bc79687af0c6e263404a8a9314160a54477807d0d4903be0778495156607a42b9863107260d641d741778bfa009417b898d021a2ad439d898912ce07e427c84470c1a3f541fa410d804a1b543a0878d1e5a04341a2868d091604f64c58129930a3f54094410d83f217f47f540fd8daa132417b898d20421fa44ca4051804a20b402880ef85ee2632028c82d004a1b543988fd500621ab446b828f130a0144374870101de0dac1c980fd148e17044c040fd8bfa07e440340ef83d2129c094898a80a3009436a87311faa17f44c2822f0f1625344a38899119601441b582b303d22b146d189790681014624a8583149a12aa018c025083210ac216898d11c220b2012c6ad133e29dc22a898d0d7a1acc4ce805112c200944b68031148e17c4077898b01fa10b408689950afa185405f88c711de063a086c5cd0f6a11c43aa840a81fb13d43c384f712822654508894f102503be35e899d0062291c012896d00a22584359845509ea267c2128f0109ee25044ca8a11138a253c7d9898500c2288c1ed8e5c806329dc4c6805112c200944b686bd133a1acc22a899f0d5a17f4107898b084a00c4276899509ee06542b9869d0b82155c0bb866904a21c0413d844f171e25340db81df06d6208c42f815b0636300c06c82e105c6081c4df403194ee263435e899d00a22584107898b0d66115435680ef130a1cdc2bb822100b60eb448e80310a4103be030802512da267c53b898d0d7a26742fe842508be03bc40182510e0209ec4a0894d138a21e442f8c4b014a0ae419140ef804a25b44cf845514ee263435986bd133a01444b084250d5a06547ce8b5709ee03bc4a6810d087903be1cc84bf0df60d8c352402594ee263421f80ef131601444b0829d0d7a26743598a77131a11544cf86ad004a291c07e8191130a3d04432889b0f6a138c381899481fb13d44cf842309ee3d044ca8a1109da3ecc44d402581de01444b08a77131a085c35e899d1276268c07e8025098e2c7c26040fd8b9a131a012c21701e613ec0d580250a9d03be028896114ee263414e86bd133a1acc22a899f0d5a0ff421a8271086a3d042f987010bde1e0c4a08083817e2654276880f1135014635e899d0d6629dc4c6845501fa10c40e28051106e03bc0be8083127d03be2e68f270a66067c077408383161ee41018431043604f43cc8083123d01464cf8a77131a0a7435e899d0d5a115435980fd00a210c43808475132a00ac2f787831282253c0f54475930a10c44cf82370be5071614e86ad133e29dc22a86b30d7a267407e8051130a0fdc0e2898c80571ecc01543c78d023c8446888cb0fb623cc64a85e71a3d05260f980e3078e3c44264880d11e2052474d8d1e838b25b44c28431025a17cc118899509da11d423b846f038911de21885f3038a024c04a8399045212f223acc2511360f2a0e2c29513fd01464c6843114ca11b45388edf0bde0a4c14881c512da07cc071808d132a13b441e8f830aee01447d384d30a4107164c6846d086239fc54f8ac281fb0a7435e899d0d6629dc4c6845509ea267c356898b038a17bc2bd8985094225b421f858918b2164c2238b8708ee11d425c857701fa2654542895312b226dc46c88f51a3903f621f858918b213b43ac818917fa2d2c7d387e904ce1d5407e459387d212f41f58293075a173441e84231fe9162670e821b08ea0742250cf011676351c0f9842501c625044a6877d0d0213545098879129e208c7558619094115ee35e81c50bde262c359899f00c20fdc625886b10e221b44db89cd11ea25540b885970d021e0a0b8c9cd136e21ec22f83b701c6039406e8593106216243ca8c6d19b60c1c0b8834d0af5164e3bc86710cde19ec3e68c1f0b1d07164cf898b0d7a26743598a77131a115427a87b3032a00ac4ca857d038a261403083b708be0fdc11a8ef70b260aae27486710555164e2be812d12ba3bdc43589b70b2507163d98c59132e1a7420c81c4887301244b0410d876e117c030887310fe217c62583e3014a38f41fb82b5057205a40648165064610e4086435b8e260d9c1ad84bd009e10643c98a790f0929f650880ed022a2e5c1ca80d68c5316ec314866894d31e245648bea94cb1ecc62c8a3d0479298e211898a94c30c8c18d8071161d115635f89928883045422a4191888217340c8882b170d07ae34a89ff088e07aa52bc4310be51d763ae899e94ab1d241cd83090625294e21884c093bf100c20282f102d2277a526c81d133e111c0674a478e821ecc40e8f2c94831ddc3b986cd0df528fe3148a8c8a0f26544c984e50a0d28ee17182e7136928e6142824483a30fa41f5829303a128de59c85bd1f31))) (q (q (ReplayFast.packedGroup 6 0x18542be814f156203ec06b8163015223bc47889c5129e39a463989b70d3e3a3c11c801f0b2102a62be8615150e19040548953139a118c3fe8307187d053e46989f511de2554543414d8b3229f2065cfbb1326032c4c6843d0dca23842e68825121e0f2c4cf8977001e091c22a84cf0bde3f245b288a711e2254c37786ff0f7e2a1c4ca811501ae0e542dc84e317a62d4401d815903c63e74640833f143d032e4c98fbb0032261424a809d133e032c4bb8ffd029a13c40a7896d085605dc4c5897b0796091c0a888fb120e40044ca8c6b11c905de04e899f130a0edc2248129093601ba0a7c09d133e00644c28859048e21940a880eb11f62fc44c5414d813a267c00c814d12da216443280eb01e6262c20f8c6a829b02744cf842b022e25ec635811b906e1b545238173156a15c42994117931604a4079c09d133e291c24a805a819702744cf8fbb00322614447825f073e25b41e5897b1316033c06581c71cde0a242778821096a01640078097022a18d406b81d90689033e2fe809d133e264c27886b100ee291c47285cf132901de358866d099e17f421581f91bfa3abc6998aa71282252c37786ff10f2241c47a88bb152a38a476081650f9d01be472899480b7033c2b5873b1b3e09e200cc187131601dc0798fbb022e25b42fe80d9003201bc02d81950dca267c012899d12ea20544a08947129e232c47f89f90dee264c2e08a1b132a31a407388410e6e111c04c8795199a2eda073c815128e23fc74c82591cd5016e0378187131601dc0798fbb04ba045c4b685fd103a26344cf8a9313ee02640738cf500321acc7dd89f70446024c079896d045e03644a08947120e232c47f8aed023609a40a684f50b82016c1328d7709e62b542ca414d89e22e5432289948237036457583ed132a13cc0a6814f0afa2c142ca8ad51325039e2fe822f01b20064148884101ce0914223899d12ea0b7c35e8383102a35544a0894710f2232c47f8403080e2bb437b83bf02d2059438c406f80ee03cc7dd811701b201bc44a811b168901be03b80f3022e05dc0c78195133e13dc0374195887a384c65284790fe6052c25e418f80321acc03b80f31f76045c0bb84f5030e262c4b685fd045e036440e898d133e2a4c0fc8dfd13ee2d344a0894d128e02644ca89071046232c47f8aeb15da09a44dd8d7709aa16520c3cc2b090611b4507411792da006414e8419085610944c6898b049e045a0bbc077132627f4465894701e62d5c4b6410d94661ba42538f011315039e44a8291023609e203bc0770032061c40e898d133e2a4c440818f0832110c4b685fd02ee039c07e84551326133c69c86e90dea25d479686d50fd903f62e080fc81cf15f42fe881d133e263400c8dfd169a07e47e9871118d625344a3894b01be039c306860f09aa264c44c88ff11ea33a40868646831f061c40e899f131a0f2c432811301ae304c4f38ff102c6111c4c5841f02ee063c4c985c11bfa25044a3887909be01420c7c187131a20744cf83cb10ca279c4c5841f02ee166403b81131fe22204049801909ea133c35f85c3044614ec05680b7031e34e42f085fd032306d44b6418f933e1ba437a89750e723cb42d0418780ee006439b843d074208841e584bd098e091c43284790226035c29d80251fe200ec02d80ad1326061c4ca8acb0bde3f241ca88a712be16e20c3c9930b3215f42e186e50cb2205c4ce8fb512d901de00c829d00ee10f41e5853910c901de00c829d0a72219442c83cb12da10642fe817700ee251c3c34177803226547f98acb18d6284203bc8cb00320a7429c886510b225b42fe857d00ee26b44c940778b3213cc48588ff00320a7440e899f0a72219442c896d0bfa0f2c4bd8419131a2a4c359866d00a201dc07e809713ee150400782691af2015434c8f2d0dea0e0c09dc743166903f602d822302c101de00c86b300a213d44c588ff13ea232c2be8b130bde20cc2c78077077a0efc26a8ff110b20f2c3e280fb12da106421e8ab1131a185c30781f900fa22344a686ef1132208c07e894280a313d44c588ff119617042be85ef01de2d0c2c7898501b2007c00c805109aa01dc42c83cb12da106421e80df09ee26344cf81f900fa3f4c4a0894d1296183430b860f1132208c47a8647021a1acc4198c6f0f8a03f607e89f3014210040cb40fd81fa112c3e8410d931a07e400c84f50062220404c80fd088e1e9c1a287ba81fb12b42578383055e259461f407780320a7412e8865078a044c29c8f3301ae304c14981d9012e3e1429d8f931c8602bc4b68187006214c4184881880a328ac2be85c10bde232c2c784c911fe27d438085bf003209445bc8c351eb21ab4012899d0daa1114018896d1a6e220402d85771f2614ec29080fb001e138c2cf80770c1a0e245f0898d02760142077c3b7106501f620f8dfc80a317042f78a2b0afa00c4096807d0d02136c3c58941129a251c4e28899119601442c8407d806225b407980251a6e220402d815901f6016c04c84c90b8217bc515857d12da009435686bd0d02136c34184d5133a1e2c36a8577105625044a6852106ea234c42f84e30b3e18343078be1188e262a028c9851faa01845628321100100c6012882d10c601442e08a2b0bfa0094416803109ea1ab4287807d0f5e263408680250f5e26340fc857d0bfa1b543a086ad0132) (ReplayFast.packedGroup 6 0x115478a404d933e26747968ab51e4d00c669d8992804b1acc018845480432674048899f1e5a15e449587770d9a1b5200cc4ed0a3d004600c8985003e267400880250832110c21e897b12da26344c58449076e212437a86b51d02205428480211282059c43c881b000d0096008801f133a00644c2802501da0f2c4ba824704be39c44bb88fb120a23fc1398907109a251c5ef8ded133e26342f18934804b243c00c89850022007c4ce8865001e21641e5822f12da03644ba85fd0d5e19b4026878b1282251c48388cb11fe1bdc73589f90d0e00844b989b313160bec4718809004a091420a8531030214b471f86d70922129c1938298809b10ac212898d1316009603b88e3073614b42534011804a3eec00f899d0032261400884190796243c4ba825f10ca25dc026898b084a107c4b6898d00b601bc367889b09de16f4220406f926a267c10b83cb0f6a03f42e0815b173a24f404b81af03560d6c50e832b06621b9a02dc6bd018604b418f85ef0bc6264c33989470f6a1f5c47f89950fbe32242be87bd01d21642026c41907962194026881d131a267c215814c809b0f2c4328247003e25d44ce88eb057605fc7ce8091074212f442b847312da18f42fe80fd0f063b344c94011804a3eec00f899d00322614008843d104a243c1e58977001e25d4123804d131623ac15d817f1f3a0e8425e84730c7a03f43db8992809b030c35e89c7102a1edc3bc86710cde25044a3899310f2234c47f87b50fbe1a3c4ca87cd11ee228c274804d02c6174c50c80d6809b0edc26f840908b62fd2008c0251f76007c4ce8019130a20744c6899f12ea01344bb888f04be1c1c4b6898b0bfa0edc22480110a12003c0b180d7022a04444ca81b911da025c2d2805913261b1c16e404d803e263440e899f133a00644c28ffb07061af4570898b12f60f2c1238865018603ac4b685fd04ee11fc42388ff03ce07d416087df1379004600c89850892004400f80251f76267467a8941129a21e444c8a950806260c0b38977009a264c11987b6809b014c36384b506d623b42578e2b03f21702012c25d10b225b400f80251316109400c8985076e26744ba85fd0f1225044a688791132013421e898d00fa02a4201897705be28e2026c25d10b225b400f8025131610942fe89750f12251c47f88cb129a22644ce8019130a0f2c06c89f9132601344c680a9139625da026c25d07960364026885912da007c012898b084a17f44ba8789128e232c4ce88ff13f2264c4a08879001600644c2805b169a265450884ed0e1e16bc0a58119097a131c71f879f0925016e42c8225126a12f44cf8baf0d2e0b7c39f404d84ba21644b6801f004a262c21285fd12ea1e244a388cb133a23fc4fc8993129222e44a68899128221e44e2822f003226141b5804d048a09a414289770d7a1f7c02d85c1015226340378d54815301f44c1406f86d600644c287f3126a28b44cf89951cba1a5c627871f02122fd202dc993084a04a45a6898d132a28443f981190e1d013612e885912da007c012898b084a17f44ba8789129222e44a388ff128221e400c8985076e08bc4ce82df05fa0c2434b8403081213744cf844902ce25dc4c686bd0fbe24d43e28abb1a21009612e800b001a25ec17d8175051e238c20a81810a5a0cec04b401f803e097442c896d009a036402d898d087a1b9447085cd133e00944eb897700de262c10784a70ebe1d5437486a10bc625044a380bf119626544fe84ed132501be2128f0109ee31ac4a089951422264c4a786c31025009621e88e10dca00644c285cd0bfa0974117866d00de264c0b78977004a09cc03b898b076e109478089f11282251c48388ff162635da03bc2fb05760a64122406f8bfa2c0c46688cb1372251c086405b803e097442c896d009a17f406c8019130a0274215899f00b625dc0b7839f13a6264c27880a913160edc03b806f099e24ba054c97b05f6129c3f184150dd2019c0b18a330332208c482407d888e11244c5897b1011016e04e899f003e097442c896d0856125402680d9001a006414e8ffb00b625ec17d8fd9082a103c0c084471c7e09141c982990626046c033896280b712547fd809d133e26144c583b70892270c523805b01960d1a026c01f04ba21644b68019130a0f2c21e897b103a26344c5899f076e112405489771ffa045c03e804d01971d3c2be84e300dd02a600c898502de033c4e9404d931626344c28449076e3fec1a38116803f00647dd80cb02de25dc054881d131a3ff44cf801f01fa01344ca8151148e26141e28173027a03ca0a8c0191f76032c0268995015205bc7fe898d12ee261442c83cb12da25ec08b813d93160edc224857d068d0136065801f0ae63eec07e85c1148e02a440e899f0c5a2ccc4f7401f815220744cf898d019605bc4bb8fbb003201f41e5801f10ca2654515811502b612c40ae804d01ae073c7c285170a223c9c1c987350ee101f6221897b027a25b200fc019130a02a440e899f019605bc7fe898d12ee3eec1e588650afa17bc061807d128225344a3894b138a234c44c88cb11ea26942c78591003e13541c5898b01d625b421581f91fa612644d0900d19d211440e4407d80fa27b44c5814d81d625b2054c0cb02de25dc27a8fbb0e8200644c2843d0dca23842e6890f0796267c012800f048e030c2f7814d132a)) (q (ReplayFast.packedGroup 6 0x15cc36187750b9a00ac1068609068a021c1f9405b81e21ecc00f85e114ae057c3ba85cd12ee264c531805a82bf1ecc2a687690cba002c1fc880281e31ecc00f854d0752002c3ba86090cba14c452d880280b3262c2128a68803f1b842a68a5b003d014e21e8a64803f007c02984790115014e1b38265103a10f411e400980121d4c3ab83e50a9a1b8402982d706ca110c52d801108f205ba029ca5b04bd002602980090a9a296c00840538012110c1f2854d02de1ecc1d4805314f619743ba81d914b60d8c467405394b61a72004c44307ca1534298800902de1ecc1d480338c12002e10f8345098d00262a68531088a15341f285310886002c01980090ebe1d8402c80f10cd21534374881d13260424029899502b603ec48b40ed855e0aa404b400987ca14c42a6800900b3112c0754009948e002432580ec80a7182480d400987ca016400486e30eea2b1c02980f18c9203b640e832680a719a40ef815b02be03b416882d3048a003a005c6c9006a05bc1cf800a806b1b242b987b31451002e2e0805f162e00d4568400980161d7c004853108860f942a6821102de014c136829b0c9216f440e860905fa03c40ac81dd02550a6e07a816e84db11140b7421180161d8c3af85310a9a0844304821e8423113c263406582c205642de812a8017002c019844307ca01943d983a90eea3a9432e826d05350196298844307ca15340b7805300ca196c32b86490cb220743ba82fd0c122b1c07881dd02b105be0b7896080cb05bc032811701ea0166108805880cb019407a839f8422197c02cc65d14bd00ce22183e51cde0e7c3d987650ece045c32c865f02de019423d803308ee01641f382dc88f7017c58b8035083d11de0b78065116200cc00780590df90e7e1cf853107ca39bc221854d08ea11dc3b4865d0af2195c2b980330896131a019c8b102de019423d800f00a6058401982dc88f703b40ad8111022a025c27782890d4911de73787750752207223ace6f064e0c2432581e114bd0e7e2a6847507ca153452d839f1cde11dc16b8289103a11e653d869c88ef097c1f24475822e278c2994473822e0c9a228c26505f9113e2a68531089718241a2444388860f92222c6090431110e14e801c88831ecc22043f9841a18221f2c3f90a9a178452389770886263440e8ffd15260044214820d0a661114370821920360c2419382990c92025c0ad80fd07ca11841c444458a9a1822221ca4707f21106220841d844a0d1411e84c70732107456144418a9a1824106801087f311044b0897707f20fdc4c6898514ca083421e44418a9a18244b0843f92ee0fe41fb898d130a10d61a28a64883f15cc361852683b31b2452d882516b21d22043c23d14ca295c20087b30a9a1ba42f0821f098e200c56181d9010e03644ca8a631725021e1e581ab005e021a20ec1e1033e406c70083ca88131ba44c5842507f90c464c5831112ed10060498091068203a21fec9951d6a25821fac99312ee17544b043f384b2082456182af0611087622f8879129e087434b838119b60b9c3e08cfc87b7085c26343018d860c021dec5bf09e50ebe03d81b0875b183407d883487571b0c3b643a584420c22055c71b12822524483894f1172269c62980ab18390e8e1108132872b01246798afe872705e444b438b80aa03c40b0438985720c9c355810909dd0e0e23284670fb6028a077c57d01de19c4156418d958e0632114c2650611062e0c582288457062c11540f9831603e2042c18b010906160c58184835706ac4b641b1836225b20d7c1af12d90dc6221896c86b7180c4b643598c0225b2105c20b12d901ee03d896c835306a44b64081810225b2078c0f112d903de07b896c833b06744b641a7834e25b210dc21b12d9085610a896c842f085c4b64353886a25b21a2c43f12d905f60be896c8347068c4b641a5834a25b20bdc17b12d905e60bc896c86871e3431e43418f1a124a19fc78d0da50cee3c6873c86571e3431d43278f46267a190c7a7133d0c263d2899e85fb1ea44cf42f78c62267a175c7b1133d0ae6376899e856b12144cf42b3890e267a157c47d133d0aa623d899e853312244cf42958c6a267a147c6f3133d09e6239899e84ef11e44cf42718f3e267a132c735133d0986397899e84b31b544cf424f8f3a267a11cc7a1133d08ce3cd899e8443120c4cf42098f5e267a101c421127107a62118342839f0fdc42541cb8f7e18fa044c421011107263a28742838f004c41340a5884202920e2c46514d9070e215858283771ecc58c41b9837a06ea0a6c41d029904662f88118836b1af42ef41ad8d7a19e20cfc5c1074506662bf8496832f0ef429f40c384be030a0cac3ab13b5063e1d48208830f10c455741818b822cb20bbce6f14d505d6524891282e70d2441f416f838626320aec2cb133505463638b5e829b11342a5414b8c56267a09ec3e904c20faa097c49d079504a64c98455099e06b4160411b948e155a08cc0e303e6066a08bc7ad133d04366c18784821318b44cf40f38c16138c35040eb87521ecc51340e98f66292a067c21d0fde1012065c3b7014a156435c40c3887a0e6c18940bf8f1e0042054c995027e13b43638fbb00be28ac42d8e2b025e273c4988dca80fb094433882e3077a32243fd82a9063501de3e88a1f0f8a0b9c1df8c4880df17bc211899300b7) (q (ReplayFast.packedGroup 6 0x3c540208d330bc217e414d898b076e112428487b7021a031c12a8ce8853711641e581af02f236120fac1f513190a66278829a8447088c53342718ae611e45034261802225820fac0110371067e0cf81c18212007c2418320837b39bc3ae419f8212007c19083670fca12340ee83ee8253086480d8b16802f005c4bb411787c21dec0308d4081931b0c351404784a20b044218845138a23f44d58d40802f26340098961131a005c08b8ffb00222a4c2138129133a3cb40128047021216f43d58bbd09e23eca023c5fd00223fec78a89930b8215cc064814b008e098413282590a662ce47c284f3148a151c28f40478ae6004423086c307561dd435183e506ae2ce40234129931a005c00886f90d7a109c1ba82510bfa27043608925182a21d44a6894710be23fc601831b07a634244b586b7069a159c46e872a822f263400b819f022e26740948010836b1554334419f931a005c215801106ea04a44ce8025002209442fe89c1108a0b04164826900763c544c985c108c20964361841f0e8e0eac2a48a5a82531c041ba82510bfa10ac35e847f062e219c0fa81e7129a251c422892510be23fc16083d312d63282089c4551326133c4ab868a8193067c13281bc80b3025423b401792ee2634094850505a62634214812906ea086480d8ffd15262b2c4ca8113148e016400b80478b822c6a00bc57d0e02094422a8993099e1a3c51789051206019c42f88ad0fae0644770858f0382116400b85f91316311c02380a10a190166523821906b20d6c299826106120c9c02c86490c96025c0b080b70191044e80d8acb132a26344ce86bd054224940da8555108a0864214837504a2044c2f087b7132617040b0866b0cc600ec1388ceb0585044e4ce82190b4a21d44c989470b820e2c07e88ff02b6025c5bc8113053221a2169c12903e326340088504837b0a6417e41298252022a0dcc01312c106ce1b8811d05a6025a0aac8fd136e1de42c08b13065d04a6008898d12ee04a409681bd148e0dd41288429043217042b9866b06b20d6c004853304c20eac5bc86b303e22412094c12d002226344bb81bd06ea094421487012036264c0948455099e09a40d9868f11f624144e288d31132217c18d83490372261454983ed15960fa407d899509de08840aa848f0d5506e6523898d025a2b74526825909523f5c0dc801f132907c644c834f096506f61ba825108521c044ce86bd1cc227444488845124a12cc0f882c90e9a06f41a88fd689070d9c23ec2b3012d08a615a822886030824180821088f709dc5a78a7a88f30024330447785ee067a23ac22d14850bee10f82eb04f20d4c260402980f606440d5817d02f218143f8802905f6003a239c0d9035d11ae2dd832a88a709e4184445181da130a1cfc8e7147a0e7a227c0b71f7d0e7611285c111260e72064c0c90cd5112e1048345042e130426382af15850e6633380090ee504c619282c7137a04c439142c7937a07141634325981e2d0c5f683251b3907160e2838c84ff08b410f827e81d3087c07484c307320c0a222c2f70641110e1a2811d05a61fcc04b821b0985110601d81408813086c25e43f98d8607aa181c303127d0f9e13b813c87b3239c105821b0fe6172a1dac21b012d0e962a88084873f12fc260839114f50e261138d9086cb3ccc29d82931f090b4e15982d2823b0ad408e431184b204ca169c59b045a1042168c339066a00bc042421181da084214dc5bd05ee16c2136c259064d08f6004870c8473267435d899280f30964184402980f215342a180290679084612c82090611077e21e83a116aa239a08ec2f9081d03c60bc84108193002433487730bb20cac11c408988be022426c8202810f117c101405b85fa0bdc561405985320c2200fc109064d00262a68a47003e14cc37086e300b6016400483a5064e193c32481090c12022c22c901b08a6056a004c01f1e4e01644c6842900b6153429986e1148e17844c580090ae6021c23086c30eea0c9c18486a306ae0bdc246811d0115021e0048573003e016402d854d0a661b845238977031a025417b819f0115002637485e1003e3c9c02c898d08521e244a388ff129a21344a08879138a016c2a685330dc21b4452380091326021c4bb801d08ea2614358866d06520edc2248a950d0e093412a804507ba032426689b4810f10a4230845504a20dd416082690711007e00f805b903a0166019805a803f176400f847280671ecc004854d003e00cc043803512ee03c44c2827300b23c9c304846b043e0d1464740598dd217842ec85db06b2083417e869300b107663d9864f08a229ea043c01f006a00cc0788d99010d03c62a6805314ca083422540878bc21ba400f803512ee295c22387b30066021c37285cd08f2002c1548961130a262c4bf842507b1021e52b801f006a00cc00485e10622261202dc05b08821b943d9854d07520fe4005405b8066264401987b300121ba42f08961132619b451984cf149e23ec4818d390efa27143eb8419076a165c53280e3130a0d647938af314c625dc24f818680671ecc2a6808700b61d8c0788531006503c62a68533010e016c2a68a5b0dca17840048e6f0d5a17641ac80f102be138c4b08977132616e407185d1009203ec6b4415f92c225dc4c985d1099e01243cb40f18a9a296c3728a570811021e3d9801f0a9a) (ReplayFast.packedGroup 6 0x34c00e80df01a626340f88961002e17bc43a894911721c044a388ff142a03a4128842906ea253442f831b05be25044698a930212262c0378365023a267436187311f76003c02a81590c6603ec0798994823b0944214870106ea17bc43a894d10be0c6c17082e7128e23fc4a0807d142a252445c894b0d7a1f7c55e81ad0e56246c48c89210f8a318c3e7816d0c260fea084c2210746105c57d81da81d31c4c12c81ad1339037e069801d0137034c4c6801704c209441ba85ef0e0210a443a89610386161c4a6894703da226442f884d119636d4191831b088e0d2c57d83e9132a09a458a82bf09aa026a069c98d1ff226344bb8017130a17bc130837504a21c0443a842915c2070c4a6889910be36d418d844705be262c22c840e80cb26c4190405b8fce265202cc07b075e034c0c8402181c617f42678708802f008400b805905d60c82010c021002e111c13c82af01da290c02d809913160a7420d82eb07121064032843d01771c041db80e30bfa07a43c488cb128221e420182e72056080a02dc01701da00841578a4300b20bac4b08a27030210644c9805b132a15f426780bb0bfa06f4380843c8177005c1578a4300cb0bac005405b802e008402c80ed05d606044c982af1486289c20c82a90b7a28dc1118a0901b226744ba85e10f12251c46588ff13f1016602d80590212265403281d7002e008417b8a4305d6087c1a284c280cb005c010805b05d6233a02dc05905ee0424010801714860bac02d899503ae002a02dc01701da0084175843d0711016617b8021002e0bac02d8059044a258202dc0170042042417b805b01da09e44c5826108460bac4b082270e02290c51382a1132a264c2be84cf037a17f41a2405b85d609dc23d805994861312026c44704f21dbc5984041887a0f9a010c041002e0bac4bb85fd00b200841288701085a261c4c9804d130a09dc1f481d708c2265414981090b76289476c404d885a1c042fe82eb009a262c13c83210c1a0424707899511aa2f72010c04112ee016409685fd002e0bac21e83e7130a0fdc02d898b076e013437486f512ea173401085730eee1dcc361871304ca2ab453d8911098621cc5c14021802e173417583f5004215540768a4114f6130a026c42501c617f41758eb50f1226544a38109119623fc026899d006216ec2b98a250cd2198407681d8809b265408482eb13f201344c9405b887a0bac13c811d14f602ea02cc5fd002e0bac24a826112c20944380842d044a00945a4805913161e242308941129a251c43c882310be232c47f8c0315da1bc434784d5099e080c4c9844700b626141f4873705223eec07e405b832e1174688845b040e1f1406f89be80b309e45294041802e0bac0208345027501060208017043e0bac1e6834512ee01944b083f7029613d402c8995020e15f40ab899d01d2262c53183b704760e1c223825900b6130a074c34505d609e40744157932a15f408383f70e02094424a86bd1ab20bec4c58a630476116c22e81570de21a3c64484d5033e2cf405185e91022287c3ea8376833f16341568e0f11a9055e1db857d11f6240c4698197121a1f5c156853d17b9052e1fb870104a2005c175899308aa01242678af3039e1a3c164890306d60de445684c3133a1434223827904b215544c58a63073208ec084899480cb0d1410f901b0796002c1ce84c11152380422780648083005c66482eb008204ee1f3898480b30424175804d8b76289407683208083098400b82eb0082262c1db804d02120c8400b82eb055e1fcc005404d92ee0fdc00b8cc9043e0bac4ca81070afa0e1c02c801f133a01342e6802108a10166664821f05d613d402c84470177130c22287f280b30fdc2be8107070e2cc477b8871038e19c446c82ac808309e4221401f8d7a265409689930b8e0124267825711aa229c5ee850d0c1a06d200bc98d037207d402085bd0212005c2cc8157131a007c4c980a900be04a402c899d1e5a088c0cf40598bfa19b4214870106fa1abc18b8b35128225344a38949120e226447f88b90d0e305426a8713039204cc27184470d3612bc6dd81e71941007e2cc81570b7a042427a8059133a3cb4111801f0642070413282590532123202cc1090b7a10a43808b9706fa1aec02c83271aa90166223837d1b0a10a42de80bb0bfa0c5c4a689471132232c47f84af13f2078c06c8058817736142de82192036016607a8a371c7e003a020c017053a00744c68017085201044ce8f2d130a04ec2fe814b132615cc02c80bb031a13cc12c414b89ea3c5419784ef0d5a1ac417b814b04b222fc5638544827726542be87010432406c58b899309de04ec169832f0bc2199c2aa850704d90cbe78a86b104d90b4e30682f70ca21924563829b13160edc169866d09ca1672169c2591f2906f668587888277056c07d8917037901064c684290e02005c1be8995130a15f402085fd10ea16944a0894d128e264c4698907113223fc02f82d30276078c59c84af088e0cbc3568aa902650cbe43a894911723054193c713026504ee02f85c10e821c0458b86fd05423eec5008d85012a0ecc16a82dd04d20a143568ab90cda04ec72d42d380be170430682f70542078c3298d57095e0f442d384e30a4a147c3568a310d8d0a8602f85c11b520fba020c57d0e8210a4380821920362c5c4c98239099e))))) (q (q (q (ReplayFast.packedGroup 6 0x12f44a08269088e188a01cc01312ee000410482591cde0ea43ba8211017a02e426383c505b900060328013002e01dc01c829d04a21acc4b08975133a2de404a8379120a23fc42f884d128e249c2b785e5035a10dc3a8898b0e2a156c13c84ff117622d416f88390fd60c74039800115ea0fa44c2409586be128a01cc66d133a1be4357809512c2128c4a08947120e232c47f8e710d0e093401c409592ee0d1420d85ef012a262c13c8411045a05e4521812f033a12f204ac6af0df219b4211856f076e34e44a08e8113d2241c12684ca80f30d1404a83a7148603b410584c080ef019400980170412258438080c716f223ec482884d00f201dc4c5827912d22614602830880f32714359825104120d141f3898507ee09cc56e8377122a2b7c1b58079131609243e280be818f004c1048977018e262c13c8186818f005c009820912ee0ea404a806512c2106c336842d0bee07cc3808789129a208c06d894b11ea251c465894101c600843548f21023217b4691899309b601ac0638a3b01761c4c36f845b143d031e1d482090d9206543ba80ed0aaa2c1c17e40bf876e34440874095868a022e25f84c7043603b203cc20904f20d4c11484c3064207541da4071868a4072032c01700260194038899d063e264a038c44b132610b42fb87011b9e1e22032c0710d5e1be40098065002e25dc12883791ce223fc4a38927094617943c781ad042e0d1480d8a2113161c4c1e581b704f213fc45484bd113a04cc1aa8f850b5101c603280710026005c4bb899d0412083c4c58077884217dc23040718026112c4ce406580e2267435786f9002e004c03280150cda26142518941128e241c47f8e6b0d0e091c12684cb1366262c13c84ff08620d8436e8411066604cc521829503b501c6009805f002a0ea4364809b002608241d484bf078a2762032c01500be085c032899d068a01f480e8a63048e3a02032c3a904121b2404d84c48027004c4c6405181f6110201cc4cb1851004e00981f5084e005c01c805100ca1be41be87410472264c2af8dd680cb07e414e899d1326106c00e870100e217dc4a68947129622643ed88ff11ea01944b0816f1516250c6e48ec1026a111c30683110cda1ac4194868701c209342818b41028d019614e841b132626743808071129623d44a388ff129a208c4a088790bee07e42678a3301e627846d18e6f04b2262c306824702660acc15a899880a3022c0fa805106fa005c37c87410026109c0fc87bb00e225344a5889911ea12bc223806480a3005c0fa80390e02004c038894b11ea251c465894d104622644a088d310f217dc14e841b133a1b2402f84f5084e07e406f80f31316014403c8259015215f4505894300ee17ec3068133088e12bc6dd836f165501e64ce86c900be01e4563876b1c56031c51584c9162901e614e801d133a1b2402f89d905b61b6c04d8d850dba024c04a8417045603540ac405183ea004c00b81f900720a7420d85f70e0201c44a08879129a208c079898b00be2674364889901be007403c80510796361411486db158e2a0c0ff407984b201e40bb819508f901460fa8013002e07e401c829d083617dc3808071128221e44a6882301e6262c02f899d0d92226406f801d017e0e5c563805101a638ac36e85bf082e24f47218158817f0a7400e899d0d92017c04d80be81e7109c55383b70892100c54a814d06de0dec1718167131e10ea06fc5f7053a007420d842703f203647dd84d704b629d40b182d906d60a1436e8aa7095e29644c540d383ba074c0ac40c78a4e0ef4290405180721b2402f805105b204446c240bf8be21b2402f829d003a276436d83c31b0a024c04a82650456063417e86fd02b215543068a2b01f639e4321409b953a1b6a028c03900be1b2416d82d9158e0f0c6c28a6f03fd004e045801703ea00e4009898d053a106c80d8429133a17bc43a8941128e252c4e28879119623d404d8459131611241db840305c20b9c05f899300be1b240288aa706d60b746c280c7132a28447cd40c7962a13544fd405193160edc22481e3040207b40b081590fa2284402880fb107619b40b983e2817f10a42f78875128221e41db844908060b8c3808509128e232c2678b03054e34cc0638255061a1f0c0f68aa6813717bc43a8941138a0a7420d901b08521c044ce83cb048e361403e898b08920edc28482a702c6264c06b805f0d9203ec0888ac705b609a41f1407da0360f2c6c2825b030605e4208841505660ad418280970a5e0854302829a802700e414e841b131a004c4b0898d03ea0df437c801700720a7480d842900fa11644c58449076e02fc2f7831f1282251c5538993138a21e40f1820103da017c201816102b20b841718a1101f61f4402883e3107619b413e407d83ea263401c901b08520df437c80170796091c131825b00fa262c22483b70bde1424553885d02c6078c03381aa80fb0f2c123800f140605e44a68337082901de6808617156101c62fb842b0f150156040800e807300e44bb809b131a09841ba805503c6005c2f7842910ea25344a3889911fe12bc5bc844703a2258404c80170bde21d44a488b9128e23fc5bc80e90852078c1ba894d113212bc128870110be0c6c1a582df088e0c8c4a588f5128221e457d8109042a262c036807100fa11344ca89a100ed026e7fd809a80ab) (ReplayFast.packedGroup 6 0x26342f78c01129e09445b284db053a0d141e681eb1316298c1db821c800b000404e898d068a1c04001896112ee106c2f785e3046e25044a689471296265443c894f119623fc47a87bf180200144eb8e6f094a0f2c1238b65054e1c9c26489930fd213b438985b519b60c0c4c54005868a0ea400e841b0e0219b451989930d92001400a849d02f2104449f805d0135005636483450796389477284a504862ada003c4c7097e086c528400580021c044c58a63076e117c28480450702033c3e1825509b6039401e80690045000e4ce8001013a2634001842d000a106c4c280010a0213dc1b440058006000404e898d000e0012009c0890001001e21680010bee1e1c4a388ff0e020094128868f09921bc45a4894d10be300c230894110f2140427b84d5132628444ca80870d861fa4276898b0a3a1d6c1074005800202744c68977000610b42fb8787128200144eb8fbb128e232c38084f70152264c15384cf037a25e412382550efa0f2c10e8690800b0ea4380800109ee3abc4ca8a1113261b2402f89d914ea12747dd8f9a8007000404e898d068a085c80d83cb048e1c0400189770bc614044a08947132623fc5bc86c30105000e0008701053a00541d48b110836013c2f182a71282264c4a786c900be2a1404d80a88003001c03b8013000210f400b8003000a17dc0f98029130a09dc1f580390796219433981210fae0c3c4ca403984ee0fac07d86bd0dea036428c880d11e224940a081431bea0adc30683270e9900a600b8077000a000c000800700260fdc0f986f50e82038c18f8231018a14644c98995101a23c40a189e10bea03ec3068079131609e427f813306c220d2002c0030e82001c03b8013000210f400b8029000a261413b83e905260a4425283cb10ca396410d81de800b10f401c898b0f72001201cc6bd0dea17bc78888f11a4a21ac1db85e3128e232c47f8c010fbe32243e28d11197100a621e86bd0dea17bc2f18f11128e242447f8d15191239ac2658247204a3d72002c0290365000e032800700ee004c000899d041201044c283f700aa173421e80171602264c01c84bf04e60fdc1188b01088e09e44c58425076e2ba41a3874f009621ac437857f09ce000c12589cd1156227c22b800511bd0196000899d00ca004a025c3f704e62ba41a3886b10de01cc58488ab1aed001e03b8013000210f400b89770736209402580d9041217bc4ce89751e2223c4692800703e640a403c898b04f21a4c1b9806f08162a0c296818480f317bc78888f11b9210947808d47014e3ad44a684db1046348c08c86271f0e01d2003c31f132617bc06c8977094a08bc3c18d271eba251c26d857d0b0223fc4ca80071ce204fa03bc00104c101ce267825280df12f41cd897680cb332410485cd01150156000801308aa1acc01c404d99920e843f98391045a05fc02a81aa80530e8410d80288097097c1cd843d119e131c13c80ed02ea02bc05a80c30dc6295201cc2590b9a0c02000c039009a0de435e86f904a200040098495002e019421685f7094610cc5a48b350ce625044a68947108a24942af85650ab61f5c43c885f11fe06b418d83231eb21bac644834d00da1de4395891b123224843f0884f11be222c17a8169185210142eb804b0c260b2416183cf08d101960098345009a005c01c83790d7a1be4128829d000217bc18f88670ce6264c42289250fae177c0d680e90aaa01944b08c0100de261413b83e905220fac13484a505860f2c01d88a9006e049c099406f8bde219c422825107ee2bd467b891b0e56178c4808d0880cb013400b80390002004c2f78867124a03a418f8993068a1d0414e821720360f2c454806500e609dc0374073897a04cc18581db16a606ba037c2af05523e14095815880cb13b42df86ab071608fc007404d933a00e40008013002e082412c8453131601bc1f983008073000400b8039133a013403289770df2258421684a31d6225344a3894b13261f6c46588f50d8e0146758899303e617dc0718a73061e37d42cb8555132a183426484ed106a01442904065809a00e44ce89770836005c25189471196004c00a8001063e01944c9898b0152017c13c8431082216642be893d03b62d0c09980d9051e0c62032c0170946252c47a8947119625044698879076e17dc000831f132602a42be81f70bf62434085845b0405013601c899d002625dc000801708360c7c4c986c700ca258402680730fd21a844ca84e30afa04dc4d4860d11aa04cc4e682790ade262a039c97700f2267418f89930d8e106c14782b9049e08cc03e898b14c615bc4a0894711a601dc4bb86c7068a04fc27684a5012901364bb899d08360d142f7831f132601343638073116204cc252860d07961fa43518995059637843e9407392ee267403c841b0bde0c7c4c9804d0d8e0a3c15c823300fa01ca04ac12f079616e4353811f0596102404b407d868a13fc0788805060636147234073863e264c20d898b14c615bc1db8941128e2714469807300ef26540778b4c80e725dc363841b09da16e45e686a6809b1b1c03c83450df2111c13c80ed0976093c4c58a631dca22c42b783b70a12091c2528b651282058c26489c5035602cc02684ed1329019600989770072267400b8345063e264c20d8001042e406c80e807d00be04bc0ac898b059e03ec2b783b702a2)) (q (ReplayFast.packedGroup 6 0x129404b80b10321008e645879480330004306861f0cc6265427585bd08722f4a009c003000e264c3a0823912de25dc20d8003000e264c000831f099e1d0411c809d131a1be410f8345004614dc68a85e1128e1e14531829b079212941428281048a0c0c1d384bd05aa103405681b0800f00040018007085a20544a488b9128e23fc4a6885f128213d437c801304a20de435e801b1a5e300c3ef8c89035a0c6c1e986f10e3e0bd442888530f8a230c047852b02d631cc2b34013800e0004001842d102a25044a7809d131a25dc20d801d00260064363802512c2075c4ca85bb027e13b4017898b08621a542238031148618bc2db87e9140a1f742094031813a263421884471536013c32a85ae805f038c2fe8001000610b440a894d1046250443c894708be032c05d80a504aa136c01e87ca804b1b1c11285c100be03d437e800f1b0a285a00cc001000620544a0894f0cda3a044b88c1d050e093412a837f0a35004e20d89770002000c003842d102a252c47a8947119625343ed86f909ee004c363805101522582006c57d00022cc469682351dee21ac30d84e90cde26dc63e889e800f000404e898d000e087c0018741068a009414e88290036262c018800d130a1ca476f846d14e20a4414984bd094a0ec405880b7079615d40c881ab115200dc32c80191ca10036000809d131a001c012829d0006006c4c5803112c21af41bc825110520d1410f84f50df200344ca83f700661c7c38b8035079600bc4a0894d128e234c42688cb17ba0ddc65d8528806b041c1fb80d9094a08bc01a8941129a251c469884d11962f741bb85288063170401c400d879a000c00080250036262c35e837910520a7404e898d068a001c2dd803912c20fdc018800c80730d1410f901b071603f41e5826704822ada019c0030d7a0de40d68033125a213465d400d8b7613b409286ab001a05e43ee8414805f041c000800300360944414829d0df233143c185e10bd206440178267045e00cc38f87170a1600d2019c107000606b4019892311a60ab201ac379198a1e0c2f488df1176227c3f5885509d20bd43058c2d11b6010c01f885f192500ce00080030d7a0de437c81ad141a0e0c4964031853a09a41ae8b9b008d0096000809d131a0d14003821f00061d044bb841b003a04a44b080230d8e00944c58029006204bc0bc80d71cf61042018c4a507920a1445882811aba0cea014c6c70b7613b44f589ff07960b3480240258002000c2b7845f128227144a787930e261a8c3f48269132a041c72e4023800202744c68345000607ec4c58023129e3074223804f08ea1042011c0030d5e000438d86f911f6248c4a08e71062a1e12003c0030e8200041a1809d131a1be42f785e31282251c4a4894b129e23fc45c88f5000e094435e85df003635046448675035a1bc42ad898b0ef21c7c6088795088e008c4b08f5d1bd2072a011c21714a5001e000809d131a0d1400186f90bc6252c47a8947119625044a788d30e820d0c4bb841b003a004c363802312c234744ca84ed027e12941e586a70fd20574389800719b6262a011c001013a26344bb8345042e406c03883db059e04ba009c001129222e44a388ff1282253c48380030df21c6c33686af1ce2314c4d3874d0e9612dc2a94003933a00944c980130e02000c21680208007000c0098029004a264c0968031099e1ecc3808435043e008c21f898512ee094422a80490d1e073c4a88bab11f62414481837706da234c3ed88ad0a1a2f4c2aa80330b322f742e38104806713ac585889f1bd20e52018c7010d6228cc4b788fb120a10d401189c50fb621344c2813912ed0096001857300521ecc009812d00021c04012842d0bfa0ff43c4802b0b762a8c4a084611586253c4bb841b04e200d43068a570e2603344c54025800615cc0148013000210d410f8345130a008c4bb843f004a1b0c0158995020e00c40dd860d17ba236c46a87db10e623f4550898b0066045c1ee4033843e1ecc24a844708ca119c13f8473014500c600180290f6608f41ad83590c0e0eaa012c251000615cc01487b30e0200044e48add0e260dac3b984c30732002410681e108d619aa011c7b30752002a009c02912c2000c3d98023083a25dc0128251041e298c4c587010bfa09ec2308b49128225344a3887910be23fc6018d090d1e13242678013132626142e086c307ae1cda011c0030062264c07583450f66083c53182250e02133c2fe827b128e23fc51989d70066008c4ca40339f7616f40ad80f5022a003a018c11b0066063a014c81d0001008e2be81bc802f31442684015929e271451183ad154100161e683f8800726740018961000a00542fb8001085a118452e894b11ea251c47f88cb054626540f9870101c606fc6fa80310ef2183436184ed1a8220d40a482bd01f6048a00ac41b000200142168a5d129623d44a388cb129a208c4a0894f129217dc001896103e61c0407181bf0042046468f8c8118021efc36285ed0ef201b40358569187e230445e87c50fb209341728274800b001414e8001013a26341a28701000625842f185011282251c4a5899311a6232c47f88f516f23474361899509da00544c28861094a0f2c353826705263e9c2bb8ed8802b0004002850113261c042f1894711fe2de4465800312c22504469894b11ea34744ca86c3013a) (ReplayFast.packedGroup 6 0x262c1db800108be02744c6800902a60f344b0801b043e000c66489770736209412f80f7094a12f471f803506821d2416b809103ba078403185130d8e009c4ca4009800202744c6801b043e000c66480090f72003c1ad83590a660bfc4718393112e013443281a50625003e0c881af010205e40be88e3001d00264b08001013a263400d821f0006262c22f83b7003e00c40048f27005615cc333862900b500ae4c5801f000600c479380090056000404e898d0036087c4d78555008100c64c5802b000202744c680030b9a00f42b980310eee2444361887317d500f6000809d131a006c10f800319921734261802b053a0f3402085550ee61ddc01e86cd06b60d64303403d800226bc333803d03c20caa020c961132601242678455053a0fd428685f9115e229c3ed87f8807b000404e898d000617343338a410c5e0d0200fc02b12c200044ce89751a26007c27a800d132a005401e894113c900361db800108be15f4006823505563bda01ec99d003e00ac35e800112ea0edc22f8961013a263400d821f002a16ec47d89230cd616ac3ef855510da0e1465c401f876e00040158bff1a261af414e8961013a263400d821f13261b3c00f84cf0b3214dc2f4803d0b8a329c435803f936e23f40aa8e14807b000468988c9114900ae000809d131a006c10f8003199225dc1cd84c6804f15f4382401b804e006c4c28029800202744c6846d12c217f400185ad0c4a014c0a989751dbe25f413489951cce00ba013c96101c6009c00d8001013a26340018029005600f43d980091e4e00fc2b98a3f132a0c3c08388c711a2234c3ed8bdd028618340f18666807f00ac001801b004e2584014803d1e4e0024000809d131a1ecc071829d0bfa0fd422a899302be155427e85d1135e2034706403d92c2038c00085fd013a263400185ad133a24dc3c189951282251c4a788cb11fe27e44c985bb00821204349870b08de153453d803e8057006c01389610052038c00085fd013a2634001803d02a625f43c18995128225344a38907129e208c46588ff1e9627e401589930b7613b40208693007e19342d740418002241c7a583cd140a1c3a01fc44714a21e542ba828a807b006c01389610052000404e898d000616b401e85cd007e15cc01887730eee242435686c311fa19b43448247066a0be417f833e807f000404e898d000617344b080e3004e0a742fe801b07ea11544c9815f0aaa13f426785d10eee29042cb886b101a1b340d088cd192a07945b0844713722c2c343826f135500f607180010bfa02744c680030b5a267449b8783132a25044a68947120e253c41188cb11fe3d2c4fc89930b7600ac01e8a910c12150c1588aa30c1a1fcc5d28794807b16ec2d686650cd618bc2ba87f315c900ae000809d131a000c2d681e3042629ec3f9846f05f21a4c19c816300ce064a014c001013a263452b8974804f006c010c3cd0bfa000404e898d000616b44bb89610736038c15d8a57004a29ec4ce897d0f06013c4ca8941128e253c46588ff183a27e401489928037262c21285fd007a000404e898d0006098421e801b1d6a1e2401089951282264c2dd8015130a014c4ce839f01ce1ccc0178865097612e45c383cb0aea03e40138bda802b27140018261000225fc00a401b800609840718001013a263421e898b084a17f401e86e90dea1bbc37f897514ca10044c2803f1016207c421802b10fa21b44a28aa11896006c030826b196632545a0402b800609842128001013a263421e8a65130a00fc463830f132a17f4071881f1a4623ec1db845f0b9a054c34b840505be05a419a82d10f92091c2b688e902261dcc310802b0e2618e201fc3b70002117c00189c510f22514625826b13bd00f621285fd000202744c6800304c225dc12f843d08360e6c0128789004225044c989c510f2312c34b826905be1d24061833500ae01741d24025800202744c680030dd21bd40a9802480730a4c37d80c8806f00045ef82a51d3100d600082690d960a12019c0350002000c1d084bd088e33343ca809918d2109401989df0c3a0efc2c28b48806b10942ff85eb00670004634800301320e8425e8447199a402445d816510aa0bc420340318ae61dcc3bb8713155a1b0a017c7ff044e0742012c25f073610f44678175098d008e3e087c7113e0a0c1e0401b9a460e340f7809e80330f7c1f083bb0bb9001e4bb8001013a2634001839b0026106c00e8961046e265400c87410dea0c7c00383430bc6264c4a084ed129e10f441284c700fe0fc464e40198002004c4b0841b046e26542f7809d131a000c1cd899d003239bc21e882504be275c7128791094a0a2401381f301f2034400d85c916b216cc0278ec4803728d428a81d503c212f200cc0010026258420d8237132a007404e898d0006006427a84f10b9236cc4124019933a17bc00e841b000202744c680030736264c364843d104a097c71287911dca1b7402b80c3066a1ba4793832d1e2202144a981a7034606a40278e408027000c00840078cda000400186f50d5e02ac2f14003800e264c00187410472000404e898d0df20c7c009829d105209441bc896b00361b3c3db88fb120623fc4c58419085a253c4568947124e087c66287830bbe06b462785e10bd215542b187131ba222d446f81b71142006401189851dbe11b43968293097a))) (q (q (ReplayFast.packedGroup 6 0xd0c2e680250056005c748899500620364252802d04ba00cc04c807b067a1ba428c8d27121223c42678953005d00ce5c38ed9051a0fa2018c0030b9a332400483cb10ca2c745e7812106c611b45c384bb01ae01ec0c8817b0c0a3c9c29787388057000c664801312c2001c14e8009000211543598031094a0f2c015886512a625644db89cd11b223d468e85e3132a1ba401940318312220a015c0070d6611540018cc9079600d44328f27066200e40bd8e59043606aa00bc003001200041a185cd0026258400385ef0062256c4a98959109a26dc4e684631612236447a8c01060e34744ca8017005500c600480010686004c4b080070bde00c44db89cd0a3217442318b0918020c1c3748993006a005e06c8017094900d600185cd19920024003829d0bde00041e588650066265430a814f1f8500ce2e68cc9163a2f3c1b1829708da2e1c238875900f624a2018c00900020d0c00185cd1992004c4b080070bde24244068845114e23c45438995005603642528c0f005a00bc27a804917a617246fc8144805f26543a080090002264c0c4866d0f7e1fdc39087251eed00b600486ff09aa349a015c003199200241e5824710ca2c745e7812104d22e1c25d80d7058a01ec0bd803b032203042a18604804b002400083430e82004c4b080070bde0274001898507ee009435f8073009217542b0880d108a254c014cccf0e3a071465982c6804b002400083430e82004c4b08985046e265400383f7053a17bc4c9800b00c21acc00f8025004f006c43589b71e221a042cb40258012004c4b08985000e0fdc00083430e82002c00f86b300c2264c11b8995053a006c6d88024803f001c03080090bde000404e800312b6254c43989b7139a118c625801e804b001c0098961001200041a18741130a002c3598061132608dc4ca83f7053a17bc04e8003003621ac4db89cd0043118c0b8801f8bc60c1c2178681110a06643e4401b8002000c6648c4b000b00144c5400b800e0fdc0048001013a000c00a801d001623bc47c88f1138a1f6c00d401d800e0fdc0048001013a000c4ad89530fb621cc00dc9b716120c92005c01500161bfc377800707ee000400482370bde027400187bf003626dc4e68b0918022d0c628838f0efa237c45a89b5110e227c573842f09ce0ffc1748cdb0e9e22ca00dc3f700020024001886b101a303c7bb894508ca10bc81186d8802b002c00383f70002002404e800301ca037400a88ef11f223c447a89c5129e1f6c4268103136e094c098867d0d0a162c0218f190efe0f54162401581ba0394005800707ee000400485ef013a000c008895b12a62554439884d04a619f4342858b09c220cc5f682ec8023037407280010012001c2f7809d0f7e0044338824b0772003c41888fd1731004606e80e50dfe1bbc00485ef000237a44da86110395003e42283f70002002400184e1038a22da005c00707ee000400485ef013a000c28c85e310d6203442288f112a6251c3df88cb18020034072800b026215740fe400d801200042f189471196001c1fb809d0006349c26d83248017001c00480010bc6251c47f8c890bde232c600851912a623c43df8941108a203443583f7013a000c07282ef02621f1c2c584e1110a19fc4d9842e800f001c004c013000202744c680030012106c4bb801d073610f4012882504be036400580210bfa262c21287891282253443c88230d2e0b7c061833500ce1544016819b010a078c0498091068212f2005c00912ee000c009801d04be000404e898d104a10f41cd841b043e30f400580f7094a013c25e898b02a600d471f874905ae0d0404881dd03c2018c28a86c7132a19b460e857d18b90026000801312c2002404e898d00060fdc4c2843d00a60e7c4ce89750d7a00342fe80e3005225f43c1898b132a25044a38879120e253c46588ff006e322437b802f170e12ec019400d8012004c4b083f7130a000404e898d0006003400a800e8013000c0088001013a263400d8003001a00244c2841b0036009c007c961000202744c6821f00063324029899d12ea0e7c3c18f11128e235449288cb11fe007c69d8993001e0d6c1ac86590a661b4446588ff1a76264c35e8c890fbe000c0008c011a2a1f3426a88bb0d5215fc06c83cb10ca1ccc4ca861b0201009e00489850836006c00ac5e1000202744c6821f00063324029899d12ea1af400a88c711f6248c4ea801f001e3c8c4c9401f8d7a000438d8e710e9a0dac14f84bd088e1b2a00ac003000202744c68053133a17844a7801f001e005200fc94f120e000460e8bdf088e33aa007c21f1992007c441800e803f087c664802f0b762e1c02c8676802b000404e898d0006014c4ce86bd12ea17a42f0829d12c2087c66489930d9e133c02480271a2a229c4a38bd3102a138c00a8781183a265422387fe802b3324430800f894a06440d7807b170e2772004c001003602744c680030012003610f8cc90f72003c1ad83590a660e4c43283ca8013262c000809d131a00243d9897502a6258400f8d130056264c0068995002a202c46388fb124625043c18cc5000202744c6800902a61f7c35e87b312ea32241db8bff12c2006c01880dd0b1a0bba018cc0b19862fb4102886d12aa3132015c001076e2ffc689845f0a6e17a4013886b114e329c59885c4804f133c35e803e803f) (ReplayFast.packedGroup 4 0x31ac3c389951282252c483894f11ea003c008802b07b200c406c84a5005a00cc04c802e8023003c0018cc9001200041a183d8801f00242f7800100161e1c4a0894f138a001c635899309ee26540018cc90026258414e898507ee003400280610d66006a002c741001217bc0008787129a25044a588f5000e0fdc0e68947119630043ed894f138a273404e8005177e303c2cb877d09b632e400784650bba092c5a040058e8200242f780010f0e25344a0894b11ea001c0e689471196300447f894f120e273463584f7053a02740728011001e34e4644867f0b1604344d9802300090036004894d1282004c4b08001129623d400383f70bde07344a388cb1802252445c88ff138a26744ba86bd0b461f7c33a8c89137a2d0400c400b8006332400b83d90012004c4b08007053a17bc0008985046e0fdc4ca800d0e82002c22a80610d66007c0138009002625844c2800707ee0a7400687410016007c359806108aa000411b89950bde0274001801b10d621c44db89cd11ea0082005c00707ee000400485ef013a000c00a800b003a01cc02485d50ac220344228028801b001c0098961000200242f7899d12ea1af428c85e310d6203447889531282251c00687bf1a4a168c47f80e501ba1f4464487c4802f000c66480090026258400385ef0002)) (q (ReplayFast.packedGroup 3 0x1600989610012000400580e30bde07cc0468995000e000c4c283f71602264c21e800d0e82004400a8005084a003a00ac00700122c04071802d03e617bc00086ad0d6613b40a486ef078d004600380091602038c01685ef12b6254c4ac87db136e273447a8c9518a20c1c61f8d1e801f0004071802d0012001c2f78003001e26dc4e68b0904a614644bc8c2918a20c1c1c78ce90d0a1df44da885504d61fd4179834d15f1003e003800907ee2c0400080e3005a07cc04e8003101a21144788c9503ca050c4998d1f038a03fc5f3856905823f2c460400d801225d400685e28017002400385ef0002000c664800b09ee) (q (ReplayFast.packedGroup 2 0x1d2002c003001a1734002801312c20024000800b01c617bc0f9808d132a001c14e8419084a262c312846d1dbe12f45e28bcf0316219420580af0dd21d541898d271072133c2388992801b004c4b080090002002c07185ef000a00b4001899d068625d47ae85190afe23c44a9843d0f7e07dc09e8dd118ad) (ReplayFast.packedGroup 1 0x809d131a004c00380090bde000c4b0800b01c600b40068741000a31ac3c38b47129a251c47888231196347c08c8597014215a446287eb09b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264141 : (runProg 6 (evenMask 217) (s2264141,get4 s2264141 0) p2264141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h59 h60 h61 h64 h90 h92 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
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
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2264141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,Z778,Z1459,Z2359⟩,⟨⟨Z290,Z3599,Z290,Z290⟩,Z944,Z1591,(R u50 Z2553 50)⟩,⟨⟨Z497,Z3780,Z497,Z497⟩,Z1060,Z1830,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z641,(R (R Z4014 u60 60) u124 124),Z641,Z641⟩,Z1199,(R u57 (R u42 Z2074 42) 57),(R u62 Z3178 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R u1 Z45 1),(R u1 Z45 1)⟩,Z801,Z1508,(R Z2404 u39 39)⟩,⟨⟨(R u7 Z338 7),Z3645,(R u7 Z338 7),(R u7 Z338 7)⟩,Z972,Z1614,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z535,Z3825,Z535,Z535⟩,Z1101,Z1867,Z2817⟩,⟨Z682,Z1222,(R (R Z2193 u44 44) u59 59),Z3257⟩⟩,⟨⟨⟨Z156,Z3506,Z156,Z156⟩,(R u65 Z843 65),Z1540,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z386,Z3691,Z386,Z386⟩,Z992,(R Z1655 u92 92),Z2666⟩,⟨⟨(R Z568 u44 44),Z3873,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u7 Z1132 7),(R u101 Z1932 101),Z2859⟩,⟨(R u7 Z716 7),(R Z1256 u26 26),Z2267,Z3319⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3545,(R Z188 u67 67),(R Z188 u67 67)⟩,Z902,Z1568,Z2482⟩,⟨⟨Z451,Z3739,Z451,Z451⟩,Z1025,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u101 Z2729 101)⟩,⟨⟨(R Z598 u92 92),(R (R Z3957 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u71 Z1171 71),Z2029,Z2897⟩,⟨(R u71 Z751 71),(R Z1366 u59 59),Z2329,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R u65 Z21 65),(R u65 Z21 65)⟩,Z785,(R Z1472 u61 61),(R (R Z2380 u106 106) u126 126)⟩,⟨⟨(R Z298 u69 69),Z3610,(R Z298 u69 69),(R Z298 u69 69)⟩,Z950,Z1597,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z509,Z3786,Z509,Z509⟩,(R Z1075 u69 69),(R Z1842 u44 44),Z2795⟩,⟨⟨(R Z651 u69 69),Z4057,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1203,(R u42 Z2124 42),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3471,(R u65 Z64 65),(R u65 Z64 65)⟩,Z806,(R u62 Z1515 62),Z2409⟩,⟨⟨(R u7 Z343 7),Z3654,(R u7 Z343 7),(R u7 Z343 7)⟩,Z977,Z1627,(R Z2645 u123 123)⟩,⟨⟨(R Z544 u67 67),Z3829,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1107,(R u37 Z1885 37),(R Z2831 u39 39)⟩,⟨Z696,Z1226,Z2203,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z161,Z3512,Z161,Z161⟩,Z865,Z1554,Z2462⟩,⟨⟨(R u1 Z398 1),Z3708,(R u1 Z398 1),(R u1 Z398 1)⟩,Z996,Z1712,Z2692⟩,⟨⟨(R Z572 u44 44),Z3877,(R Z572 u44 44),(R Z572 u44 44)⟩,(R u7 Z1141 7),(R u101 Z1937 101),Z2875⟩,⟨(R u7 Z723 7),(R u122 (R u90 Z1334 90) 122),(R (R Z2275 u106 106) u124 124),Z3324⟩⟩,⟨⟨⟨Z259,Z3572,Z259,Z259⟩,Z917,Z1578,Z2486⟩,⟨⟨(R Z461 u26 26),Z3754,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1034,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2753⟩,⟨⟨Z609,Z3973,Z609,Z609⟩,Z1177,(R Z2034 u39 39),Z2901⟩,⟨Z764,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u62 (R u42 Z2335 42) 62),Z3375⟩⟩⟩,⟨⟨⟨⟨Z35,Z3436,Z35,Z35⟩,Z791,(R (R Z1496 u89 89) u125 125),Z2385⟩,⟨⟨(R u71 Z320 71),Z3615,(R u71 Z320 71),(R u71 Z320 71)⟩,Z958,Z1604,Z2594⟩,⟨⟨Z520,Z3792,Z520,Z520⟩,Z1080,Z1851,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z668,Z4110,Z668,Z668⟩,Z1210,(R (R (R u42 Z2140 42) u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3479,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z814 1),(R u90 Z1527 90),Z2418⟩,⟨⟨(R u71 Z363 71),Z3661,(R u71 Z363 71),(R u71 Z363 71)⟩,Z982,(R Z1631 u64 64),(R u50 Z2650 50)⟩,⟨⟨Z548,Z3835,Z548,Z548⟩,Z1121,(R u101 Z1901 101),Z2837⟩,⟨Z702,Z1231,(R Z2218 u105 105),Z3300⟩⟩,⟨⟨⟨Z180,Z3521,Z180,Z180⟩,(R u50 Z877 50),Z1558,Z2466⟩,⟨⟨(R u65 Z415 65),Z3715,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1002,(R u42 Z1727 42),Z2700⟩,⟨⟨Z577,Z3881,Z577,Z577⟩,(R u7 Z1148 7),(R u101 Z1941 101),(R Z2885 u64 64)⟩,⟨(R u71 Z736 71),Z1347,(R u37 Z2285 37),Z3332⟩⟩,⟨⟨⟨Z267,Z3578,Z267,Z267⟩,Z924,Z1582,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z477,Z3759,Z477,Z477⟩,(R Z1046 u5 5),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u50 Z2760 50)⟩,⟨⟨(R Z621 u5 5),Z3982,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1187,Z2053,Z2908⟩,⟨Z770,(R (R Z1393 u89 89) u123 123),(R u42 Z2342 42),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3445,(R u1 Z41 1),(R u1 Z41 1)⟩,Z797,Z1500,Z2392⟩,⟨⟨Z334,Z3619,Z334,Z334⟩,(R Z968 u67 67),Z1608,(R Z2616 u59 59)⟩,⟨⟨Z526,Z3820,Z526,Z526⟩,Z1094,Z1856,Z2810⟩,⟨⟨Z677,Z4158,Z677,Z677⟩,Z1217,Z2170,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,(R u1 Z828 1),(R u90 Z1532 90),(R Z2432 u103 103)⟩,⟨⟨(R u71 Z367 71),Z3668,(R u71 Z367 71),(R u71 Z367 71)⟩,Z988,Z1641,Z2657⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,Z1126,(R u37 Z1908 37),Z2850⟩,⟨(R u7 Z707 7),(R u57 Z1250 57),(R (R Z2222 u105 105) u123 123),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z184,Z3528,Z184,Z184⟩,Z891,Z1563,Z2473⟩,⟨⟨Z440,Z3722,Z440,Z440⟩,(R Z1020 u92 92),(R u50 Z1731 50),(R u37 Z2712 37)⟩,⟨⟨(R Z593 u92 92),Z3885,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u71 Z1163 71),Z2023,Z2890⟩,⟨(R u71 Z745 71),Z1362,(R u101 Z2304 101),Z3338⟩⟩,⟨⟨⟨Z285,Z3589,Z285,Z285⟩,Z935,Z1586,(R u50 Z2542 50)⟩,⟨⟨(R Z488 u106 106),Z3764,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1051,Z1822,(R u50 Z2766 50)⟩,⟨⟨Z631,Z3998,Z631,Z631⟩,Z1195,Z2057,(R u57 Z2926 57)⟩,⟨Z774,Z1411,(R u62 (R u42 Z2346 42) 62),Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R u1 Z6 1),(R u1 Z6 1)⟩,Z780,(R Z1469 u61 61),Z2370⟩,⟨⟨Z293,Z3601,Z293,Z293⟩,Z945,Z1592,(R u50 Z2557 50)⟩,⟨⟨Z499,Z3782,Z499,Z499⟩,Z1067,Z1831,(R u50 Z2772 50)⟩,⟨⟨Z644,Z4034,Z644,Z644⟩,Z1200,(R u57 Z2076 57),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨Z61,Z3458,Z61,Z61⟩,Z802,(R u62 Z1509 62),(R Z2406 u39 39)⟩,⟨⟨(R u7 Z339 7),Z3651,(R u7 Z339 7),(R u7 Z339 7)⟩,Z974,Z1617,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z538,Z3826,Z538,Z538⟩,Z1102,Z1868,Z2821⟩,⟨Z683,Z1223,(R (R Z2194 u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z158,Z3508,Z158,Z158⟩,(R u65 Z849 65),(R u90 Z1543 90),(R Z2457 u44 44)⟩,⟨⟨Z387,Z3694,Z387,Z387⟩,Z993,Z1656,Z2679⟩,⟨⟨(R Z569 u44 44),Z3874,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u7 Z1135 7),(R u101 Z1933 101),Z2862⟩,⟨(R u7 Z719 7),(R u90 Z1331 90),(R (R Z2270 u106 106) u124 124),Z3321⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3546,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u90 Z904 90),Z1569,Z2483⟩,⟨⟨(R u42 Z453 42),Z3750,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1028,Z1765,(R u101 Z2736 101)⟩,⟨⟨Z599,Z3961,Z599,Z599⟩,(R u71 Z1172 71),Z2030,Z2898⟩,⟨Z758,(R Z1367 u59 59),(R u42 Z2330 42),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,Z787,(R Z1473 u61 61),(R (R Z2381 u106 106) u126 126)⟩,⟨⟨(R u7 Z304 7),Z3612,(R u7 Z304 7),(R u7 Z304 7)⟩,Z952,Z1598,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,Z1076,(R Z1843 u44 44),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z652,(R (R Z4062 u60 60) u124 124),Z652,Z652⟩,Z1205,(R u42 Z2126 42),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,(R u65 Z65 65),(R u65 Z65 65)⟩,Z808,(R u62 Z1516 62),Z2411⟩,⟨⟨(R u7 Z344 7),Z3656,(R u7 Z344 7),(R u7 Z344 7)⟩,Z979,(R Z1628 u64 64),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z545 u67 67),Z3830,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1108,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2832 u39 39)⟩,⟨Z699,Z1227,Z2205,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3514,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u50 Z868 50),Z1555,Z2463⟩,⟨⟨(R u1 Z401 1),Z3710,(R u1 Z401 1),(R u1 Z401 1)⟩,Z997,(R u42 Z1723 42),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z573,Z3878,Z573,Z573⟩,(R u7 Z1143 7),(R u101 Z1938 101),(R Z2880 u64 64)⟩,⟨(R u7 Z725 7),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2276,Z3325⟩⟩,⟨⟨⟨Z261,Z3574,Z261,Z261⟩,Z919,Z1579,Z2487⟩,⟨⟨Z467,Z3756,Z467,Z467⟩,Z1036,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u50 Z2754 50)⟩,⟨⟨Z612,Z3976,Z612,Z612⟩,Z1182,Z2049,Z2905⟩,⟨Z765,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u62 Z2339 62),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3437,(R u1 Z36 1),(R u1 Z36 1)⟩,Z794,(R Z1497 u125 125),Z2386⟩,⟨⟨(R u71 Z321 71),Z3616,(R u71 Z321 71),(R u71 Z321 71)⟩,Z961,Z1605,Z2600⟩,⟨⟨Z522,Z3801,Z522,Z522⟩,Z1083,Z1852,Z2806⟩,⟨⟨Z674,(R (R Z4111 u60 60) u124 124),Z674,Z674⟩,Z1212,(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3483,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z817 1),Z1528,Z2420⟩,⟨⟨(R u71 Z364 71),Z3663,(R u71 Z364 71),(R u71 Z364 71)⟩,Z983,(R Z1632 u64 64),(R u50 Z2651 50)⟩,⟨⟨Z549,Z3837,Z549,Z549⟩,Z1123,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2839⟩,⟨Z703,Z1232,(R (R Z2219 u105 105) u123 123),Z3310⟩⟩,⟨⟨⟨Z181,Z3524,Z181,Z181⟩,(R u50 Z880 50),Z1559,Z2470⟩,⟨⟨(R u65 Z418 65),Z3716,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1008,(R u50 Z1728 50),(R u37 Z2703 37)⟩,⟨⟨Z579,Z3882,Z579,Z579⟩,(R u7 Z1149 7),Z1957,Z2886⟩,⟨(R u71 Z739 71),Z1353,(R u37 Z2291 37),Z3333⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3579,(R Z269 u5 5),(R Z269 u5 5)⟩,Z926,Z1583,(R u57 Z2499 57)⟩,⟨⟨(R u90 Z478 90),Z3760,(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1047 u5 5),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u62 Z2762 62)⟩,⟨⟨(R Z625 u5 5),Z3994,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1191,Z2054,Z2909⟩,⟨Z771,Z1399,(R u62 Z2343 62),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3446,(R u1 Z42 1),(R u1 Z42 1)⟩,Z798,Z1502,Z2394⟩,⟨⟨(R u7 Z335 7),Z3620,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z969 u67 67),Z1609,(R Z2618 u59 59)⟩,⟨⟨Z529,Z3821,Z529,Z529⟩,Z1098,Z1858,Z2811⟩,⟨⟨Z678,(R (R Z4159 u60 60) u124 124),Z678,Z678⟩,Z1219,Z2188,Z3245⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,(R u1 Z830 1),Z1534,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z368 71),Z3670,(R u71 Z368 71),(R u71 Z368 71)⟩,Z989,Z1642,(R u50 Z2659 50)⟩,⟨⟨Z558,Z3861,Z558,Z558⟩,Z1127,(R u37 Z1909 37),(R Z2855 u103 103)⟩,⟨(R u7 Z710 7),(R u57 Z1251 57),Z2254,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z185,Z3530,Z185,Z185⟩,(R u90 Z892 90),Z1564,Z2474⟩,⟨⟨Z441,Z3724,Z441,Z441⟩,(R Z1021 u92 92),(R u50 (R u42 Z1732 42) 50),(R u37 Z2716 37)⟩,⟨⟨(R Z595 u92 92),Z3886,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u71 Z1165 71),Z2025,Z2893⟩,⟨(R u71 Z746 71),(R Z1363 u59 59),(R u101 Z2311 101),Z3339⟩⟩,⟨⟨⟨Z287,Z3591,Z287,Z287⟩,(R Z938 u3 3),Z1588,(R u50 Z2544 50)⟩,⟨⟨Z493,Z3775,Z493,Z493⟩,Z1054,Z1824,(R u62 Z2767 62)⟩,⟨⟨Z632,Z4000,Z632,Z632⟩,Z1196,(R Z2059 u103 103),(R u57 Z2927 57)⟩,⟨Z775,(R (R Z1418 u26 26) u60 60),(R u42 Z2347 42),Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,Z782,(R Z1470 u61 61),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨(R Z295 u69 69),Z3602,(R Z295 u69 69),(R Z295 u69 69)⟩,Z947,Z1594,(R u50 Z2560 50)⟩,⟨⟨Z500,Z3783,Z500,Z500⟩,(R Z1072 u69 69),Z1837,(R u62 Z2773 62)⟩,⟨⟨(R Z647 u69 69),(R (R Z4047 u60 60) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1201,(R u57 Z2080 57),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,Z803,(R u62 Z1510 62),(R Z2407 u39 39)⟩,⟨⟨(R u7 Z341 7),Z3652,(R u7 Z341 7),(R u7 Z341 7)⟩,Z975,Z1618,(R Z2643 u113 113)⟩,⟨⟨(R Z540 u67 67),Z3827,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1103,Z1869,Z2824⟩,⟨Z687,Z1224,(R (R Z2195 u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z159,Z3509,Z159,Z159⟩,(R (R Z859 u89 89) u113 113),(R Z1550 u126 126),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z389 1),Z3696,(R u1 Z389 1),(R u1 Z389 1)⟩,Z994,(R Z1657 u92 92),Z2680⟩,⟨⟨(R Z570 u44 44),Z3875,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u7 Z1137 7),(R u101 Z1934 101),Z2865⟩,⟨(R u7 Z720 7),(R u122 (R u90 Z1332 90) 122),(R (R Z2272 u106 106) u124 124),Z3322⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3550,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u90 Z907 90),Z1571,Z2484⟩,⟨⟨(R u42 Z455 42),Z3752,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1030,Z1773,(R u101 Z2742 101)⟩,⟨⟨Z602,Z3963,Z602,Z602⟩,(R u71 Z1174 71),Z2031,Z2899⟩,⟨Z759,Z1384,(R u62 Z2332 62),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,Z1487,Z2382⟩,⟨⟨(R u7 Z305 7),Z3613,(R u7 Z305 7),(R u7 Z305 7)⟩,Z954,Z1600,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R Z515 u3 3),Z3789,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1077,(R Z1844 u44 44),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z663,(R (R Z4076 u60 60) u124 124),Z663,Z663⟩,Z1206,(R u42 Z2135 42),Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3475,(R u65 Z66 65),(R u65 Z66 65)⟩,Z809,(R u62 Z1520 62),Z2414⟩,⟨⟨(R u71 Z361 71),Z3658,(R u71 Z361 71),(R u71 Z361 71)⟩,Z980,(R Z1629 u64 64),Z2647⟩,⟨⟨Z546,Z3832,Z546,Z546⟩,Z1109,(R u101 Z1891 101),Z2833⟩,⟨Z700,Z1228,Z2214,Z3298⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3515,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u50 Z871 50),Z1556,Z2464⟩,⟨⟨(R u1 Z402 1),Z3712,(R u1 Z402 1),(R u1 Z402 1)⟩,Z999,(R u50 Z1724 50),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z574,Z3879,Z574,Z574⟩,(R u7 Z1145 7),(R u101 Z1939 101),(R Z2881 u64 64)⟩,⟨Z728,Z1341,(R u37 Z2278 37),Z3327⟩⟩,⟨⟨⟨Z264,Z3575,Z264,Z264⟩,Z921,Z1580,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u90 Z469 90),Z3757,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1038,Z1799,(R u62 Z2755 62)⟩,⟨⟨Z618,(R (R Z3977 u60 60) u124 124),Z618,Z618⟩,Z1183,Z2051,Z2906⟩,⟨Z768,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u42 Z2340 42),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,Z795,(R (R Z1498 u89 89) u125 125),Z2388⟩,⟨⟨(R u71 Z330 71),Z3617,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z964 u67 67),Z1606,Z2613⟩,⟨⟨Z523,Z3806,Z523,Z523⟩,Z1087,Z1853,Z2807⟩,⟨⟨Z675,(R (R Z4144 u60 60) u124 124),Z675,Z675⟩,Z1213,(R (R u42 Z2142 42) u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3486,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z823 1),Z1529,Z2427⟩,⟨⟨(R u71 Z365 71),Z3665,(R u71 Z365 71),(R u71 Z365 71)⟩,Z985,Z1634,Z2653⟩,⟨⟨Z551,Z3840,Z551,Z551⟩,Z1124,(R u37 Z1906 37),Z2841⟩,⟨Z704,Z1233,(R (R Z2220 u105 105) u123 123),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z182,Z3525,Z182,Z182⟩,(R u50 Z883 50),Z1560,Z2471⟩,⟨⟨(R u65 Z424 65),Z3718,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1017 u92 92),(R u50 (R u42 Z1729 42) 50),(R u37 Z2706 37)⟩,⟨⟨Z581,Z3883,Z581,Z581⟩,(R u71 Z1158 71),Z2011,Z2887⟩,⟨(R u71 Z740 71),Z1355,(R u37 Z2294 37),Z3335⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3585,(R Z270 u5 5),(R Z270 u5 5)⟩,Z928,Z1584,(R u57 Z2503 57)⟩,⟨⟨(R u90 Z480 90),Z3762,(R u90 Z480 90),(R u90 Z480 90)⟩,(R Z1049 u5 5),Z1818,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z626,Z3995,Z626,Z626⟩,Z1193,Z2055,Z2910⟩,⟨Z772,Z1400,Z2344,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,Z799,Z1503,Z2398⟩,⟨⟨(R u7 Z336 7),Z3642,(R u7 Z336 7),(R u7 Z336 7)⟩,Z970,Z1611,(R Z2619 u59 59)⟩,⟨⟨Z531,Z3823,Z531,Z531⟩,Z1099,Z1865,Z2813⟩,⟨⟨Z679,(R (R Z4162 u60 60) u124 124),Z679,Z679⟩,Z1220,(R (R Z2191 u44 44) u59 59),Z3246⟩⟩,⟨⟨⟨Z152,Z3503,Z152,Z152⟩,Z833,(R u90 Z1537 90),Z2435⟩,⟨⟨(R u71 Z369 71),Z3689,(R u71 Z369 71),(R u71 Z369 71)⟩,Z990,(R Z1653 u92 92),(R u50 Z2660 50)⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,Z1128,(R u37 Z1910 37),(R Z2856 u103 103)⟩,⟨(R u7 Z713 7),(R u57 Z1253 57),Z2256,Z3317⟩⟩,⟨⟨⟨Z186,Z3531,Z186,Z186⟩,(R u90 Z895 90),Z1565,Z2476⟩,⟨⟨(R u42 Z444 42),Z3733,(R u42 Z444 42),(R u42 Z444 42)⟩,(R Z1022 u92 92),Z1751,(R u37 Z2719 37)⟩,⟨⟨(R Z596 u92 92),Z3944,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u71 Z1167 71),Z2026,Z2894⟩,⟨(R u71 Z748 71),(R Z1364 u59 59),(R u101 Z2317 101),Z3341⟩⟩,⟨⟨⟨Z288,Z3593,Z288,Z288⟩,(R Z940 u3 3),Z1589,(R u50 Z2547 50)⟩,⟨⟨Z494,Z3776,Z494,Z494⟩,Z1056,Z1825,(R u62 Z2768 62)⟩,⟨⟨Z635,Z4001,Z635,Z635⟩,Z1197,(R u57 (R u42 Z2067 42) 57),(R u57 Z2928 57)⟩,⟨Z776,Z1447,(R u62 (R u42 Z2348 42) 62),Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3427,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z783,(R Z1471 u61 61),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨(R Z296 u69 69),Z3604,(R Z296 u69 69),(R Z296 u69 69)⟩,Z948,Z1595,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,(R Z1073 u69 69),(R Z1839 u44 44),Z2783⟩,⟨⟨(R Z649 u69 69),Z4050,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1202,(R u42 Z2122 42),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R u65 Z63 65),(R u65 Z63 65)⟩,Z804,Z1514,(R Z2408 u39 39)⟩,⟨⟨(R u7 Z342 7),Z3653,(R u7 Z342 7),(R u7 Z342 7)⟩,Z976,Z1620,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z541 u67 67),Z3828,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1104,Z1870,(R Z2829 u39 39)⟩,⟨Z689,Z1225,(R Z2196 u59 59),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z160,Z3510,Z160,Z160⟩,Z864,Z1553,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z392 1),Z3707,(R u1 Z392 1),(R u1 Z392 1)⟩,Z995,(R Z1658 u92 92),Z2683⟩,⟨⟨(R Z571 u44 44),Z3876,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u7 Z1139 7),(R u101 Z1936 101),Z2869⟩,⟨(R u7 Z722 7),(R u122 (R u90 Z1333 90) 122),(R (R Z2273 u106 106) u124 124),Z3323⟩⟩,⟨⟨⟨Z247,Z3559,Z247,Z247⟩,(R Z913 u114 114),Z1572,Z2485⟩,⟨⟨(R u42 Z458 42),Z3753,(R u42 Z458 42),(R u42 Z458 42)⟩,Z1032,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z605,Z3972,Z605,Z605⟩,(R u71 Z1175 71),(R Z2033 u39 39),Z2900⟩,⟨Z761,(R (R Z1388 u89 89) u92 92),Z2333,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3434,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z790,(R (R Z1495 u89 89) u125 125),Z2383⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3614,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z956,Z1603,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R Z519 u3 3),Z3791,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1079,Z1849,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z664,Z4109,Z664,Z664⟩,Z1209,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3231⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3477,(R u65 Z67 65),(R u65 Z67 65)⟩,Z811,(R Z1521 u26 26),Z2415⟩,⟨⟨(R u71 Z362 71),Z3660,(R u71 Z362 71),(R u71 Z362 71)⟩,Z981,(R Z1630 u64 64),(R u50 Z2648 50)⟩,⟨⟨Z547,Z3833,Z547,Z547⟩,Z1111,(R u101 Z1892 101),Z2834⟩,⟨Z701,Z1229,(R (R Z2217 u105 105) u123 123),Z3299⟩⟩,⟨⟨⟨Z179,Z3519,Z179,Z179⟩,Z876,Z1557,Z2465⟩,⟨⟨Z410,Z3713,Z410,Z410⟩,Z1000,(R u50 (R u42 Z1726 42) 50),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,(R u7 Z1146 7),(R u101 Z1940 101),(R Z2883 u64 64)⟩,⟨(R u71 Z733 71),Z1346,(R u37 Z2281 37),Z3328⟩⟩,⟨⟨⟨Z265,Z3577,Z265,Z265⟩,Z922,Z1581,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u90 Z472 90),Z3758,(R u90 Z472 90),(R u90 Z472 90)⟩,(R Z1044 u5 5),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R Z620 u5 5),Z3979,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1184,Z2052,Z2907⟩,⟨Z769,(R (R Z1392 u92 92) u123 123),(R u62 (R u42 Z2341 42) 62),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3443,(R u1 Z40 1),(R u1 Z40 1)⟩,Z796,(R (R Z1499 u89 89) u125 125),Z2389⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3618,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z966 u67 67),Z1607,(R Z2615 u59 59)⟩,⟨⟨Z525,Z3818,Z525,Z525⟩,Z1092,Z1854,Z2808⟩,⟨⟨Z676,(R (R Z4150 u60 60) u124 124),Z676,Z676⟩,Z1215,(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z827 1),(R u90 Z1531 90),(R Z2430 u103 103)⟩,⟨⟨(R u71 Z366 71),Z3666,(R u71 Z366 71),(R u71 Z366 71)⟩,Z987,Z1636,Z2654⟩,⟨⟨Z552,Z3841,Z552,Z552⟩,Z1125,(R u37 Z1907 37),Z2843⟩,⟨Z705,(R u57 Z1248 57),(R Z2221 u123 123),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z183,Z3527,Z183,Z183⟩,(R Z885 u26 26),Z1562,Z2472⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3719,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1018 u92 92),(R u42 Z1730 42),(R u37 Z2710 37)⟩,⟨⟨Z583,Z3884,Z583,Z583⟩,(R u71 Z1161 71),Z2022,Z2889⟩,⟨(R u71 Z742 71),Z1358,(R Z2299 u61 61),Z3337⟩⟩,⟨⟨⟨Z284,Z3586,Z284,Z284⟩,Z932,Z1585,(R u57 Z2506 57)⟩,⟨⟨(R u90 Z483 90),Z3763,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1050,Z1819,(R u50 Z2765 50)⟩,⟨⟨Z628,(R (R Z3996 u60 60) u124 124),Z628,Z628⟩,Z1194,Z2056,Z2911⟩,⟨Z773,Z1402,(R u62 Z2345 62),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,Z800,(R u62 Z1504 62),Z2401⟩,⟨⟨(R u7 Z337 7),Z3644,(R u7 Z337 7),(R u7 Z337 7)⟩,Z971,Z1612,(R Z2620 u59 59)⟩,⟨⟨Z532,Z3824,Z532,Z532⟩,Z1100,Z1866,Z2815⟩,⟨⟨Z680,(R (R Z4166 u60 60) u124 124),Z680,Z680⟩,Z1221,(R Z2192 u44 44),Z3247⟩⟩,⟨⟨⟨Z155,Z3505,Z155,Z155⟩,(R u65 Z840 65),(R u90 Z1538 90),Z2437⟩,⟨⟨(R u71 Z370 71),Z3690,(R u71 Z370 71),(R u71 Z370 71)⟩,Z991,(R Z1654 u92 92),(R u50 Z2663 50)⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,Z1129,(R u37 Z1912 37),(R Z2858 u103 103)⟩,⟨(R u7 Z714 7),(R u57 Z1254 57),Z2258,Z3318⟩⟩,⟨⟨⟨Z187,Z3534,Z187,Z187⟩,(R u90 Z901 90),Z1566,Z2477⟩,⟨⟨(R u42 Z447 42),Z3735,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1023,(R (R (R Z1759 u97 97) u106 106) u114 114),(R Z2722 u61 61)⟩,⟨⟨(R Z597 u92 92),Z3945,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u71 Z1169 71),Z2028,Z2896⟩,⟨(R u71 Z749 71),(R Z1365 u59 59),(R (R Z2325 u105 105) u125 125),Z3351⟩⟩,⟨⟨⟨Z289,Z3596,Z289,Z289⟩,(R Z943 u3 3),Z1590,(R u50 Z2551 50)⟩,⟨⟨Z496,Z3778,Z496,Z496⟩,Z1058,Z1828,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z637,Z4002,Z637,Z637⟩,Z1198,(R u57 (R u42 Z2070 42) 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z777,Z1449,(R u62 Z2349 62),Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264141 ok2264141)
