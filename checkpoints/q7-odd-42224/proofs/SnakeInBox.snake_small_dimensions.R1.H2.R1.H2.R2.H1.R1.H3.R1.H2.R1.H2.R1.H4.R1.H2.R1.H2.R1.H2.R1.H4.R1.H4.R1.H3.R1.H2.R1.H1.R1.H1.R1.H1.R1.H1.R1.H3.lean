import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2470572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 1695816) (lf 12013854883) (lf 12013854883)) (lf 106115557073053) (lf 9003074085041039229092)) (node (node (lf 253969) (lf 3375473) (lf 253969) (lf 253969)) (lf 128104984289445) (lf 565315) (lf 62129722466349)) (node (node (lf 118209782161559) (lf 10201096216) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 132506252353681) (lf 1007667)) (node (node (lf 121508719730837) (lf 647220) (lf 121508719730837) (lf 121508719730837)) (lf 105015777091751) (lf 139103053766813) (lf 1139548161054703804))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 16107044943) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956063) (lf 9076870068535266394278)) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 1026932878448541828) (lf 139104396091565)) (node (node (lf 101715631349911) (lf 105563585773596) (lf 101715631349911) (lf 101715631349911)) (lf 132503030849709) (lf 134155184259268) (lf 1859763)) (node (node (lf 10805829783) (lf 117659958689846) (lf 10805829783) (lf 10805829783)) (lf 101717040758936) (lf 123710025195735) (lf 1148555360443547838))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 62129454227497)) (node (node (lf 1812127763) (lf 12214255623) (lf 1812127763) (lf 1812127763)) (lf 90673421238059478307602444) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 10404368998033204142098) (lf 11274838056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1466419) (lf 712777) (lf 7986667575)) (node (node (lf 53330676293661) (lf 138550948364346) (lf 53330676293661) (lf 53330676293661)) (lf 9224227824150620029098) (lf 123710025212113) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 11806208975238779502624) (lf 7449960491)) (node (node (lf 10268876947) (lf 15301927012) (lf 10268876947) (lf 10268876947)) (lf 3154468903) (lf 14832738445) (lf 13577312605488510992464)) (node (node (lf 51129505521691) (lf 13087637548) (lf 51129505521691) (lf 51129505521691)) (lf 1387141674136125460) (lf 14967070875) (lf 17114833147)) (node (node (lf 123708011454621) (lf 1597519) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 15369789603) (lf 3326235)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 15435874376) (lf 1351717) (lf 1351717)) (lf 864795044787617948) (lf 9003074085041038983332)) (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (lf 8560118009301034123428) (lf 1614019) (lf 110016824881924623630630988)) (node (node (lf 6715326495144419672198) (lf 13892780056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416605737) (lf 1728595) (lf 2056437)) (node (node (lf 8117414157133615939724) (lf 15301640244) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015642742935) (lf 139103322218701) (lf 1139544861982818492))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 17046683727) (lf 95119098552453) (lf 95119098552453)) (lf 69823216705567) (lf 9076870067985174806694)) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 963883583311200390) (lf 130307497500845)) (node (node (lf 6789122479188201341064) (lf 117658213859356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106114751766697) (lf 1098999269451923604) (lf 2072821)) (node (node (lf 12819095707) (lf 131953610063926) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665770) (lf 123710025162911) (lf 3162371))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 139653278580836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833775) (lf 7584161865)) (node (node (lf 10403111059) (lf 1597447) (lf 10403111059) (lf 10403111059)) (lf 130304812884109) (lf 1679437) (lf 140203907735783)) (node (node (lf 120407060603027) (lf 13892911144) (lf 120407060603027) (lf 120407060603027)) (lf 3557187603) (lf 598041) (lf 16577781975)) (node (node (lf 87046201075363972919787536) (lf 12885491776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 9224227823600260169882) (lf 123709958095056) (lf 3162383))) (node (node (node (lf 24740957921293) (lf 3424613) (lf 24740957921293) (lf 24740957921293)) (lf 57727649128487) (lf 106115691421873) (lf 16846282987)) (node (node (lf 10268876933) (lf 16107233392) (lf 10268876933) (lf 10268876933)) (lf 7449600047) (lf 778319) (lf 132507192107185)) (node (node (lf 85835946946058649289785356) (lf 123156845821996) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1499191) (lf 1810525) (lf 17114816747)) (node (node (lf 123708011454609) (lf 15033983072) (lf 123708011454609) (lf 123708011454609)) (lf 68723839311917) (lf 1876069) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 14362001487) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 108203214782563847118798886)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 8560118009301034107016) (lf 1613893) (lf 132507057873069)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 62126769446957) (lf 1794259) (lf 2056439)) (node (node (lf 2214846491) (lf 17046683700) (lf 2214846491) (lf 2214846491)) (lf 9076626847213796245654) (lf 14832738461) (lf 14093884496544902398014))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 774711505958748292) (lf 126458199326806) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691405471) (lf 57731273498697)) (node (node (lf 14026940553) (lf 10200743943) (lf 14026940553) (lf 14026940553)) (lf 1053937981860438178) (lf 876635) (lf 9298240007368015970476)) (node (node (lf 828750302635278472) (lf 131951865233436) (lf 828750302635278472) (lf 828750302635278472)) (lf 132504104607917) (lf 1108007568553951430) (lf 974951)) (node (node (lf 14966841503) (lf 13087752250) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 8265145767599913156766) (lf 3227907))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 138554572243056) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588483047582) (lf 128108608659625)) (node (node (lf 1220629) (lf 1105992) (lf 1220629) (lf 1220629)) (lf 8707709976289488486540) (lf 14027432133) (lf 140203773485231)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 12550856883) (lf 6241869851) (lf 966760)) (node (node (lf 106113677910169) (lf 123158187999296) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 123709957996704) (lf 3293455))) (node (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 106115557105825) (lf 1941613)) (node (node (lf 47832447000599) (lf 17046757502) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 1827023) (lf 8892402629997261095088)) (node (node (lf 88521223397525) (lf 138550008840236) (lf 88521223397525) (lf 88521223397525)) (lf 65424633159703) (lf 68725987057693) (lf 16846119099)) (node (node (lf 2617548835) (lf 15436636262) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 13134550210374361710628) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 15301640271) (lf 29140078338053) (lf 29140078338053)) (lf 35738356211759) (lf 128108608413863)) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 11953832472922519257092) (lf 139104396091621)) (node (node (lf 88520954929301) (lf 92369446043676) (lf 88520954929301) (lf 88520954929301)) (lf 91882494582086001678942224) (lf 14698569875) (lf 2056419)) (node (node (lf 6375596059) (lf 13087719478) (lf 6375596059) (lf 6375596059)) (lf 106115288719513) (lf 1826911) (lf 140204578693311))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284316102788) (lf 125359358771296) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117047) (lf 7047274569)) (node (node (lf 7674638256168252833928) (lf 11275395112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 1794253) (lf 62129856929895)) (node (node (lf 32437539397651) (lf 11274715176) (lf 32437539397651) (lf 32437539397651)) (lf 132503030800529) (lf 1108007568553853078) (lf 8523800663)) (node (node (lf 35736342749209) (lf 123157785346106) (lf 35736342749209) (lf 35736342749209)) (lf 105015911211163) (lf 6510338141) (lf 3326211))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 35738356162593) (lf 131957033566376)) (node (node (lf 29138736029701) (lf 14362402902) (lf 29138736029701) (lf 29138736029701)) (lf 3288719403) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 981886983818403986) (lf 11543150636) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824083) (lf 16846135515) (lf 8389615707)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 7181475939) (lf 3211543))) (node (node (node (lf 112711552966797) (lf 3260783) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402149) (lf 869299194305052832) (lf 68727060930661)) (node (node (lf 100615582834835) (lf 10200973336) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 101553901350691461298487368) (lf 1007735)) (node (node (lf 121506572230805) (lf 12885426228) (lf 121506572230805) (lf 121506572230805)) (lf 11437512780695877238806) (lf 139103322218715) (lf 1711436586065559612)) (node (node (lf 11476967587) (lf 16913031292) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 130307766132933) (lf 3375401))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 14362001480) (lf 15235080355) (lf 15235080355)) (lf 139101174472877) (lf 8707908163813707907236)) (node (node (lf 385041) (lf 3408241) (lf 385041) (lf 385041)) (lf 128104447385737) (lf 581699) (lf 68726792429645)) (node (node (lf 100615985488019) (lf 13087473688) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622125) (lf 1080987069898670284) (lf 811059)) (node (node (lf 6936696433977169445004) (lf 1695796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015777091735) (lf 15101305037) (lf 1139548161054572732))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552483) (lf 16107823216) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148527) (lf 8781695141208057757862)) (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 1630279) (lf 132507057627309)) (node (node (lf 88520954912905) (lf 13087506460) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783081) (lf 120960373522580) (lf 1728691)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 105565532782744) (lf 140202833862875) (lf 1148555359906676926))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 126459138850916) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 7047258185)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 1925315) (lf 132507192090855)) (node (node (lf 10404369013426501148690) (lf 13087604776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691421747) (lf 712729) (lf 17114783975)) (node (node (lf 35736342700049) (lf 139650460008506) (lf 35736342700049) (lf 35736342700049)) (lf 9224227824150620029082) (lf 123710025212065) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 3309923) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 1441187619047604256) (lf 16040960235)) (node (node (lf 10537312403) (lf 15435874311) (lf 10537312403) (lf 10537312403)) (lf 7449468971) (lf 15906480269) (lf 13577312605488510992432)) (node (node (lf 51129237069845) (lf 11543314476) (lf 51129237069845) (lf 51129237069845)) (lf 1387137825643986964) (lf 14698569883) (lf 16980599019)) (node (node (lf 106113677861009) (lf 14362001475) (lf 106113677861009) (lf 106113677861009)) (lf 35738221977629) (lf 15772475619) (lf 3440925)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 29139809902627) (lf 16107044936) (lf 29139809902627) (lf 29139809902627)) (lf 1135012671898730652) (lf 1892455)) (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 1630403) (lf 110016382146554406048989228)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 26941055115281) (lf 6107619411) (lf 2007267)) (node (node (lf 8117414155484147122316) (lf 15435874356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7010591510958326464662) (lf 123709890863261) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 17047347326) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 1908841)) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (lf 129205167055019) (lf 1035941177349128326) (lf 139104127393965)) (node (node (lf 720660063086346376) (lf 123155772080156) (lf 720660063086346376) (lf 720660063086346376)) (lf 97318390276241) (lf 134155184144532) (lf 2007269)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665754) (lf 140202833862815) (lf 3187075))) (node (node (node (lf 1237127) (lf 3195219) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 131956831289446) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 7584161833)) (node (node (lf 12013723795) (lf 1105987) (lf 12013723795) (lf 12013723795)) (lf 6936768500368374268044) (lf 5436448837) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (lf 3959873587) (lf 1549291054145536024) (lf 16577781943)) (node (node (lf 88521357631641) (lf 12885549120) (lf 88521357631641) (lf 88521357631641)) (lf 1548349) (lf 1013431976714698912) (lf 3211535))) (node (node (node (lf 24740957888517) (lf 3457381) (lf 24740957888517) (lf 24740957888517)) (lf 57727649128485) (lf 106115691421857) (lf 16040943787)) (node (node (lf 10537312389) (lf 16912449543) (lf 10537312389) (lf 10537312389)) (lf 11879702699) (lf 909391) (lf 132507057856721)) (node (node (lf 85837127663781805736280084) (lf 125355869110316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638307680295) (lf 68725987057755) (lf 17114816731)) (node (node (lf 7084274890716363292816) (lf 15301640259) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311901) (lf 59930430971941) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 14362992726) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 108203214755541699262988326)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 55530505183301) (lf 139104127639781)) (node (node (lf 1677910037) (lf 131951596797976) (lf 1677910037) (lf 1677910037)) (lf 35737416572945) (lf 1728659) (lf 2023651)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (lf 9076653869361651826838) (lf 16980353181) (lf 14093884496544365527102))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284316102818) (lf 131955757547606) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117051) (lf 57731273498665)) (node (node (lf 11879587985) (lf 10201653272) (lf 11879587985) (lf 11879587985)) (lf 1053944579064430763) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 828750302635262088) (lf 138548935098396) (lf 828750302635262088) (lf 828750302635262088)) (lf 132503030833297) (lf 999917328870719638) (lf 974935)) (node (node (lf 8191210140627843104918) (lf 12482838586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 9371954918371161129118) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 3211615) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005338443943) (lf 139654083887216) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 132506789404841)) (node (node (lf 29138736029715) (lf 1105999) (lf 29138736029715) (lf 29138736029715)) (lf 8707709974640019669132) (lf 14832771277) (lf 140203773452463)) (node (node (lf 837756402579759250) (lf 131952670539816) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282388643) (lf 6376087579) (lf 2056315)) (node (node (lf 123705863954585) (lf 125357211287616) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 123709823778976) (lf 3326223))) (node (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331913224) (lf 7121298999747529801888) (lf 68727060930667)) (node (node (lf 84022336846697872777953286) (lf 85772107743256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11745452199) (lf 1958095) (lf 1085498367919390896)) (node (node (lf 88521223397517) (lf 139649520484396) (lf 88521223397517) (lf 88521223397517)) (lf 11437260579116744491030) (lf 68725718491165) (lf 2072701)) (node (node (lf 2885984291) (lf 16107044931) (lf 2885984291) (lf 2885984291)) (lf 68723570745373) (lf 13134568224772871192612) (lf 3260711)))) (node (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 15302516836) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 131407143526599)) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (lf 58827831894059) (lf 15369609413) (lf 132507057823949)) (node (node (lf 84122774184073) (lf 94568469331996) (lf 84122774184073) (lf 84122774184073)) (lf 91882494649641645491191824) (lf 14832787653) (lf 2056403)) (node (node (lf 6375596055) (lf 12214403126) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 69825498701911) (lf 140203773386943))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 7047274537)) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (lf 59926403964965) (lf 1925325) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 100066832859176) (lf 50031738724379) (lf 50031738724379)) (lf 132504104607889) (lf 9076798001593970114710) (lf 8523800631)) (node (node (lf 53330676293663) (lf 125356808634426) (lf 53330676293663) (lf 53330676293663)) (lf 138001528610971) (lf 6510338081) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3342687) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 11806208975238779502624) (lf 1925227)) (node (node (lf 29139004465157) (lf 15033171975) (lf 29139004465157) (lf 29139004465157)) (lf 3288719399) (lf 15906480325) (lf 1974385)) (node (node (lf 981886983952621714) (lf 100067101294636) (lf 981886983952621714) (lf 981886983952621714)) (lf 837769598262853778) (lf 14832853147) (lf 8389615675)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3277079))) (node (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121824393) (lf 869299194036617376) (lf 62129722662957)) (node (node (lf 118207768879251) (lf 100065759117336) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 132506252353741) (lf 974947)) (node (node (lf 103914654638229) (lf 548916) (lf 103914654638229) (lf 103914654638229)) (lf 11437512784544503480342) (lf 123709890977949) (lf 14020088513050138345532)) (node (node (lf 12013838499) (lf 17046683715) (lf 12013838499) (lf 12013838499)) (lf 103916399599773) (lf 128108474179749) (lf 3408169))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 15033172040) (lf 12013887651) (lf 12013887651)) (lf 139101174472861) (lf 9003056068993060733092)) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (lf 128104984289417) (lf 680003) (lf 68726792429613)) (node (node (lf 118209782145171) (lf 10201137176) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 1008921229322190992) (lf 13651140118577370775602)) (node (node (lf 8117288054694580748428) (lf 14362001460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015642841255) (lf 16980386013) (lf 1139548160517701820))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130211) (lf 16912449615) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705591) (lf 9076843046387410583718)) (node (node (lf 82209907429036952849055752) (lf 3539325) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129204227498147) (lf 56630687899719) (lf 139104127590605)) (node (node (lf 101715631349909) (lf 10469572636) (lf 101715631349909) (lf 101715631349909)) (lf 132503030849705) (lf 134155184259220) (lf 9224480056518695862450)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 123710025195679) (lf 1148553160883421374))) (node (node (node (lf 319495) (lf 3293515) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 131956697071716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866543) (lf 7047258153)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 130304007577765) (lf 1925339) (lf 140203907735787)) (node (node (lf 102815008792731) (lf 11274879016) (lf 102815008792731) (lf 102815008792731)) (lf 3959857203) (lf 794697) (lf 17114783959)) (node (node (lf 53330676293649) (lf 12885450816) (lf 53330676293649) (lf 53330676293649)) (lf 9224227824150619963546) (lf 123710025113761) (lf 3547567))) (node (node (node (lf 684626317392527492) (lf 3375461) (lf 684626317392527492) (lf 684626317392527492)) (lf 26940786663461) (lf 1441187618913386528) (lf 16846266603)) (node (node (lf 86321931657349) (lf 15436144742) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 663631) (lf 13577312604388730732592)) (node (node (lf 51129237069837) (lf 13892943916) (lf 51129237069837) (lf 51129237069837)) (lf 11363464594523139899412) (lf 16846119067) (lf 16980599003)) (node (node (lf 123705863905425) (lf 14362894422) (lf 123705863905425) (lf 123705863905425)) (lf 68723839311925) (lf 15504007331) (lf 3490077)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 16912449608) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022429847708) (lf 61029942616103)) (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (lf 8560118005452542083208) (lf 1728707) (lf 132507057873125)) (node (node (lf 7896026205551489900678) (lf 123155503644696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 62125695672361) (lf 12470404365078690807826) (lf 2007251)) (node (node (lf 8117414157133615890572) (lf 16107044916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9076653869361651925158) (lf 139103322218653) (lf 14093884496544902529118))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 123159664394326) (lf 125905424130181) (lf 125905424130181)) (lf 106115691405495) (lf 62129454243941)) (node (node (lf 10805715081) (lf 3441023) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 5436416069) (lf 9298240007368016167084)) (node (node (lf 828750302635278484) (lf 125354795368476) (lf 828750302635278484) (lf 828750302635278484)) (lf 132503030833321) (lf 1761367) (lf 2023543)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 94905178115550791936065562) (lf 140202699612375) (lf 3195139))) (node (node (node (lf 1368199) (lf 3277145) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 138553901154406) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 7047028777)) (node (node (lf 12013756563) (lf 1597575) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486564) (lf 6241755205) (lf 140203907735727)) (node (node (lf 102815008776339) (lf 123156577386536) (lf 102815008776339) (lf 102815008776339)) (lf 3691405331) (lf 1794139) (lf 16577650871)) (node (node (lf 106113677910173) (lf 13893107776) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026805) (lf 123709958095008) (lf 3244303))) (node (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (lf 10920688686960707141640) (lf 106115691389105) (lf 15772442795)) (node (node (lf 702645114753925252) (lf 16912539772) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702695) (lf 1712335) (lf 1085498367919587536)) (node (node (lf 85837127663781805736280076) (lf 126455380754476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 30239992635415) (lf 68725718605853) (lf 17114816699)) (node (node (lf 8265006124671624773776) (lf 15302418532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33538661785629) (lf 13134568226422340206660) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 29139809902597) (lf 15033172047) (lf 29139809902597) (lf 29139809902597)) (lf 35738356244511) (lf 131407277777095)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 32438747504683) (lf 55530236715013) (lf 130307900350637)) (node (node (lf 2214797335) (lf 138548666662936) (lf 2214797335) (lf 2214797335)) (lf 62126769446953) (lf 14698602707) (lf 2023635)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 9076653868811560468630) (lf 139103053652125) (lf 14093884494345342271550))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 1026913085091496068) (lf 138552827412566) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115691372719) (lf 7584161895)) (node (node (lf 14027071633) (lf 10470088732) (lf 14027071633) (lf 14027071633)) (lf 1053944578930204834) (lf 1695949) (lf 9298240007367613317292)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (lf 106114751733905) (lf 1108007568553951382) (lf 974903)) (node (node (lf 1318945) (lf 13893058618) (lf 1318945) (lf 1318945)) (lf 138001394393259) (lf 9371950412022486253726) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 3277151) (lf 22541129293829) (lf 22541129293829)) (node (lf 127005875314855) (lf 139654889193596) (lf 127005875314855) (lf 127005875314855)) (lf 1581121) (lf 132506789388457)) (node (node (lf 29139004465171) (lf 1695879) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488437388) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 981871590655615122) (lf 138549740404776) (lf 981871590655615122) (lf 981871590655615122)) (lf 12282388627) (lf 14967087323) (lf 8523849851)) (node (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 1859683) (lf 3490065))) (node (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824421) (lf 869299194305118384) (lf 68726792478821)) (node (node (lf 84023517438318590189256710) (lf 92369177608216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226795) (lf 1712209) (lf 1085498367650955440)) (node (node (lf 121506840682651) (lf 12214255668) (lf 121506840682651) (lf 121506840682651)) (lf 11437512784544503578662) (lf 12839366271999406604316) (lf 1711436586065690716)) (node (node (lf 2886000675) (lf 16107724912) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 13134568226422339960868) (lf 3309863)))) (node (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404677) (lf 15435874383) (lf 55528357404677) (lf 55528357404677)) (lf 69823350956087) (lf 131407143297191)) (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 13758931077) (lf 132507057823917)) (node (node (lf 101715094462613) (lf 100066027552796) (lf 101715094462613) (lf 101715094462613)) (lf 97318524526761) (lf 14832787605) (lf 2056371)) (node (node (lf 6375858207) (lf 12214460470) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 105784551419033653416149022) (lf 1148555360443678942))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 30239321546787) (lf 131956428636256) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117023) (lf 7584161893)) (node (node (lf 1543675923) (lf 425991) (lf 1543675923) (lf 1543675923)) (lf 59926672416805) (lf 1794255) (lf 69826572574823)) (node (node (lf 32437673615379) (lf 102265856147496) (lf 32437673615379) (lf 32437673615379)) (lf 8855234388183685070992) (lf 6510272585) (lf 7986798679)) (node (node (lf 35736342732825) (lf 126456320278586) (lf 35736342732825) (lf 35736342732825)) (lf 102816351084699) (lf 6510321697) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (lf 6715398561535624495238) (lf 1441187619047702576) (lf 7449976939)) (node (node (lf 10182728842672787832836) (lf 15033491552) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228259887) (lf 13758931085) (lf 62129856946281)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (lf 11363464594523139899412) (lf 14967070931) (lf 8523833451)) (node (node (lf 106113677893777) (lf 589891) (lf 106113677893777) (lf 106113677893777)) (lf 68723570860077) (lf 15504023779) (lf 3195163))) (node (node (node (lf 918828891648401540) (lf 3309935) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335497) (lf 869298094524989600) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 102264782405656) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 123709085556881) (lf 974899)) (node (node (lf 121508719763613) (lf 1597492) (lf 121508719763613) (lf 121508719763613)) (lf 105015777091763) (lf 16980353243) (lf 1711436585126035516)) (node (node (lf 15235063971) (lf 17047249022) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 130307497435301) (lf 3457321))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 15301640264) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905906333) (lf 9003074083391570215076)) (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6789194545579406164104) (lf 811075) (lf 68726792233005)) (node (node (lf 118209782210711) (lf 10201194520) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446959) (lf 1080978823360118928) (lf 2023669)) (node (node (lf 8117414157133615939732) (lf 15033172020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642841239) (lf 15101304989) (lf 9335178535360133824700))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 16913129596) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 9076870068535266164902)) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 98530627489893313900199942) (lf 139104127590573)) (node (node (lf 101715094446217) (lf 13892812828) (lf 101715094446217) (lf 101715094446217)) (lf 132504104607919) (lf 134154513055892) (lf 16980549861)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 34638576050203) (lf 140202833862871) (lf 9408965512754617893054))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 138553766936676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 57731139051561)) (node (node (lf 12013707411) (lf 12886007872) (lf 12013707411) (lf 12013707411)) (lf 130303739076749) (lf 1053962173398220994) (lf 132507192090799)) (node (node (lf 102814874558611) (lf 11274936360) (lf 102814874558611) (lf 102814874558611)) (lf 3557187619) (lf 794649) (lf 17114783927)) (node (node (lf 87046200935750735069642768) (lf 13087801408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9224218816401005428890) (lf 123709890896033) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 3391845) (lf 756683911430455428) (lf 756683911430455428)) (lf 57727112241189) (lf 106115691421881) (lf 15906726059)) (node (node (lf 10537345173) (lf 16107044871) (lf 10537345173) (lf 10537345173)) (lf 7449468967) (lf 647239) (lf 132507192107217)) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 16980598971)) (node (node (lf 123708011454617) (lf 15033172035) (lf 123708011454617) (lf 123708011454617)) (lf 35738221912093) (lf 15772442787) (lf 3522845)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 17046683720) (lf 55528894275619) (lf 55528894275619)) (lf 1135012671898615964) (lf 108203214782563847118798918)) (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 8560118009301034123400) (lf 1859779) (lf 139104396091627)) (node (node (lf 7896026205551422750854) (lf 125354526933016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416605713) (lf 1761491) (lf 2007219)) (node (node (lf 1302559) (lf 16912449588) (lf 1302559) (lf 1302559)) (lf 9076653869361651925142) (lf 16980353229) (lf 14093884496544902529086))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (lf 106115691405487) (lf 7047274597)) (node (node (lf 11879456905) (lf 3539327) (lf 11879456905) (lf 11879456905)) (lf 837765199746654370) (lf 4899512329) (lf 8855504637150434525356)) (node (node (lf 828746454143238280) (lf 126454307012636) (lf 828746454143238280) (lf 828746454143238280)) (lf 106114751766673) (lf 6376054807) (lf 1040503)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 1630343) (lf 3342681) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 139653412798566) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751483038) (lf 132506789404901)) (node (node (lf 7748434236364146507923) (lf 589831) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707655931444491223180) (lf 7315628109) (lf 140203773485287)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 3959840803) (lf 6376104027) (lf 974953)) (node (node (lf 123705863954589) (lf 117660629778496) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026797) (lf 1013431976714698912) (lf 3260687))) (node (node (node (lf 86321394720901) (lf 3359079) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929636) (lf 106115557171361) (lf 9224444023324234498218)) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 1695943) (lf 1085498367919587504)) (node (node (lf 85837127663781805736230924) (lf 131952938975276) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638307581975) (lf 68725987057741) (lf 16846250171)) (node (node (lf 1335331) (lf 15435874371) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 13134568226422340206628) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 15034081376) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 131407277777063)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 55530505150469) (lf 139104127639725)) (node (node (lf 2214797333) (lf 139648178307096) (lf 2214797333) (lf 2214797333)) (lf 62126769446929) (lf 14430134419) (lf 2023603)) (node (node (lf 2080595991) (lf 12214362166) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 9298167940976811278492) (lf 115457101795695841518534718))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 139652339056726) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691372703) (lf 62129454243881)) (node (node (lf 14027202705) (lf 11274616839) (lf 14027202705) (lf 14027202705)) (lf 1053944579064422562) (lf 1679555) (lf 1957999)) (node (node (lf 32437673631771) (lf 94569274638376) (lf 32437673631771) (lf 32437673631771)) (lf 132504104607913) (lf 1108003719927611542) (lf 8523800679)) (node (node (lf 35736342749213) (lf 117660227125306) (lf 35736342749213) (lf 35736342749213)) (lf 105015911276699) (lf 1843297) (lf 3293443))) (node (node (node (lf 40133315338245) (lf 3293535) (lf 40133315338245) (lf 40133315338245)) (lf 127005338427555) (lf 35738356260913) (lf 131957033582820)) (node (node (lf 29139004497941) (lf 14362001415) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 14027432077) (lf 9372026984762365821102)) (node (node (lf 981886983952629915) (lf 139649252048936) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550824099) (lf 14832853203) (lf 8389615723)) (node (node (lf 88521223381137) (lf 131954281152576) (lf 88521223381137) (lf 88521223381137)) (lf 33539064504349) (lf 6913040483) (lf 3178773))) (node (node (node (lf 112710479093893) (lf 3211631) (lf 112710479093893) (lf 112710479093893)) (lf 92919941079177) (lf 869299194305118368) (lf 68726792478765)) (node (node (lf 87421443301523) (lf 94568200896536) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 62128917192777) (lf 1085497268139327664)) (node (node (lf 86322065875085) (lf 12482723892) (lf 86322065875085) (lf 86322065875085)) (lf 11437512784544503578646) (lf 15101305051) (lf 1711436586065690684)) (node (node (lf 11208532131) (lf 16912449603) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 130307497681093) (lf 3326247)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 15436734566) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956079) (lf 9076870068535266394310)) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 15369543813) (lf 139104396091597)) (node (node (lf 88520954929289) (lf 102265050841116) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783085) (lf 14832672917) (lf 1859795)) (node (node (lf 10805829787) (lf 13893025846) (lf 10805829787) (lf 10805829787)) (lf 105565532897448) (lf 105785658223678075989245982) (lf 1148555360443678910))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 62129454227529)) (node (node (lf 1812111379) (lf 1105972) (lf 1812111379) (lf 1812111379)) (lf 90671650296583557193433100) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 10404224882845128286226) (lf 105564391079976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8855301943827497320592) (lf 794711) (lf 7986798647)) (node (node (lf 35736342732817) (lf 131953878499386) (lf 35736342732817) (lf 35736342732817)) (lf 7010609527555859234970) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 1441187619047702560) (lf 7315742763)) (node (node (lf 86321931657363) (lf 15301640199) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 15906611405) (lf 62129722695729)) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (lf 1387141674136125476) (lf 16846151899) (lf 8523833403)) (node (node (lf 123705863938193) (lf 1597512) (lf 123705863938193) (lf 123705863938193)) (lf 68723570860061) (lf 15772459235) (lf 3277083))) (node (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121808009) (lf 1597507) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 132505178579089) (lf 1007715)) (node (node (lf 121506572181645) (lf 589876) (lf 121506572181645) (lf 121506572181645)) (lf 101717107957927) (lf 14832853149) (lf 1139548161054703836)) (node (node (lf 11476983971) (lf 647240) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 9003074085041039229124) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p2470572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf342088963141a26cc3b382a107892d561f083cd12b92d4e21d843d012d04fe14781f7052103ce216838e8103094404b400387ca2452000c00500a602040128023000600041b38363079a0d0c079813e96a30f841f28970969f0d641ab801c969b0bd404b4b4b964624ea002c055000a0dba5a4c5dd0bfd2d1e3538600968b2c3c1b34b438ad21dfa5a0c74708960e3a59fc4db09b21dfa59ec255051900160028aff07c6027c04e802500462ce61b38b39101d2cee3b0877e8fbb1b243cf40f38fba03ca22dc41308b52ce63de882d08c92cde3aa86850eed2cd631e8b2296671cd45394b318eb61de2002c05700a60014482474185821d043bb4b2f910e2282002c057000a2722596c24b05152cae126835307212ca639a8b068fb7092c1434005800a03bc02b8099004a008c0138051003e0e7419489df140223444bf87db0c562c8c4cd8b15012e074409480e1003a088c126828696471cd43a847db91a228044ef8329073a0a44147822b0446281c00e8b2301c21f6a593c34306c52c8e3ef825313362c8c5044b2588721d1c3cf4b238686175c3178b2186c62c7e54885f0963b1cd458dc34306e92c6616582cd09c601ea58bc431012d2c5612887e78fce10d4586c7170725219e17788078346025a3f3c43507151f7e1918251051d1f163e088128f5f1f143f3474191420e9e4438806800b015c4b1800512fd0afe3988b06853f0c8c04b40859106001e44e8866800b001404f809d00a60214040802500460084003800300020fb41b3880d10221f1c3df88190fc620140b782c1057e1544267865f09660a7c42187af0f6a1f643ef80f301ea050c3a083a696170fcc1ed89c0874f0d2c1d38374800b00144004b038a221492400c05506df015c4a2436d8f021e243b18a8681071cac38f85e11606149a002c083000909163a285348107008c012809d013e0204041805300aa09141b7836d16162bfa1b8c72b0c0100160298057120a01440108023004a014c02b805504760204041824506e2027c1b68005100227244b1839d06522c141474af58c7a1d423eec7d9112e1f72400c97f07da0d7415f8811112620123edc09703a204a2002c08300aa1f6c586808100a609141b6808300aa2bd402b80250046009c002800112fe0d8c40987c110d62002589cb1306520cb44eb4b1392be0cdc4b748018be217cc32f829d10021ebc3f7862f048d2bd600280010bae1764123829d15ea1fba586c05500ae2c344a24b118e4e1a9c3c04b0d80a6015c586890496170f8c585835d161f29c44164b0d95fe1f6c040808300a60154122836d06de08ec04f809d00ae0094011805106c6203c3de882d161627245038963073a0ca4115828696170f8c22d4af5912e20023f9c71f0c091f6e02b87db07da25fa14fc083000a200414f87f28fb70204041805300aa09141b7836d013e027402b802500461f6c22d882d0f7a203c1ae897e8fb70204041805300aa09141b6800106e2027c04e8057010a0094011802700420144003800515fe0d743ed8813107e1f043d7886b0fde091c57a8b098bae18bc2f84af58476241457a8b078c6a1d4257ac9451392282c57b8af4960b18ac3a84b0381c20072580c513019d2bfe02b897e90d3224c4344afd9362231400e4afb93a6079c51c4af9866e1bba57bc945140e19545054af5873a0cdc147429f896204ec14f47f3907e1f740428081000e000c0a1829909651f6e1f6835d10221efc3f1880502de0b0426785510cbe12ca122c0050006000407982450fb621ec3f94af3914e1e3a578c1ab02a92bbe212879095db021c25987cb112e20fa575ca9306ed2ba62c3852495cf164c3c14ae58b0a1492571ca9d08c92a5620e8a9508b9217642f885c95c3143c29b4ad39136220a565cacb114d20ce4198ad30f21207e3e2881e95bf22a44534add912622b256dc5130e492b662ee86510c412b5e0d380c902112b560de846495a71f144574ad18a1e14d2567c5930f0d2b36456881d91262072565c8a910552b262c5857b098d2b1e2a18a02958b0d8440bc7c5102d2b0e2878530958319c43bb4abf9152226255ec0e10a26149255dc1e5012d2ae631d8a0891132224382483b828a0f0a3e9c83b0f77021c3dd87d2956f08441af4ab587de2ace10d835e9563018c4824aaf83aa07a404b4aad866e0e741444aab8d3a1802554c21706bd2a9e53c889e954b0d141b042b785aa0b440fc82b6954715dc2c184c695432a7422f4a9f8ef22a76416889b913a226a54dc7310ea12a663988a72952f1464392486590ca21be454886e952b0dd4549c82b02d722a440c406b82de05ac0358139026e1ece00480870f5a225c3e547b180121ecc3d84a9190262a3e443886a951b145429d4a8b86860d82544c7c510652a1e2be858f098d2a160778376950710e42218408950315e42c484c694ff022c046844c94fb002425987b11122210253dc5850efd29e63df881094ef1d6c3bb4a758a020ce437a47b980121eec3dc4a738c5e1d42538c89d101d29be04383190f9222544044a6d87f60ee41684a6b83be073c04b4a698c5e191450482551289299e3298255051d29960fc82b10987130c00e4a638b0216542634a6194be28b42a08a0494bf14fc52ec5451405296e4d0853f1345296652c8a430c6a291252cc63d0c5e292a52bc31108b9) (ReplayFast.packedGroup 6 0x29da5f0c411072914ae39185268a47148c386852a97b31c441c64bbf8e021c0c3bd8b7190d617ba552c34317411ff61ec8aa48f8b1f143fe46138eee2b4c37244a5894a184a597c32f063e025a435cb2f10d52d6e33c877684971d841258a87941e152448b480f905a117a3e5c7cb010d1ef63218a0e84971d84515876313fa2a1c5ad8a0f0496276c1b68be48f13175c307436d83ce2f6a125c76108aa0db41258a4886db1d84515876313fa2a1c5ad88f10ece1c6c38c87090d4a126c1b685290c0e039c0708b710811092e3b08991141e2f8c125895714561d8c4fe8a870ece270c10b871b0e121d4437d852109222efa125c7090ec21d8c3b389c313fa28ac5ad89910f12283c5f08a87068a28ac47889fd17ce034407480e106c200742a2880f14821ef45ed882d024a2aec22f824b17b12f9e38d87090a492f8e3b089fd14562d6c3218be3093629225f2c54514812f8e3b089fd14562d6c38c87090c5619243218a5314921a7c2ff4be18ec227f45158b5b0ec62a1c0da8bdb17bf29045eec545141d2f6e38d87090ba6134429041ab8356056a5ecc71d0e2210442098bd88f831f043fe4bd9871a26b25ebc0fb019d2f5612a838c97a7193c3004bd1820a0e425e7c3d117952f3639a89ac908321042594bcb837a117a5e4c0070ff52f1e0808536977703245dd4bc582020e3a5e1c731149d2f063288600977f2c7c5a74a63823e0a1a3c4ca2b13fa0f2c1eb83d5126a25cc53186ab0f112ef6126838c90a3126c30343cf879e1172421c8510f6b12cc3da8842884708fc21183749777069c0ad4a818e4e1c642ef8a810efd1efe40888130f7e1f0444f886b0ef61bfc2f74bb787aa2eda5dcc3fd054e0b4a5dbc345156d2ed62ee865117092aee0e98aba976704041c84bb18e7e090c1ba4bad862219fc5d64baf8ca20a225d6c75b08261ddc5d5ca9d08b92ea6021804506f12e9e2f78ba58dfe1dda5d1c633048609ba54ac34307c22a52551ca9308b91f0e3e1878109b22d6a11cc57d154508ce119800f04712e861f7835e973f03142ad81548faf078c19a839d08f5037600480dd0f5222543eb4b71845e089c00e4b5989361482551c5110a5124b6395822d093e1812192cb71124a18e44978643125a177432489310c9a24645ac892b0c56249c49188b5064a13ec28085410a9224a4479850f0e922a8c3108253173d2a8e36186cb098e2a8c04b85a103a61732192cb71124a18e44978643125a1924498864d12322d64495862b06492e6e2d3879c864b249c49188b50a82152449488f30a1e1d245cd8339064a2e7e04b85a9173b03fc29a4b9b8dea1bdc361869b1546131c2d085c897331c9c3b085dd0d9e1a4c310879f0cde18041278253086608ac1574b978d8a1a3c3764b958d86178c30f4b938b4214542984b9181fa025a5c7c1e70ba52e360da845e9717107422e4abf957e20825c4caa710312e1e2888520970b089430048a7914e22a44064b8382d622625c0c325012d2dfe34685df0bfd2df612a862496f703a42934b7196e22d6449547dd8ec21f725b8cb710ea12de619d8327012d2dde28085d096e32d8c49a872d0e661cd4494891d0b4e2dc4479810115a12dc62a4892496c71cbc3a8483d81660bc404b47ab8f5620f42594b598a8a24925a7c345079a0d7a5a6c5d70bdd20663aa87768fcb0d141ec83650fb72a9c3bb47c79126227a3e1c0550f061a3c34f8b588f2b06ac2b085b28f271e5437c87928f0b1d7c1d444638dfa1c043c8445b8be20dbe548835e86bb0ca45b741738e7610941bb40558f0a1c243c4400180aa00041b741698eee19c4168409f8e021de2029c005012e00860a284410785001615080208003014c000800480af244c57a890e804b17843004023907e12ca010c43f0781007e3e187e480030004077809f013a015c04c802500460084028801f12fe05a44e4839d02e6118c4924173969a26cc4e4839d11a228044ef813103a2025c58a899b06860d741e583f107da1f6c4b1416982d224945a7839b13362c9c40787bd105a116c4d9880d0f8e20641a1873511a228044ef8b3907960f941f08a0d12c61d9c5b881730255116e1e6845a969f2ddc4d98b3913be23445a78a0107960f941f08a0d12c61d9c0b9812901be0074151822316c60f1a0b9cb4f0396068c04b831d054205ca5bbc3cd16712dd64c983d512b52dce2228447012d2dc61fd8b4f01be007411182a316c60efc1e384110e320dd411d820696bf169c3a287a082e7051c0b98b5e96c705140bb8b63012d2dbe111828696db0a8c1e34b5f96be00725b5c0e716d3164c3948b678a1e14925b2c7670eda29525b1c31d05952d361a283d706b92c5e2178b168fb704bc5a78b4d0fb61d9c4ec81d1012e0a8421783be8b37166c3c84b4d969e04c409781a30fb7067c0628097003a0c7411187da83470f0c1e381a316991f8e18e809682d30f8c0b487e306cd2d861ff878296bf088c165480184a210fc1c5435d82d20d743f1ca790fc50006000880096bb1c7c2924b5b8ec62d663b284c696af1ca42c98aff880a1e0a000c00100a6001602b89048003000400280ef00ae01444e48925073a118e0ec80e70251000657f8001101e1ef44168005026a03bc04f809d00ae0264012802300a22804468892501ce04ac0e580971672118c1e583e107ca)) (q (ReplayFast.packedGroup 6 0x224e3288b9880a70fec02947e58eb61f9200ec8e90039224646e8894911f23b4449488d91662242445c8c3111d221e463888c910b22fc445487b91b2221a43cc8e5110921c645a887a90c7238443c485f91e221c242cc8b910c5215e45d885e9053234442c44e78eca2ee2263c8d5098d12ae4698856807f00fc414448b809e122a23fc8cb08fd12a627784a8890713bc255404789ce120c02344c7919a131a00dc01b098d004600884c680330064263401d93ea007244ac9e90039224e4fc801c9123240c00e488f93320072446c9c70039222e4be801c910f279400e488593e2007243dc923003921e64f6801c90e327f400e48639286007242fc961003921664ef801c90af278400e482991920072260c4c10039122e245801c88ff11fc00e448d891a007225bc4b700391226244801c891f123c00e47f790521fda3f0c8290fc112ce42c84b2810f2164043400990b20022425c85910ad20d643d88788fe322443f8450d912e1432011c89700451eb644b87ac8f9322543e447ff906a1ffa3e8c8930fa11f3644e87cc9047227441140a590be0292422c88711091f5644388708e0b223c38247d1911a1c123e6c88b0e09176e43185da8a1b212c28644b3908a12ca052c7d50149021e3e880868f931f2404347b78f9a021a004c7b7001101ae1ed806a959330b45644081873602025ccc74317312a5639d8a9480a70d44029483f89d620fa3e1c4890f852eb61f48bac8107123c041435d873a0d721b6c58306d92f6e2c18bda9503123c5404c2d8662315a5f4c743185926c64da89b0977314445f44a698d2e2ee2400c62f169900161a880048fbf0d444004173869605ca360c3970fbd1afe3218a68849301141244247808a091a286c4850a19176e24385da8b3f13ac35f459d89d61b0227cc4e90b3d129e274859c8933120424c4047808e129a272c4e509f103d602180f4982b194c60a4af388862bca41ec4f3107908e6394823880cf0124033406580920192282c4ed0a09140e27685028217012c085410f8096043a084c04b02110436025810c84bf013412f46d589e61b5212ec04d04b9098602682608b6713c42d944a18912128236bc4f30dad16d627885b48b6313c42d844a9891612a236cc4f30db112ae24584aa98370bdc60d4c01809230025cfc179173d1e56278879495af012c56b4caf887211ea656c5d70c2132ae31c89b29953169c2e643c5878a021a653cc2912992bce3a3876d0f4d1eb63d68008915322a436e8af2994b017c1434ca38ce20b321aec06306b93286322864b1489327e3228b22904f20d44134c9d8c8a1d4264dc3ab19332034410c8a91041219e0598866992f178410347ed8e3218823d4c7030bdd088600482210f5222543f648899152222264ac3330642025a649c2a3078132463b783c0991f0a9410348778a02174a41fc4b30d7e20fc44b8876991b14d438f86209917018c3d2813309c200d403f4c898e9a041c1c74c878e3a1e82642c5590aaa1e82641c4df09c20b42640c04b009a23c43a3839498ff1c741c64c7d820214ca610c9b5184131ee3258b6298f32d8c4ed4c778e3e1c6c337481186a21dbc15383c08f8f1f1c4084c758d8a1e7a639c8f5042e243a638c4d309be1bca637c217148931b6384860698d71a743014c698ede198c3338c6b0f3d2b261fb8c691591080e101820184021c92635c71707812eee5dd812a98d31db421983f7064e2de40a283bf07861c5c1ab8c1b0f3d1fa63f4808698cf190c4a247e98f9222543f44c658e922b62631c69d0456180a630c08d0116114a29cc4f109da1742299c5330e2a14e262fc7550ef10146028812a8f9f1cd461443c590f61f3a1dfc3c50e3a0efa5e6c72f1799317610b896a8f8f1f1c5f24c5b8e661cd44d04c598d461bca62bc3f5159310cc23c49b193622b2448f4c558d8a1a443794c53873a11f2542c4111509314607d853481030e3c1c680fd0101307e3aa8c1e989f18d43248a08989b104435b878e989706b404b45578aae15542984bc38e5e2f0a624c437086a025a623c3f7123931165df87bf06bd310e10d8211129d310637685c10f4530fe1a18ab6987b1c6c3ce4c3b8e6a269a55ccab90c9a18e44a84c3991ea30de326890495732ae44a24c3591721934468429f866a0a7a225c4490896025a619c4d30a0f13b428347a580c602e23d1c7a50e221e8a618c64313912fd644f8bf48c1313cc27686f48c0718243858602985f1a1433f8a448dcb19244cd44f789ee1b92616c2530da61882615ca3d1853192c3a84c278bba187a612c5dd1815308e19b847a9843231404b4c1f90221f1c3bc4c1d81de166429a4add8b32204456e878c983719ac1584c1984460a8c1654c178546081a60ac7070e16094c365862098270d141ec836496fb1c1c3858b7c98231d543c84c0f80e2075c0c64c0d912a1ea40044839912220e2605c7430d92187a604c7430bca1c92603c7110e0e301634f877e962b0e5c58a4c038a6e14e428a85b2980302b4017812300c92ffe3ad8bfd8ae21de25fdc93507c6276a5fcc3e513b5211e42384b297ef2a4c22f4bf58ce21df25e4c23b07292e8e2eb863317462f242f74bf3868a0f341b04bf186860de25f7c5930a492fb61eb836097d70e3c13e839497d315f42b3480787220e3c17c880697cb0f645984be387a6) (ReplayFast.packedGroup 6 0x1dda65ec7c910121de43be87570eb232f457686870631370643588189b7f02340324dbd862e32f633e8cbc8f6708fc11e87b29b5b0d846d687789b771244290460f8cf2183a132c3431512205c40f826508b936e607385229b6f0764073812c9b6b15ac6d9c7590ef136c63bc8777099e15ac420426586ea09941af4daf88ba11946b78419038a2bb26d6c0d10ad214926d5c36706be03644a147a98f520d7a643c1a1034a321a6d4c6751081369e18a8641042e09ba6d1c6731b4536961838cbd15da368e3ab87769b4300bc01c828c9b3f15a43bc4d9d903210745504c87990e0e3a6cdc3e908b936661a9874b04b20e526cbc5370a6206bc06181089b2b14cc29b8c030e4606c46444d938a1e14826c8c5e30e49363e0748527006604ba6c6c57d0a4933c610b8cf09b1707042df4d89961e0d82554c3431551361e3b2857d0f0536160ee8d83866a11f26c0c2fd0da92bf60d285b4936b2bf4665869713692bf63c080550ec626d64da857d15f935fe34c87810f861c642ff4d7d89b2180a6bdc227045e130a6bcc5dd0c4935de077859913bd35d639185249ae7092c6914afd8b1e2bf26b8c9930eb626aa3e8c7d1113d35be20d81bb08bd35261e98d4897030bcc5c04d6d9ad6223c649c357192535ae1ac814707852e060ff82b08fa70ce45c04611868610741bb460f810a17b2079c35101e509062cc81b50b99011e308860f04821f4c0234d69834204226b3c7230e1e35962c380e70a49358e2908d618a4a357e01d84a09abb160c27d85d29ab715dc2d185cc9ab3231c26c8be697db035c5f64b91873231241c6838f04b62e426abc2ad040d31661a9835509112e8e109830d0cf62e8a199c33309fe31626aac7451aa7169c5614d518ede110c3a38c749a9f1c2c38f85269a9b2b8c3be46d18da21e7a6a5c81915a72b4c3714d4987ca25da6a3c331080211e269fcd3f0d0a2a3c45087769a8b1ddc56986e09a8719e410b87771a832a9c1af4d3f8d0a33ba69ec2fb04b934ee1d580c102830ea41d5865f02821f844234ad5862a2b5269cc5991821064620a845f03220eaa69bc2df107d17662ec85ec88470d2c2114d358d8a1da43ce4d33860a107c22e48758e96179412c862090170f4c1ec89788d1710943c7431b90160c6a259c68b096621d2421c6bb0f1d15d642185749a63065c1d54d2f8c922512696c5150e49070e0e187b69a5717843034d298372117a693ca270036004400c888e9a4b17342cc8790999b1d943b1890900223332691c7270d321dfa66ecd1d19b9348618582729a3f1a843558d1a9a3b1a643528d1b9446006c0088019003933765228a1b0d3e006c0088cdc9a1b1a846864d198c8a19345034d1792de1a644b54895912a257a68ac73512e9344e208879e979310445e44ccd92121d8c3b28ccc9a230f44687c1c108bd0f3e20b83ce9a1b1a9c5224d0b891a123c39244eb90a6129a274c4eb09d21e32684c485090e2222681c9491a05341e35b862099ef0f3467b4d05882e1e42681c0110036006442c4cf9880633e2565cacb08bd3406208847284931fc41244cff908a204a67ec7630d261e1a67dcb0f06bd2f3e20b8bce99f311f423b8437165d33464e68cd099ef2fcc20b8cf490e300444384c5d8422317267acb0f08bd1f563ea881299e7107c21087b699e3175c31985ee99b7260c66d4cef842617ba676c6630da933ae4cf801b002200644454ce98bde021604286e299cf28bc109896699cb0bc436a459b8e72166a57ec01115f9338e2018ce18d420152034c30b00d20b0266fc96512de1a7c667c011199d337600c886299b7006c00c80111109334600d80190022221a44ac7830eca01543558697139a334400d8894999726d46654cd9905a29c455b4ccb99a2332a66bc5330a6a013c28a85170036123266ac66119a70024401829c99a31e0c02a87630eca1aac0084ccf8032006c42b43cf86120f3a666c01b00322232665c78300aa1d8c3b286ab15fb006c00c8afc90e3006c00c887090ab21542534cc9852a1eca19ec08b0679331e39d8374998b28e4322894c9987069c064810e95a31cb45688c5a99830fec03882ca997f0a2c0938288997b0c1c3398aec9977140437b4cb984760de40778cb7825609f40964cb58d9e178c3374b5d8e162d723efc0e101f2053409487df00c6025a658c42d07ea0e646598473063e2cbc07e8cb099670ca41ce847299630d441c5838f0e221d2c1e082a304bd315e1518c910035285e198847893f327e450b4c2d911a150c43d4bd793462ee62a388fa973322442a3888c958f0d0c313836114e2206a4fec7710acd27e629f8a1293eb266c2a488fa93e327c4563890493e315042a4890a93db27944f4c90d0a9228124f2c54713c3151448249df8a6614d43a48482938f1cac4ccc5df0e4925f61ac8357098125860708bd692870d1c1a487b09247240c64182d109ba14a2481c4df09b614a2474c72f1786096442f48bb8ee222ec1e148e186a2110c46ac76d0781017e02f80b891a70fd418f832f119523363958606829b0d6428980f7029a033a465cb17012e05141df48c986ae0f1a463c7090e36149a45fc70f0e4614a2313c34306ed188e31187130c4d22ee0a884c0916b1c3c3918357113b12242944897806e01ea11ac2d105961a4434e801b002208d244ac019110d))) (q (q (ReplayFast.packedGroup 6 0x135c37b862b18db2f343a848cb9d263a5423c833701ce0e8241dc83b111603941d0483b81be0e82158ce9312b63a34461899f162e20ec4d58e99134a11e458b8b79064e05144658189006a01f425d84dd09c60ac41ab85e103f231b41e1483b9d1a230c4cf80550ece11e472a8b7906ae20ea74cc99f11862b244d680d112ea3a5e34283ef04362e265c483669d2b11f44cf88c31d263a345bc8477035206c40c4803500fa135c2e78e849d273a340c68e9309ba148a749ce8d031a01f401b85229d231a3c02a42e98f220ba43c64e8f885e0aac1e04c758ed231d2746c5871d17268c744c54513353a1e0f089a303b22ee26b5cd6b07820ab44454e8581ce2f5a3bdc3ef0d0a086c3bd48c98ede2322609c68d0c011dee3ad8c13154e1dea648c2a10595199e3338c909d070774037818c9cab1d9c34f868f19d616040a587830e1e39541e14e818d1e1e02625c04908fa11dc17780af189539fe2d38c518a2e31426d5ca49083a269210ac3e51b55082e10a820b0f6139f634d868d1a4d39ee1cc838e8fd31fa40e34c1786ae17941118c169c6b149471a8e329cf3143c5618d97035e38cc00681088c231cec3084d078476341a73bc14b031539d615386910d8619ba739c76f0cce0f22738c14b13f939be3958d4f0bfd39361258e2f8e5215f43bf47df80261f7a6abc70b1c5d0546009815095cb143c57246b58bce355a356c4ef09e6188a22bc6ad09761ad218cc4570631390e2408e428f6701143d947df87361f7a717c71f1c99040e00981029b0b0e5c6c24837890220da6b6c3fb1ad9232e1fb88ca98af0d5c62b48079c62201a700c6511c0138a63958e2897ff0f7c5ff4bed868a2fb245ac359116905463b88150994b0cac6524ae58e522b926ebc7471c5d2e6e3a28b9a978f1d345e34bd38bba2f4a6abc3571aad258628b896099bf347466f48e991d22f325e8c74d17a1347e34c8dd699fb1c9c67e4d1d8d2e347a68bc6931a3934366868d16996b1da465a4ccf92ca333a0a6c0e1029937ee3b78dfa912f137444b4483809e120a736c7110e260bd417e866e9cb728ac0088e5a9cd70a841e04bfb83ce076c5fd47c58f8a0d7a734c0ad00cd399e15383c69ccb1a5c3c04bf797ee2c6a731caa70ef9398604580631cbf043c0984e5d8aee160c00d45f1892a087c2f84e5b9456006c00c885e9acb1c543838d649cb3134428346318bae18c42f74e57880e1a5c02a4e21836215742d948bb885e0f1c0fc82b082a305441ac8017001a131445d8e21078d39561e3842f0561394e38987070c01394612a874b1af1372e2168351071932961148ca49b0b372c6c28c489af319446bc4e4f8d261e02254c04f095132266248c89012d0a3670380650519393629085250076030c2474e4b880a165402a4e498e4614c270cc21b0cf638626e5c47508ee0c8c6e54e478bca093c3104e4587f6051c0c544a58c62175c2524e438926125453e4e41872206b41c64e3f922a23e41f288fe9c7b1bbc37a84d5016a141271dc033050d38e61aa810a9c6f1e7c3ce81b10b6138a6496849f1c52177c71ac5910afe0042435c5270a4a12442b485ed10d61df2719c5270a4a13642504e31809601341c8433f8512381c19f4e2f84a211241c64e2d851200c41474e2b84520a425dec353177938a649680eb0e3e14a270ac67f103103260648e149c4f08b41484d4b8cf2352a712c3e9166d388e4e7831112cd370633c8dc11c35388617a82b09c3f10ec70ec6cd0f3d386e33c8e198bae18b42f7410386aa312408180969c2f13cc278879c8207040c1c74e15834e042a14dc84105361eda709c5a30ed61e82708c35304b20e42707c06702613836096802f0261382e007825e9c130d4c2454e07851202bc1464e0587e20f8c4ec4e038eaa2ff25e8c35517a138062ee822d044a122c312492794e2226c1af87010ef521c649388709bff0f94586c31508b90e2e586838a9bfb143c39485851ac5326e1a2875b19362e826fdc7670ee2349a6fcc9c307be24d26fbc2f505f2081a696c76b0e8a34b261ec4ef09e213cc3a28c3d0a7537d61ed83aa951b130443d848b00961d145464def803637ba28cc519018a159a6f9c019002203b26f8c95b042224ea6f7c0190022131c1ad8d0a9bdb1d5c33a877687270e7419a83231892025c07e83929bd704043a68ae09bd32dc459b4db38e8637a26d4c56d1b6530361f8836706be035406d8701068e027c3d887770ada15cc6d44b918e661d424dac74b172125764da895c906f303441b84989bd31b4c21d879e967b0e6c59e4de78736299a6efc5250a4203442488b1f06cd23164d98545137223142a08549136e23f42878ddf0e6a1cbc4c989c30202169c4ef47f18fe21eda53dc72914f5379612a874b07360e326f1c72d0e661cd439789b71326270c12a839b0202169c6f0c3910e4609126efc9b31bbb190c3a847dd8e861f726edc6fb1939376606a83609baf193c6eac5dd1ba71c9c2ff4dd1842e17d26e5c1dd1b95373e36185e30c41373632489b29b97073404b4d7f8e4e35fa6e4c7270f05371e0ec8c52936b1ca44da4c8788721d1c23b8475190e20f2612c64f1849371636487430f3a06c43cf4da58e6232f631d875090130d0c1af47c9865a1bba18cc41908361eec3e48809197a15ac2b78da5108e0c646e1c7570cee) (ReplayFast.packedGroup 6 0xdd445d46479312327c4ba4179858e0fec00a800f05620a8c6498c57077e1c2438d864703ee05e4169483d948e327c4d547e38c8a2d8a323c35707f6005400782b105460b1c46581710bca315c2c88c930e361c241df86370776191c168817989b605e2323c3fb077e05143b6871111a63254323818d01ce0e8c1c68bcd0b3730a42cd87508d7b0f944ca46478e2220f432c8620858f005400782b107f601e41638c568c6f093c60b43bb87f6005400782b10546232c1dd8637028a0efc433877a87770fec00a800f05620a8c465894f046a0eea31bc94f07f632541ddc9530c7a2d8c4ab88e1169505c641d82a3002a003c15883fb0776324c62b83bf0e321c243b6807910a2051445a87e31272253c4a8895702e2255431786bc82e30fec00a800f05620eec62b807905460efc0a287e3116a324c384871910a21db438d883b059608d4491820902e218dc32346bd8602234c64a893f12a60f9435e8d4a8fc7005460c832b0fc522d61fd83bb19261c2438c8015001e0ac462b88510eda2f0c45a8943993a290a45ac63b07f60eec649876d128518de15183fb077e051400a8b2f08f10eee16388b507f6005400782b10546232c1dd82350c6d22ee61489a8877722d41fd8015001e0ac415182c71196219c3bd83bb117618da41dc729107522d616383fb002a3064195886705de22d43bd4a5b92a631bc4c6463794b6110c31b8b4b0c6e36945364ac9964626a2536cb23134d296e31b894284fb37fc13e882e92872f0c3a849278ece23563948ae68c8f24e44a7895512a6255c4a88647127d172e2c385ca9197089c22882d291930f9422e8927105922ee1ab82a307f60f041e381a9058e005400782b1192a22ec11a4851844e1aa4428463f8db6328431f894e8ef70a8c00a800f05620fec0c488c90b22006a228c6950ef50b1e1518015001e0ac41fd835700f201c400d8b1716e6179c464876f0352014c2288df705fa0b1c33748bb8546005400782b107f60d5c1118c19198201e400d85e7119237dc45ac1a9012d20ee00a800f05620fec3b385930f0e1aac34b801a846b0b4435182348ef71aa400d464787ca370231bc6470ef6290c31b8a448ef718cc3208a4a8c8f253c4a9862d12a105e629081790a4d166e5228647141511ce06b81bd167111b63c084df0f0501f60c3818b015201f21dcc425198d0eb6538889b013e0d8215dc0db12850ac61fd814b0ee225f45b6427d8c9621a42f786fb185105de21988d482d3134429141278e3a387a062c49f117d02ae37a84d50ddd01be7438e8d00de0cc405580c508e6230c0b4807900ea05dc0c388b5024d05de03a80e302ee222c15183be82d3063407380eb01c60e8460c888a818b02ac03783311d1a230c4cf8b1700e20624536814b0d461a4467540ab9d1a02ac0c3806f031a01c44c98ce3135625d46b883311186267c6a3813507b20d1420881a90756025c412882105ea29e444c835f0eee082465140ab93263a340378ce3135625d41ec83451ae20cc4461899f01a21ff44068adf015601c423c841116a626b45e68d251d0902ae53c889f101a20841988189026a0eb4149816880df3a34461899f12b60ac419d806f031a061c03980ab026a03144d68ac908f2264c208827d13560aec675877b134a25d41ee821b19350aee06289ad05623a34037818d0156061c2b085cf133e230c564899300e609f44d5833b08f2104409a897512b60f7464d8df11b8e2f5a13ec993135a256c74680551d22092c6b9867119d61e0c4d2856112ea1c1c10d8b75068a1e741af86c91026269c09eca8f100103161588e8d00de063405585d313463a3403782b1031a029c0628e8d134604f42878a5a82a30aec3bb413d8f162f343a8854711f60e74292893b0e5619144d24127829633ac3b78d6a818b04cc5dc406f85620cec23e846d135625d409e89ad0eaa256c1f780d105620cec746899d1182265c23c841118c201bc0c480c502960ee41dd83b7024e13fc2808ceb1346196c0a8827d114a205c1b38df11b8e2ee213ec7550b36268459b8777134a19c42ef866f0d6e1cac287878f0e5a1c920a8c3ef115e22ac40b889b06ce0d846d882191285049e4ba80d1067602e474b8127005e269444583a10bc2089413e820680df25d409e82b1067611e463089ad08da26ac4ad83ef01a20234461807300de05dc05380ab1d2e269441d86710d1a206467588a502a21dc44be8817111622ec1e3836703fe37c432a828a90771bcc37b864f0caa1b6441d82ad1191135e53c889f166d04f623689ab12b60fbc06882b10676026474688c3133e2b2423c89931ae210441a287fd101a204c53c8821151e227c1d483ab05320a5414b8135031201cc05584d7134a086c09e44d78ef633ac3b587770ce21bcc3cd84d68ef71a3436286f289af14442b3413d9356256c4ce88c1132e17a4342877b0aa2135c35986630dea18ac2fa84cd15da04f4721899a89af1bcc37b86c90c562d344d3446d9d1a0154748869f19d61d941b1c7290f050ac64ad8e8d1186267c74980d10562264c465841116a626b43af846d1356015434c869f134a25d45ba834504360d8c4068821075604d40c4803500f911b64ba82b11326256c1ee899f1186232c5a989ad0ebe3a5423684111d26034474683450ffa203441083ab026a062401a807d09c6)) (q (ReplayFast.packedGroup 6 0x2b9a67dca410b1a24d264dc9451936281a67cc5dd0456181212ec1f704b933c637c86fd1a8533be364862099af163c6684ac58b0a2ce2435c86b114a03445624cc78df21bf4538889b1b5933062878e790a6d310e6218c5d126d32c638f851b0c0d328e38f86710c01326e18a8217144d2ff611585dd15551ce637c8bfc812b025439c4c4b812a312a64ac0951c690a7e04a829e88a302542284235812a08d2649c0951cb905c604a8170872702541c94c89812a37ca63cc0951bdd040e04a810298df02546444c61812a38a262bc0951b09312604a8d94987b02546bf49b5812a26d23e9c0950fa5309e04a8cf8802302540084019812a00623efc0950fbd2cbe04a8b2e983f025466b48d3812a234a00dc0950035307604a8cb0983302546244867812a219a225c09508952dce04a8b7296a702545a94081812a020260bc0951929201e04a8806980702546014b79812a2de23e1c0950f852a0604a8a809577025455d4aaf812a2aba0d1c0950345014e04a8052962f025458b4097812a025a535c09514d52b6e62c8ada981329341f289d48d7b1af44d54bf98eda0d5c6044bd78f2a14d24afcb5113b20fbc4af4bc581d612742914bb99c0a24cc1f28920973f2fe452a4b919c022eba5bac229051600cc017852296db00cc250428d8ca20a32493c3ff124d2d36290803b0a492ce62908525167e357a146c5dd1c0224b41464b21816202dc147455f8abe1c9254fc6fb0dfa148454f852495ab307c1af4ac98bc61dbc73a4a9f81a212445904a958df619ec3208cee94db1cac29247c58dfa1f141394a578dfa035c1f18d8915a928ae292803b18b125c668689710d3a2942513c6fd19f61192511c6f90dfa0f946a14a1f945e1a9c4b34a1b926616442bf8d269427164c2be858f10e1280620b8a00896b0d441c84095896a0252500c3cd08bd27e61fe8786939b104c22e499f87c2295a4c1c3ed151525963248750929318d45b149238c562d8a04ac0950ea2192450049098cfa23862b9877c89e719fc3bb42bb85760d9a276c56918bd12f60ff825c812b13cc2768095144612f437648cb8c721d4241ec64d16c520ee31d8b228d5b03e41c8453b84220d9a29cc74d178913c62c683ff00a913be1f18d0e87730d2c1dc4095812a12f658284b589de13c4279872d0e5e1cc439a87331456287c4cf8a130f462b2461e8719071218a204ac4b5097a286c3228263144613bc04a84f109e614e4515883d143e302c35687430e321c7c2f287a704ba0e2429d8b91142514e625a84bd0fc6286a25ec4b50ce2288c27784bd09e61a7468b8965144e14e44e6830907d220ec51588c91b4a267c50f874b184d20ee2778c25153d14e641d84ef09e632f450f85dd0c3e1d24509854313f224240f38538916b0c241f488c8897f0f9440c44b59446252425a84bf0d3a29b450d44bf944612d44a4832d097e13cc2768b050de912fe3988735097d0de605e8378896b12d44a4483b89de1cbc3988a2b184a287a304c30f15d912fe50f8255133d12d651184ed09e612d44e68337116a1bd450d8653107512d6511892312ca19c425e84bf096a286c66e8e7d07d21954304830109de232c5158c2511c1232e39788c90ea2267c12a88cb143d12d64b284bf096a17a43598b39152a260a59cca2b16721d0c41d4a9584761cbc5398a1f0ca60954304899f06022a525a5c343083a331a491ca23124623864708a1e96731d8470b4ac98e8e385a1b7c36f0bdd04f609e8812953f369450f4a6d9532287c491c6530d5923863988751119718e450048c997162a7440c48b58caa0cdc304483d8c662a6a41dca99143d1fee411881a8ef7085c1b78cf08e7316542c0801a8c5b386410d836e810b19ec70c862d0109191e1f48d9b153a2cda1ddc9890c8a24e21bdcb63149d0dce5878a8a858f0dec37e83728563204c53c8a8f113e2e9a090c74b04b2005c6cc838d0242042a08ec74b04b2366408e838c84fb1ce44c24179983a1e420bbc63d16c505c61fd8015001e0ac415182c7119620ec0b88637077605dc5238645116a191447087fa82ef0fec00a800f05620a8c16388cb02e218dc1dd877b046a32840bb8b631942294c4708ac882ef0fec00a800f05620a8c16388cb02e218dc1dd877b046a32840bb8b6313222384591897482ef0fec00a800f05620a8c16388cb02e218dc1dd877b046a32845b181710c6e0b1c1dd801506ae0fec151800f0562232c0bc85e50c8e081c104877b046a0b443388ca1082205dc41e88e104fa22ee59189a484fb09f45918994907b292413e89da82ef05dc2168c6c8ef70d5c15181710bca191c10381790c6e0b1c1dd83fb002a003c15888cb0602234c162886705de1dec0d48097192a02dc41e8ca10bca081c1048411117606342b48591119232d400d48c998f2248c4648b631491248e4c68a5307ca1d5454f845c919319e45b188c9132122ee0d480e7173e174c4f6483d802a0b1c15181710c6e0eec41d83fb001e0ac44658a470c8a20f447088b596c6295241ec83b0546005416381710c6e0eec1fd800f0562232c41e47fb964626aa3fcc5910319191e0bc841102e218dc16383bb07f6005400782b10546232c11d81f704b20b2c169830110ce19c43bd81a9192a191c3fc8a450f9e26923fcc645042e09bc3fc87fb02d6001c2f787030df6) (ReplayFast.packedGroup 6 0x1c84369886a9a5b164c6dc4c258dda19f605b86ee838f12a4612405b87ca0c5402f86f90dfa0d7c3e28a27102629e402d87c1105e227c1378dff0eee368c17281950cfa0f1457687eb1b52071a30dc76d07f6186a67fc2590c4933c6718844b010131fe4e38e5c88b71bec37e845a98df01740994ad395a61dda5f0c05f11ea2454001891319e2243a5e4c3e30382289a5e1c061073609541c583911c5a3684433812894af19444964a2b80c23834097886700720a1a3c9c6b70c3a2f843c9426d88ba2f2413648378cba34da3f6c7270b0a28ac6c987630eca3972001c00311fd186e607805280bf1cb452b8d7300be1cc439a8d6b0c363ac44d385a708720e5c3d08bbd0e3a3af43f6461b8e6a1cb452b805f1ad635cc088861b0b4e132c4fa461b8e5a186c62d47ed9bae31bc5578335195d186e12a8439072e132c1c5838d0b5638e2265c25508720e5c63f87a080bf017c6b98bc31d62169c396848315850e0e3b0879c80bf017c088873513e9034e36480d281b3143c395892d1116032c06187251a5a35643b48cea81a7194c3f6405f8c361cac6b5838300be355c35b86c91d463ab467f8d0f0df61be437e8b5b0cf21524452889f1a8a233c40b886906c20d7c2f680d901a6083c26588369aaf35ac30d8cfb1ae61c245cd4d0f8a92282a67fc549140d33ee08889f090d712a4314461b9ad60e0c02f8a571ae6044439689f10b4e143c1228ac31d5a33ec36786c90c2a186c43589af8a1e169c1228105158624b475789af091533ee6b9850f14ae09543968ad91876194c435c549140e21ac5054c3b8a1e351c31088750bc6355c5b7c57719112d96068852290d71bec37e863d16b619e443547ed8fda2e6a4d7c76b19263a521c1c3830e6635cc0888ae51a1d248637e86710d56259c711821b0dc633fc1af480b8d9e178c31443838e5e092c3978733146e35cc52b872d0b0a1ca42878eaf167103263248a0e80bf017c064873118750326397805f17863ac46b9872d06d23adc39889d5079a26f42218b5e80bf017c06487350d79032602f8bcd1ae6295c0888ae50191017e6b98a570e5e0444396836900be2e7c75b83830191172e2e5880b07ca26ba2e5ceb513b10e0e5dc895f0a1e351c2d38ac30a1e09544ef8105020e24843d3844908960e0c535832b194a172c24580b116dd24862c386d30c2a025c535832b0b962dd4058848b04460a2a064c733139e0f94064405f9ae6295c39781110ee6017c57280c8923f24841f183cd123d017e3b983cb0b6e23c44ed83e307c20f3449a8cfb12e6270c5b2863700a6077c19580710312052c0a3885f0452017c53484fd1cb5321e3b08c869d7b004c00588789d7728d41ec89b69d7319245024eb78e321c2438d87610eda35fc4ec880b135d3ad61e689c08b0316042ca8cea924326bc1eb892081931ccc06489ce98af101462b4eb38d0a1f6a758c7310e6628c2716c72104aa18947168bda9d5f19442ee892d1d421c92756c5491419032639987310e5a316c5188a3504aa0322755c54914113aa65ed87249d4f163c7424ea39d4629143218a0a9d4b110c1a883949d47192431e8a069d4309545ed8d789d3f284c50d4e098e66297451640c98ec20f8c1e68929136e110c1a880c91c113a7612880969d3739743024e9784360c445134e0987fe0f0a064c0c907292f6e1aa8e0894af295c3968d731ad62f6c39887351d2e10e462d89a70b4e15dc74ccc890ed21b3c3ce4e978e5a384c74b85a716be1da4644c5831926004400c848b15852f6e52b8d731ad62f6c21c843b0e6a316c46185a7155e17325edca571ae635ac3968e1302223a5c2d38b5f0a1e1e8c3b48ca91a8e2f9c0f08bdb19113a5e3998d0f8a92280a5edc71b0b4e2f6c68786d3155d05a60b485d29c2f1da470b4e959cba364a749ce5d0a413a462c185d30a4213f43918c81012d3a365578bda964b28dc54fc5850e52143c54f4aff8e6a1cc4396872715fe387c59285a716be1e7421c843d0866269c2ee86cf19d615e428a8d2d0ace03340a94b258e661cc43968c5b146210e45928e130d9e3a1a70fc7270b12387a743c0110032006c43d4aff8b1a2bfa515c5850a1e1c945158d929d0b0064008801b112139e600882309ceb15145044e5d893e126c26380190036122272ac5451415390e3648b249c6b006400d801110f138a6395858f1c3f1a9459d4e178d9e2c926fbc5e10e49180e24d86a90c052f162c88bc49be71b245cd4a5794ae36162a48944971b1cac6634a578a9227242a487350e661cc46b98d6b0e5a37cc1f28a031412266c28785a71a8e295c50586c917361e8c38484110896331c280882d1719295e4cd85a70a1e0914082872d0a62288c52b8a07124a177439585871b262d346c2849b09161c946968769003537ce2a48733022228345728a029bdf0ac41af4ae58e521d842d3850f0b0a2b941228b4d0f061734061817b01d9371e2548a31184a28ca6e0c0c301d936c63268a049b4f08ec6d34d9588221f726c4c01b10513616395899b124a0d4c1aa8829093e03ac2944d7f87ca0f3435e89c116ca0d443924d73822227b26b8c64d0c96282a6b5c1110e5e2a1a6afc18f0b65352e3978bde9a8f012c02785369a4b1b3404b4d0f890614c25c6cb8d0ba12d6e37c8b5a990f321c5924d0d809601341c54ae78496)))) (q (q (q (ReplayFast.packedGroup 6 0x16043b4876b0c35160639585dd0b02186c2d1851107461c941a983551519186e72e8e870d5223322c0c72b0bba202c34a804d04b2233424f8adb10f5071e18a830504921cd43968761038e169c3ce86cf0da616040258101157632a42bc858919d516062d382450a6614540278abb195216240088c1e838f0c1418a858104921d8439986fb0dfa29ec33881c7145e191410b836e838f0c54124876114f60c142c087330bd2387c0e386a70d26287c7438a331c4608446ad81b5144d160612487610e6a1cb41f183e1079a13c42d3879d0d9e1b4c30d88c3123a1604340cabb0b99186e3b08b5f0b4e0f341f183cb0202110c1228b5513621c3466544f18e661cb462d892912ce26dc2c68e57088613c470986ab1d0d0c5618a89d1092b15144e440539d6e0f94029431594c21a0418282490e6a0c5430d8e8b04c6092437c86fd0e5a040439c8cc5142a279c46d8a3f1472085c6f5835f08b62814406881314f2124424a849310421f0444f87790ad212bc2918d9304e609c407480e701c21c3c189823b09160c94752839503de0a6e462841105351ce640883250a8a1bf45038a0d042e350439c481181ce151468c86f90dfa281c506821706be116c53c8491113e367c291461b87960f941f186bd1772172c4af88ed01ce110c4088a1b0c350c565308681060a092439a86fd11de23a44d289a3042e2dac1af8325179229e40e08315105e117c6ca89a891d309243b082630df61cb408088e9198a28e410b850f1bd61ca422d85351bbe12442d6858f0a4e3a1407485e31d5123a64748325038224d42a282490dfa281c50582170fba0d7c2088cf4926b098c2a28c9a91d3057447448ef94c20c141f188ef16d624aa477c30507c623a62a28b6b12491f9e39a8e8880a7172c5dc895f11da110c6b680530f33039402e81d702551a0653083050e6a1cb41248e8b0c33143c1d1872b0bba04046f5853517b61c943b487990d02366475f43a38e563b2a182c26304921ccc02f86fb0df2242c182890f18e619141d188a513da2b94287891500062f843bc86c90ad22e6c3848dde8747017c39a88fb04c60e8c47f82490dfa1cb440b87ff06be2d3c00188fd08860d443ee838d1b4e244a182c05f0e66242c12488ff04c60e8c4f685a70bba1cd447d872f0e5a2b94287872b120a35fc29a830512261b243278c3b07121e8a182c05f0e66242c287872b049227b45728915198e20b439a88fb0e5a169c29a81050c9a2b0c2db85dd11622404483805b161a0824108841111ee0c145a6849f0aee322434a88cc860b22345ed8ec284931ccc397805f0e5a2f3448b88f1146e040412481b50f8a276c30c895707360954764830517a20e4425a886714a60d4c4e18b9110be0f3452480611d2e0a1c11489728f8b0e6475e825b0fcd1866124872f00be245c6a58bfb0c322924322821708b612443978733146e2f34080872d0a1e14d42e187c50a451866397805f122e09246a5872f0e6628dc5e681010e5a143c39585350b8614945a681250c311f1609280e90c310926397805f122e2f3412483990e6628dc0808e0d025a18663978733146e2f34080872d1bd603845ed88e9072109263978733146e017c48b8bcd0e5a186452983050492255a182c10111e20e6c12a8653178623ba124c72f153e29244ed8a2913f6017c48b87350e621be437e8645042e2c945cf8a5508b60d7c248881314f20ac43e0889f0d0619d43bc85690a46038407480e7141e217c49a84af03de15b43e2827110820c141244b258e5e2a7c52482170c8a352c3998b24953f1cbc30c8a5300be245c3998a37179a1cb46428a410c9e0404478850f0a6a16a42d08d5d1cb61b0c6e7868d0dde096c71886ec8fdb0e6c12a8bc31719186639789db00be245c3998a37179a040439686190fda255c1cd82551c1a23be5e8839106a6217a3f6c72f14921fb431e8733146e288c10b8a9f14a91fb6397805f122e1ccc51b8bcd02021cb45208ecf0e5e0c54511821711de295230cc61908221cbc02f89170e6628dc5e681010e5a17746a585b70fda255c1cd82551c1a2e367668d788fdb1cbc4ed8733146e1fb45cf8a55161a20b42878b8c9d9f255c1cd82551c1a3124766cbdb07211866397805f122e1ccc51b8bcd02023b2430c89569d930e6c12a838a8c331cbc3998a3713b60c5432586191492288c10b8a5511de2a7c52048ef8e5e1ccc51b805f122e2f245b589348c33192c5e6872f00be245c3998a3713b628a44fd88ef0e5a17746428a410fda2954507805b041208444b985dd0202143c6f5872b0a6a16847648619072a2f6c765c49f16f53b2639586030c021a5472d47ed8e5e29043998a3711e22f3439687ec990b1cbc5ee4b419c862de438e80fd16812a5612a83928d031cac2938525190a3972160ca91152901b6340806d05813b1e12a8393051d2dc65b887769d8b1dac2d687a69d8709641c64ec1893e08bc4664ebf81c2122a75ec1e303a2025a75ac10101e51f2632987c89c731dac2d6879c9c6302dc04b4db9816e14126d1c253012d2d1e393822b168d368600c888c9ae704b409980ff00c6025a6b5c1d7012d21f600880190036218a2cec3fd0f0100262ce800910f90e3e38e871b071e1e6429a429b8df21bf41d583a9027204ec09b87b10535355e3e98a669a6f09541cd8cf1012e) (ReplayFast.packedGroup 6 0x2b63a68101025e04b4056880690231ca42c9840717ce1e1a1e7c7670e521c92136cda50c1614fc029894a80a30c2410883cf04da06d4028480b8b76117a3f3c7230f8b2f6c5e346199bf6068a1e7c3e10c310e561e78a0080cf04043a68483178e300c29987230126022c0e58e2102560e5470580668e7326141f189288e3f117c22e80a106061fa237ec63915351ad6246889c8b3b072c6b543819a1a3a741c5429b8ebe3412119c69d182e0b520fec7670b3902760e58182812b02743f4407387fe1d9c01080150e9a0e0421f809703fa1ad414d8095029601cc0c641fd87fe1d9c11981fd0e4a145437e818d19fa01ce039801a8dfb0ffc3b38e4f01291bee0e08d1108be1be648f89768c370f84184845c8c330c242324613918a26ea2f8c0bd01b90c4e1898cf28bdb06dc0df87b68417082c15dc2bb06bd13c62a2897e89971d2c70844af96a2263c1f48958895b24e41f28954892735242e5898e88b71d9c3c042e985d220fc3c643cf961e2d3a1aec0df01ca223a18ac211169e2c3c1e742c18e96096c21f8394853702540c3427d9a6234ea124c3550a2e04145eb80ce82bf1d8c6c840d98bca33fa02fc00904fa264202dc6431411002639887350012269c02f89111d62014e2418dea80131cd402f872d0492014c18a805b18b623ec49d88c30b4e39fc06c89a900120e740f38ca90ba2134c283808d066a1f5c6b9847d086606042c280e9081a222c127835c81b3169c36486531be6034c53a87a30e360be45ce80968013016c39a80d9134a26541248c5b1336192418a899711821cc439786fb0df21bf4287815f13561af433c8b5b114a227c40b886906c20d7c2f885ed01a2083c24884ad0a46184c6a285830b0e15dc183891d19d6035432d800882bf1d843948ac481b31cd402d824900be23ec029893b062a17743288be918b61cb473f85a70e6a143c3958ad101b203fc1128bf90c0a113424d8581095d016e18a82490e5a116c12a805b0b4e057c080839b1bc1057e3968249062a116c02d85a709960954069805f1226017c47f872d062a016c12485a7120a22c448089070df61be437e864902be243c1608915000619e45ad8899114a227c410881710d20d841af85f10bda03441078491092612b429188c70c2635142c383170d6e23cc3d38af305350b0618a805b15ca09220afc72d08b60c5402d824904aa2b6436786510bba1cac4d7405b88b60c54124873300be1cb4485839b02be28cc02d84391d921f5c68680fd1a6d057e1cd82550d92194c4358a750e4233c202dc249062a1ccc4e7805b13c6235c02f890b08b6095437d86f90dfa1cb416084110886378c2548a031af2192451784f1146a2d6c44c88a5113e2084544881710d20eac1d4845f17e62d3c2f880bf03e6057c06e44f184920c543b087330e5a116c12a89cf095235e45178a030c92202c02d87290b0a29ec59c871f0a2221ac74386b71241116e18a805304921ccc02f88f508b6252a160c05f0e66242c029894b0736092439682c11d92343451980fd1a6e018c6ab43158e6a3a2c4f6872d14c2040418a839b04aa2f441c8870f0e460d4c1c7c1011bd6363c245436d8e42295c750431580a6253402983058a8a2512160c73300a6252c12a839b04921bec3968ec91a1a0e345de80f901fa1c8443d8d3710d6295c65286b7145e388c4b3863d0cf6086c67441c78c862412029c2c100a609240e3873500be1cb462d88fb0b4e079c6548d5b1d310b060298249038e1ccc397805f0e5a10e4709830507320b04080838f16bd0b0602982490872017c3978733038e0b043968e13060a0e6468681e708f62d0418a8e170df21bf451a8e871466350c51781e70872384c70b836d1cba1cac6d987a10b563a42182ce170872242c13885a716be1e8c38e86d319023a32160c0530492071c39a805f0e5a0b0462d88fb0b4e079c1c185d10b9a1b3c269857919d50b0602981c704921d8457f873300be1bf421c8e4316be28cc4858a2f0732079c18282171a1a309c1e5835f0582259a18ac3991a1a0f2c18a847702021f120e3c735038e27b402982490e5a10e41cc8d0d1c12040473d87c5020237ac7068bda862b28d475d83f107de24a44b381d918390c1621c83991a1a321a138c011003636820e3c7e71345016e39983e507c60f841e684f11469014e12487350e660c1418a8053139e116c4ca4053862a0c1412487350e5e1be437e872d038e09c42d3805300b618644d589a5042e288c1af89a914f21b246f9889f1c721da43bc8ceb0ad213ec2e44619849209c422dc5a70202143c122405b8e5a1cbc39a8249060a071c18a827100a6116c4d582630e6a016c6f885dd0e5a092473f85a70a1e1cac56883a3198e03fc445882d10a216046f984af1352104458645818ed21dac00d44af97f21c943d38d670d9e054c00d8c930acd016e39a88c3133a265c46082490b4e16dc37c86fd06be29e444f87770ef219c42b4899b0c9a016c4d486c90c9e1bbc3d188670b99116e39682490c3209c2029c6bd0202014a138c733146a0f9412487330df21bf43968581145e191410b8a2306be116c519881314f2124436487c1113e1de42b484a91406148c25780e901c209c443d823b0bca18a22c0c73313c6284446b8c5b0b6e0924398872d0bba12a45018dc70c9a016c104821112ce)) (q (ReplayFast.packedGroup 6 0x1182536c3e91c2928b63a58bd4942705ac56f83b91a0e1e3a270c69d0ded041628b81050a690ade64184e118e20bdc15b49b7890e12042f989ea923f1dc40a5897d0785246e3b38b608c13370c304480b8bbe18023ecc5950f5b1aac3c34313956a1a1473142c18c9a283a07acb1f101100865ef80f50042261a0f6c8ab11360b02010c0f503da28fc4e8802113460c4c1f287ad14761f64406882b113220245c58b23097e18ac36f85eb057a28f451c89690e562ff23ecc343083a23740b58adf0c4e30443ec852f14591f6628789c28f5b2c8c3cac63914091ce6111824f051507b607a802113461ca41898a0503da1ce4591862b0c72190c3248a3b147228f45fe840918791ce65b58a6083db03d4502802113461ca446e8313164618ac31c86430c9228ec51c8a3d0bba1a644968bb5112207b453044d789ae2ad2308c7290a223632124c5e1170903d607a849483db143c1ac80fb0f2a258207aca6109e2008407a8e890c22143c20e81ed0df226ba0f6c41d064a039c2a28a0d03da092462f8a070ad229b2308c3e5135d09260f687511032317c2f585bd0b72092207ac0f509e114f64d0853d1335063e6b08d9281eb29845b5850f0e72202c20e87290a8a0c940e084ef17ee20b40228a7110122a2c0f880d101aa036c292857d13ba1074277882b02d61844077850f0a5a0c4c088818f0f5a01243ec89df1abe03d239cc3e307c20f3448d8b6b0a7e1ce248dc3cb0e52246c48f87670f06284c34b81fc8e730f2c3948739136e164c30d480b80423a220f6c899114a2b7c544880b1821063e20e811102ba07041f184ef17ee20ac416823b02d629c4308880915162c8c07780bd041200a40f880d10c5604ac3d6828b0fb202cc07a818f03d91e2631787888f2b1e544ef4a57845a295a54fc22b1ca52a5e18e8c90951b07041f3845e94af08944454a558c461d2425443138626253401089a31b622c8a513c3e1156d288e662875082f305ac56f81790c4d287e6bb879086270c4c24a4a1b82e20fec391871b0a22144c24683c1178a0a9c00849fb93ee1d5468448ed878223b41e349e38bca0d5c1e749db83820fac22f49c382d62b7c1bb8d7718211be60e085710df124d66dc86ee86270c4c278489d8afa3972407c53f14690c4e52f8021126a0c142878e890626203c20e83e5113a099445285b918bd203e64e8a46862710744e1831303823814068880e93870c4c4d8c0e706490c4e395841d0a4a15a418989af8a8a283249ac30500423a2420e892903820f8c5fb845f105a29c440482670ea124a65b583249243206c455862716361e3c077823b0d6e3232477c40719c123b60d4815491d303fc29948d78ebe0ee45668790918f0d6454b489d883a09944578c1090b30d640a38e67003120ce1218cac901f0dcc22f479985ce0dd2189c26507ca0c4a3c9c7171c911c062be8ea68df70c241f3845c8df30fac5508c5e858f010c02282c68c371d9c3c145ed806e1282132c3e504c913b61f08cd90c35124e312861f03ee34f21a4ce33007a149a010c02117bd0d1e1a3834901b9118e10d8366875b18f451c436f8e52124a010c0210759047612a874b0ca2380459e402180420e6c3a5836f14c209543a5839b020204745e88ec9165628ac24543ad88c60eb2249c0e717dd118e3a68a60875b00841cd8483023a29821b7c04b009a023c0488d0d096a113a189c8a518bd09b638086ff06dd092622f882b105a2b7c538846306bd04760808c48804300844a6809d9b621d42039c57d19ad0086010849480a32a2440b8312804309b402889510042034449c807312aa12b407380e901c2246442c81c10ae20d4c08e83ad0822203a039c051127209b44a8874b0042034407380e901c2246442c81c106a6179467b893d079e143c44e40518042034413680510492124c2a2853f0ea218ac07380e9064a070446387e700e602744c5424986a2151429f87510c56039c192897f00e707040738bb900e6280c04ec0e101d21d340808ae10a1e122c29a859910ea04743c98411159501ce52680730bd9014652f802101a209b43a6810101ce03a40708ae10a1e1f9c24585350b32014404e83250df21bec415882d15be29c43c884630ebe0d844bb409d8822105c08e89bc80a30f3c2f285e1128500861828545004214fc50140218a8a0084136852d013a092424987510a1e25fc68c805107461f9a124c1010e9a15145b4850f064a14d44d981c10df216643af84171066117a010c26d004213c41a883e30a7e1d4404e84ed14c201463a5810104920144570850f1ae2346434e872b07462f4c113848a8bdb229470144ed94c21d2c1a8850f079e177468c4073902e2a2447189ef143a0c4a010c53f00421d44326897e804309b404e83250ea20084530864d0e960d44080824900e601440b88d191052143c1d14051820219343a5850f141a258c68c80510e562294160c4ed0a4900865308351004202b204ec053146101461f087ff15120142039c35105820f2c25783e502e223b444780750f32025c033c145013900861ff83510ece00843a681010492019c60182c1009e025c0eb812b014e01740c1848b0f2a36640b885350e1a01ca136c26d1b4a2532189c3e30626082e10583491bb10c4e69985ed08be0c4c23248c7936e33dc4c246f987a21be244ec53f1295) (ReplayFast.packedGroup 6 0x27c26c0c0d107c6241c48088b10ad215dc2c285830a3a09c448a87550ef2365445288fd102e01443b78a8b11ea1fb447d44e18aee160c138862b09c2244c52ac649120913866e786c314a90c5e384870f085e39aa0ccc429075606643c84307862e0c1c3f4445b87063604709440b8e4e332a1dac3f908b50bde115832d0d3a138432a8c6b0dde14047298897059e0b5433582f708160ed41d78b810db137c61a2821b07aa0d7a6f4c2a711a60b426f2c00911f1378e0e083e708c90e0e2d18382883f1a1459b88a5113e205c434841f06bd37561d782f5055d109e4e98dd512f10b8e21383a905c61e3a6f0c9d312f237660048c9c9baf274c6eac00918621d426e6c65319df1d0c6774dc7927e25e46dcc009139236c632687509b4f369c4bc4dad801225926d3cd7713a5368e00487509b2312e426286ae9aa7161429044e18caa13826a3c685174d32a63b48d9096df1dac2b34aaf866e32bc0f48aaf1abe1c746eb4a938336189a1b9c21704e5045e1b98115022e2b1a1b9ca9308be044c1b9430388320c0c6cd40d38b4e143c12287451a8e354c69a8b6f195217240d084830a02368c0694da18d361bda68ec3fd03fa1e0c2be8d1c9b3f15fc73b480b8d2a202a2dfc4f90b7d366606b8a8a96bf381c5af828897ff104c5ff8a9d13b5331e72e8cc69b2b2f9455387fc9b1f08941444d8d843620226bfc7611a452a4e22f8a930c4d35de0048af4961b168c58640a9831602a40c34cdf9a3a337c347896e9adb00246ee4d6b90ee357a6b0c09716e638726afc74708962e026abc68f19692b4634f8ad09a970d0c1a2899294d71b343738a6b0b9d3526742868f1479345e68b8cdd0d1e29125f7c209042231ac4b64b3f967e1a946ea45958d3e165459d4933898e00645f7458b9266162c51f4b818f421e7c2d58d2495e3158457844e98cd62e021a7c4e90eaa289214bc34f052e1e12173c2e70f1d35163b78e668c33062c0c3807900e218626a1ce4500f221623e1c6990e4e2b1432a8a8108121f0a6a0c63b16c534ee0b888789a731d942bc8d22986f30dc3a84d378bd62062699cc670ea134c63978d299d461d42688c72f1bb912be15c84ae9a17190c5064d0787d60f8c4c74cff8e5e33e668c875099eb190c4bf4cf39bba2832678ccd9121d33a66ee899a89d713a401184eb05d1338631786450c8628246f2894499b33774482441f8e0617ca0dcc1b9083d335e4b6817110b221e21e7c9e3079d332e38d87630eca3a4a64dc7630e012d161f18b44879f0f3c643c359091530ee1a1872b0e7610744e18c3a906f206462f84cf0a9e20da33bc81918be370c26785748c8f1a1c33b884688431dbc4e3441f87ca389410d8647114a0c0c64d8a891a51085610d8c868373107c21083e51c4a086c4528c9b1512205c23282150371331e34d85fe99631dc43924cad8ee23972286c4a70a1a214a0dec1bd01ae33da3ecc50f1726271c3ec4a138e76284a652c0d7158d32366468524994703ac0c64c9b9c4a0c3c45287b7102e0852649c0e301d622425a2c1bd01ae2d1422f4a1f95be05ac3af8a1f02e532462f68522991b14845a680e309111be620e86f899131c546b149218eaa00244068a7115be34e44904c878d0a37a2609c5df182532162f684a109b60b3a4fcc76713f11bee24f80e90a45082e3aa83e50012014445288af097e1de46d4878f099e1974420820b14f220bc6ff86fb0965320e2ee864f17a617fc06c8c81807a1222639c5111cba148c074848d10a2006a638c71b0ede1dc47494c6f8bda0612624c0e9003930f60748c6e98770d0c3aa83e5101a22644048dad097e08246514c2781c603ac4464c1f8b2215fc42c4c0380c238ca5fec6390c5e281a3fbc34b02d6208456f83b90f0a1e3c173866115e6167c3fb887e97f728d4080891497f3051c43c4bef8022006c6854af386961d7c57983b8973719445cd49218e762482304c3030c112b6e3a58bee91af1cec46b47ed8e562b6a39fc74b0fd918ce39f863297c31d1c5f04bd58e9a2f52428c72b10a12fde26984d500a924863a489208c130fa43044179801205e2132c00904c92fbe1cb8ec696731ca459c48d7884a235a189c3ef062528ae0058a2a95b71d2c757438f8a1e0e3a3f6c6510fd911ce1f18472958f0024563483387f62b6a319c63310652f861cd8cf0952b1d2c54a4bdf8e2e38b20b4c58302d11f663958e9481a71d14069412186a6048239ec4070fb1129639e84a490b30fec42c4bd78ec21e0a1b6c71706d92f561cc8eb48e1b1c346584bcd8c9e2ff2573c72915cd2f263288cf890a3178442846278012189a5e1c009185104163a681048e0316143804bb38e8a3b125d5c7451c712e7e3a38ea481b31d2c06c49718bd225c25cec6991cf917b626e85ec897b0bcc25e4b9b8bba2d1a5c6cdcd0ea12da6528875116c319245064b5f863a025a372c6e50ea12d6e3a8864912fd2d561f48311175629b25a8cc2914a12c965928b4192a62cf66b88750964b30a404acd2f0ea10106020809496371d345d94a818d4e2a045a34b0d8af639c257fc6a103f91c1600c80111b11070e1a182650e0906e60dc81c295e70ea4572c1f5048d2b6e0a381870af6162c42cc8590ede0062568c5890efd2b360318132959710243c14ac58e4e195434c8a810bfd11861f381bf061e))) (q (q (ReplayFast.packedGroup 6 0x39d451d85850706293c1208a4b02ee290c70c82bb146109061208e7514761d9c53d85850e522b44691868f1c6a116e2888b38870739d451d8483141235541bdc5411461090622a89111cea28ec4de8a810572090438887070b0a35945654241848228244c5837b1ada290a1bdce7514761c9c1bd87ef0b12332a1bdce7514f628ea120ce7514760904525837b0706359c70f88308707131422d4241931626f454089111cea28ec00488e50d1e1a6434f8e35148615e46f8821b101a2b7c1c18a4f0ebe105c1ca82410f210e0e2bc85a307061b343738abb0b9d2a0671c896d1316368c5258e75147618ac52c864b1502254271cce39149e25b473a8a3b0ec21a8453d4e3992da262c73a8a3b0e5216146278a4b0d421dfc3f78be71aba03440da8cf689e71d6c2794e3185fa1b6241bce7514761c9c41b4ddd9bba262a6b3ca4b1ace262a488ceab122138b63af8cd4800b100c3b38c1d000a3af20f9c75f03e5389e5258c4f989e262a711c4031cc93886203887e97f30fec5fc4e1d9496313e0048c4e80fb052c03e4d8f88fa11dc1978b169a77262c1e587830c3601543f789bd0d560f544b640df81be039469d4d679aee290a5fcc171030e328c5fc4d37868a0f641af4ce1842e0fbc342864516e1335e1ce8cc8995f10943fb4c1f801234dc3a84bf5983e061a093c397066e32bc3a387d71d7a049c5f04bef80c2389a577c24d1b1d1ffe3ff898a95cb082456a4acf8e5603440748367010629e45fa85fe923f2fbc4c5487f8e522b3a42dc96d07f6239403a807100f2335c5b9891e90931d7c57744f387ba13ca41bc5890af21fbc7278e3490631a4c71a47ef8eca1d8c71a47e98eb61d544de8433149d1f6604580af1cbd1d3e3a2879e89cb11f423b8437053d12c629285270aee397216fc35119c2290a012c78b0e9e115401085b708b206dc0df87550e9e2874471802511322b7c608878f05be1eec42d887f0b3e12c425382bb8a822822012c1b707d61d543158a1d13de238c6d487790eee15a426786710c1225b427288af004a205c5218ded0575009639586fb157a21e4113802485770fac50e89ef11c612cc15d898a89cb1d5460888370f1d0b862c38483141215242a08643122228c452180e71aca359c5f387d884d328744f788e302cb1d6c1e9841306961cd43a887f1114a1de43bb84cf014a206c0b5882310560eac1d4845f0aa2197c2de81610ae902963ad83d30e6a1d443f888a50eee1de4267841306960ddc1ba8115105620c441083ab0752065c060855105c207d432f814114fa008c5768bff02c205943f788490002091c614864d04d21394052411588260d2c39a837506ee1d6c1e987770ef2133c4e6845f05b61b7c13480a1022a064c2de8a6f0fd236a430447f188260d2c39a8a89103e209c4e6845f06ea0ea40c882db014209a43f88ae4957f0eac55f8776906729341e583ef07e20f64604896d125e26f40f0858702e2328c43c80e31065328e03a8ca29c331ca466584831a46292c6aa837a9bbb00246ee8a088ab300242ac89bd0eda1dc43b782e5160a1c2438c8cc71c3115662ac849b00121c6c38487190ea218ac29084df0bfd385e5258c4f989e1d422acce170ab23866525837b989e0dea70bc76b0ed238d22acc345141238544a886550e121c6447285590bfe1804104822506be320453c889f17ca15a42a48abd122115663a9871b0e1219c433287771c6a22942ac88170ffa03442924e1584c61ffe55c8da285cb1dc43b78e3484df1a3434d8010832b2ae43a840418ffe2a2422e826f04e606541728040978319346d14ae98a1e2ba25c9c5dd1781158600485150a622e4c2d68020835715840d54e1380120d143af88889c23194c5ef8a2c9c1f145c07d853699a715c44794cc988fa11d40f18b1690cb1d7c1d58785026e04e466446619c1a383a318c1e308f9129625288650c61102e205891083e70b8c014878507561e3c33081f3017e334a66ac2e3005210940b983b90f0a1e3c05e81f119a92d1e32a8b469ad304640618d68994b352c1af46d18ed21b42078c0f11949382e3a88e0980121ccc4c24e0783ee21aa702ce19152237c26ffcda31321131e263801b00220064244848d0a4137ce38a89329bdf1c6c3b287630a52240c00884a096e337bc136870316e136062128a1e8d171d7c3454cad85ea19ba61dc3ef09ad2c7e58f836498732a9c55a4c278ede32b2479c67f07e61df2270c76f0e49102e397875113da13842c28c3b187224146c086430816243a270cc3b13da1cbc22a8907120222c448a875511f238fc61385690b0e1de447988a500a223d43a8825509c1309e61d8b631872309c5f38d81920a27c4321850f0fda243a613cd8111e630ec5b18c3904aa18ac3a58c2706a61794723890513e21924321850f1226243c3f686c30d961cac1128c71179a0acc1034d8196c623e46c081c7121d0aee2f586750d060aec4204d818e5636046f98524987723e43978751187627c269bc80d113234dc1af4c3b8c5623ec4f688b30a1e241432486431226243c61d89150b0a37ee2058d229b0327b42ee872b01a2057439788b31b0237ec4068adf0ea218ac61c892d01da031c28980c313e21d244ef87250b321d4c6388791082e23f26fdc5dd0e560f8c5458bf306c223ec47e83410e9631c43928df38a1e) (ReplayFast.packedGroup 6 0x1f2400246d9979a001236acec900091b4e5a480048d9f1fb400246cb9792001206cc0d900091b2656d80048d871cfc002469b90d60012090c12100091a065c88004851b0a34002466d9592001231bc6370009195e6bc80048ca7380400246519b660012327cdcf000918a65e980048c4b1f7400246239a3e0012310cdc50009187e4da80048c3b21d40024617996a001230acc15000917963058ab88bc72fa400245dd96fa00122accc0b000912d65da800489632ebc00244839126001212bc2570009096e12d800484a7094c00244318c3a0012127c24f0009096612c8004883f1b2c002440f8c2e00121d2c6d300090e0e367800486f71b0c00243398bca001212ac25500090bde30a800485cb1d0c00242e18e92001216fc65300090aee328800484d31d2c002425f8c16097a130c60b0da909063058260846718a4002420b8c4600120cac621000905d6312800482d3187c002413d8c16296206fc6c9000902462f18004811f177400240898c161b6202dc60b0cad014e3058482809f299c002404d8c9e0012025c3431566086c09e40498d1a1bb2012c3370caa1bda00ac47908ee0ca41d0401382ea0efa005c00b0e6a1d44027804b11a2150431c88d911ca1d24570400b9186024402683a500a61d1c047800b089e0092005c8c30016014c3a688d90092230c029874d00b5002e46180530e9a00540058013073230b2029c04f00962b8402940498092012c29f813103ce2372026c8c30122023c0448c2101be0134025804f15c10136025804d173e23c425a805b07361cbc61a875081bf230c3a6805280b7005400580131859014e46c854111a100963a688d90a8634343a580050e5a22cc1cd8cbd1171001673a8a3b004a2754002891103ce1ca42c280530c222f9c0b48e350efe1a3c3498d6680a7282448880e91cea28ec01289d5000a079c2c285cd0ba61ca402984d10fde12843bf86931cba16841bd4053800a39d451d85850e52364c1bd4005931600240ca8c4f1496244473a8a3b004a27540f3805314122e3c280898b149a001400488e504c60e7419b847b08221fa460c8b1716a6269c4de8d4b149e1fdc2a0880d183e28c4545835f0ea2290c28780d1041218ac3958c130961014e01289d51cea28ec6278a4b13162934002891103ce15a42bb80df00b625441ce833700a611ec09689a708221fa407787791706189a06fc569189e292c4c58a4d000a244400488e501a2147c06f89510ea218ac3228a43123e2b3a06fce75147615dc2b4802513aa313c525898b149a001448881e7073a0cdc23d87e90ef2229440b80531516269a029c02513aa39d451d891103ce0cdc1ce847b11ca2abc21b8053183216d415d40059cea28ec4c588331316002406f8951000a34ec3938942800b39d451d802513aa037c4a883cb1222262c472858d106e24bc52183ed07ae25b44de8005193e269a06fc911004a27541ce83cb1cea28ec0f3898b11ca11f423b829f065210c44b683d5137901461ce83f9199211dc19a8b16804b262c0128e1512a100961208ddd1486262c012896d08aa39d451d800911ca313c525875105c20bda012c241149a01444de875b13161154604802514863acc6f84025804a293c1208a4d00a226f44c5834508aa30244888e751476239413480df134e24bc3a38559189e292c6af81e510ee35746ad85691c6a1b14689820a81bf00945278051137a09045268269134e39d451d891103b611544c58c0911ca15642c38d6b1c3900964c58051137a39d451d8009082e00943a882e1125d01464c58241149a115460489111cea28ec02881db01be293c2c380e70a462fe4248896d0466290c156c21b083d08ce0288e7514762444073872b14122ba41bd40df9c4e39d451d891100a2076c472876d0ffe3774521865501be0ae415682330126022c22385ab028a2e040d987171ca603dc1e4822d14c90ab673a8a3b0eda2394346869b1c6a2c342bd85a30e2a29ac3ce42338fa632ec69286ee81bf2444472896d10b60fec06f822b00ce08ca154c6850f7e2efc55b405180a211541208831081d016e70a898a80a30ab44d380511486016c5914051925e20c44b6805113160ce44888e75147611541208c09149a23942ac872b14f62af41ab83c105520f0a156c98b125e20c44b680510672244473a8a3b08aa09046048a4d11ca0d4415685590e5629ec1e083c3157a0aa61548af10d010ab61208a4d1316115460489111486086c34282df16e1014619c898b122239d451d800911ca15a42c1857705ca38d41c189a706a20f0415582ad0cda2aec70b8241149a262c22a8c091222002450e89ef11c635445278c5f114a01444a887510fbe18ac16f892d10f10e0e1208a4d131639d451d85830aee38d42b4845518120d0c1898a430e560e0c6278a4b0caa23cc6098ae5149d23ce36286550d1a31021c1cab916450ce620880250706293a105c98b04822934276831312a2290c1058a4b06721b1432a868d0ddd082e4cf8a9d11e500964c58241149a11546048009143a27bc4718b55004a1d44416862b1136389462f88191486082c2b486710e5629ec124895094f7244439586fb157a21e2012c98b0482293422a8c0900121d44488845f004a1172418cc4f1496262c00487510482115473a8a3b11ca2ae402d82f714850aee0f28b768483)) (q (ReplayFast.packedGroup 6 0x147474284c91c9624ac09d8a7d0f562bb4439806900020c2c344864504e514763b1809106f619ba26ec7291482092c59d82e50ca2037c3808e370122185c5268205055d12760048ca689071ca43b383f9076a11b46148d48875f2edc55b89b907da2cfa1c9c96913a21ca428e849107263a1472e84db093a13742688a3904360ebc4d18811147a0cdc37b8e4b076a0b7c49589b916122a441be43af93161d3c3a4861f03c61e921c9c51d092227441ce89690e521d8c31280910b2a28f424189a30e9209541348dcb13720d141ea887514723a8c10d867b0bea21b440b836501a20e4c1d7815f06aa262c50d8e3a87270e743918393159a187a43ac26904aa1b3c2898680890727442ca8a3d0922204451c8483140a290441bc64916c520461a1821b0c7a19ec2fa886d102e2acc5b183cb07da2b9c495474f889a2982381c9b5134d147628e86258f2a368a28ecda30a3a28122cac2df066e1a3c1bd86ee8a3b19243218a3d0c4628e2239c29710c902061ce87230e2a14741c9813300c6248404043938e2a1c8c4da81e3086a0202053c39d049a2ef41c98435124204fc4da80a701621e921d6ca3f01ea0eb21ffc339075f09a41a98724875b27441ff83af129a0eb451e444d80a637aa1d6c009160e1d443df83ac87ff100c39486a119c6326c3c043af978628f21bec34507ae0d7a07ac009147e03d44a68c2b129a1ca436d837d0ce21a8434c868f0d3e35244b48a39198a310c380851107c214846ef84910e0637445488a2686fb253422a87291b4a0df44b483ff14821d843128b3b0f021c042c98409075e20da1bec94d1b4a1154394847313721134520876105ca037c31286211676393471b89110e02163c28786f310ea14140588a7f016a27b41be8387026111ce39489f90cda1c02226c78b16ee24ac71087650ec63a144088c931b46214466243ff84220c2422a80090f16008418a890d137211cc3b3892b07fe21fa07ac455001228fc5728b2f089a25a41f080f512562d7c2c986db0e522cec6bf85951a9228e428885d7043618bc6ef40f5889a1154394815d01ea26e42048b7717ae1d84740870081eb0574226896907c21b6c22a8729001227a4010878b126a28e42eb821b0c5e03d43808b3b0d3e35242888dde81eb115400480210f1624d451c862f089a25a410d85d70ece0f84394868f0d8a1e04029874f15060ebc4d1866f18ee03d438985e7092229847078b7b11211d3e3a78a60926b290434c86551afe38a43808b970d8a24d2226c6db0e5211343b38d1c889b2d1c495832d0d42115439489b916ee1e2c3b08b3b1c9a1c042c78c550d8a28140298505011a022c2268b790a922432226ce370b621d1c22687a296f31d3c6f58a7e96ef11540048a41004206f44864b478d42388438c8b4714722dce3178da2965f28fc572845500122dcc53089ed05c200843b08b2e96e71b6c22a80090d3e35245af80df175629825afc02113d92d4e51e8b499d721d4220ac415036e117a59fc92712552cbe06f82df08952c5e315862f161b0b94225c79f0f3a1bbc61281b1123e0bbc225844c95e323c41e14ae9873a104456380ef087624744da806302612b9655c8a3c95b72b2c23a843513692b661fc8a3090f321e4031892095a3248423d41278872049a567c6431409118e1f6846295970e6423b847d06762482564c7271c9d2aee07e838a95733ae46d14aaf87361f7254ac009160d2a061eb836494f7096430e8c4d071929ae129809694cf0fc47014a139476284c0e8895094cb0cd43d24a59931a293e0048d2891db005c151817111d9115e15c8456949b143c170872494970d5c1ac801c8a571c3c29544e59a1e244a005c00b09c9290e0058c5680a3002c0284a3b8016363a518c00b19ad049e0058126945b002c5674a1f801637a22cec00b0b3928760058d809437002c6404a1380163322504c00b1ac127be0058b5e8c33002c30c49e3801632324efc00b143d27560058c728fd3002c3f449c38016286a4dec00b13851ad600586b48e93002c3a449b580163af24d3c00b1ae51b2600586c88d87002c361429f80160a7a1c9c00b0725262e0058c5892fb002c6bd461f8016187a3e9c00b0fa525b6005897c92a3002c597448980161222247c00b091d130600584c08987002c261448d80161232469c00b11a512de00584b69287002c4ef492f80163072490c00b1831219e00588668897002c225491f80162dca48ec00b16a5020600580809223002c60b48f380162de20d1c00b034523c60058b168107002c04140978016025a472ca330a82282a432c3db10c914ee1f6853a91c7093c105406f932a247403789a891b3002c46e888d08aa12dc26084c30f161cbc010872911b123762a4882891b316dc38084c691a3035c461c3f1151522e60058489091a2e643948d528c17182c71848b38c163392002ce070009224e5c9800490f3384400248779b9a001243acca9000921ae677800490b7182c67648379aae0012419cb3f00090f3e1e780049063319400247ff942600123fbcde700091fbe5ca80048fdb248400247e9990600123efce4700091f7651680048f93394400247bf9736001239cc73900091d2e4f18004823b0474002449389260012265c4cb0009057e0af80048e932a54002474395b200121b6c36d00091cfe5ef80048e5b) (q (ReplayFast.packedGroup 6 0x79c096418f8a1e063a3a9c4fb0b06172205ac5cd016a17223a7c7450b1a34d23a5c58900a91c0e2ac85c90d321b9c59c87150f39034e4ff80d313011c062c6879c8d5b07ec50d468b8b92171c0d281e90d13025c4798667883e1bd2320c1e70b8d18ce39d8e2c8c4b1cec4ef4621884a2bca154c2110551186e3ad8abe855b0fbc15642e38ebe0b8a0ccc75f0331105625c8cc6878b0e741e2404f873a013a07ac39901e90f461e8841487270e741c9461783c629922f1c73b0d15174e39d884880170e5c00545d187c236322dbc65518c5165e2db85968a0b16dc28245038b6e140a2d9c5b70b6516c62db85b08003174400045cf8b9e00022e6c5cd000117262e480008b8f174c00041e583ca00020f4c1e90001073e0e7800083a7074c00041d583aa00022d0c5a1000115ee2bd80008af315e400045778aee00020f3c1e7000117162e3800089fb13f400045018a0200022e1c5c5000117062e180008b57170400045a98b5200022d3c5ab000116962d280008b47168c000458d8b4e000227dc4fb0001160e2c180008b13162400045878b0e00020edc1db0001077e0ef80008b0b163400045598b0a00020f0c1e10001136626f8d7c89570fe419b8a3086df0cdc23c40d39b5a034a1a7c72b0456224a069c54500022f044a384d914420b7c1a78a2901be29d406984a90ab2082c38c82530c42025a1a7c4d91782251c5108545000215242a089071422143c1b78337073a079c027847b08fa35744ce841107960d3c2ca85e31bf90d3e1a18bc1128e136416f8009144a0d3c3f689bd115e2a2c1af8c1f103e03441048a19197212c21b7c50f1782251c26c800913960dbc512834f0eaa0f94455889b18be1ddc3a885690ce2190c50c872b074612d455e84aa86df272c28784d905c22f044a3854500020dbc3948585157a2d3446c874b0f8635b450c45e3958a34e472e45d595521f5431944dd97420fbc3ed44d98012232c4ff44d782e2270c4f144c987ea284a24ec4250ffd120e00b800f01d911ce33c8641042e2dc221ac3d313990b0e1fa88d30595054616188d28003261c0008150863b0cac18e8096878b26d41288a631629013e43c804e83471cec1a583df0eb62d8c0d18c1e876b051c5fa41a38c5e32ba054c34507b21d6c0048be51b2a2b5444c816b10422b7c66a409d8152068c0c34001930e00245a98987013a368c000872b0f2a1b6204ec09d14710ebe1aa86ac822b04543a843ad854e1a5416940018002261a1d3c2691b950e4e0f18acc85cf0bb412e423f80c60a4210ac3ef0c5e175c10a407d9bb634fa000c9ed0002268c03e8a610202027451c86c302a328145e0894c813b35b4502407d8002268c3a789ec8003189400040218c72368a000cae5013a25340a88655004210440008773011e01f452080df057a0b942f187df0e5624b4448851313da298455e80e101f62ecc2938cb709b216742cb407d92d22b9404e894d02a2195400083ef0eaa01f453c889f0eee1de433885690e56224c36984b514362af44f6407d813a25345728021083a274419b8425137225a40a8834300020fbc55283610412034403e839d09622984129870282a325a40108ae5147200041f784110d0a0d0c55a804b14f2227c3bb84d70ea60c2c520409d80120272089c5e1091d00864b48009068605441bb8b1d047e1894010404b87de1a14025402180122d2411d834300020fbc00489e7147a0b7c1c98a4105ce29e45d083610412044c4868aad00410b9e3aa8009113e22b4173829287270d0c00082bd10ee28e42ea868504362ad44098a8f159e17ba11fc151163a08ec1a1800112d20fbc00489e7129a30fc5d88bc3047e203453c8a3d15be227c1498a4114460af6026808f10d50a4e1f780090eaa30443c78dc318be20642a784cf107d05460b5882b12d200040a889d10686206c5388ba111360fbc22e82bd05261df20a8c15113720d0c000896907de206c5388ab7129a2e841048ab314720d8455c8a3d0caa0e4c03ec0d1121a035c49583f70caa1cac6098c61074e12e42bf807c874f3a1472e85910a450e4e19b839d05120a4403188f108f638f417d89b4852715a4000896907de0d0c5598a3906c20344149430b85ca037c3cf42938e562d9c5304151800225a41f78343103629c45d0889b10461d6c0a883a884e7023c392423d81fa19820e4c3d914ed0006000898681eb2b6c06dc1d111e501ae34c862880d3037c3ce401f85be082a000ca3f01ea0eb4000896913a200245a485110afa1d943948a3d0f061dfc69183f90ce228e44dc821b1be2204c5478acf1b7617d2000c9ed075a25a407a89d1147e1ca446d89e7142a04441c9894d00020e6411e8a3d00d2203440a8821003e09cc1498411087210b421a8921148226e44da80990ebe0d141ea8acb07560ea414b8405052a0a644958473026e04ec06d83c515da1fac26481c91d0a3524035876316850a4e1cc853914c109ce1a98355071e298211ec393093901a63948bb7075e26e41a083f9085a0ed430d86670e0100061d68969147e03d41c9894d13460d0c1d78a3f01ea0eb41c9894d093a28f4000869f1a91000651e8009101a05ac51f80f513a2369424189b908460eb44b483d510260e9c3e088210686084446d89e7142a13741dc8173084a1d7c11e878507560a4c14c80c1032e) (ReplayFast.packedGroup 6 0xe6c002806305061cfc30f4005867e078c04686c90c5604741048749009e0e9c12a8269073604443d58aaf16360e44208843900be123c00782230672001435b86d70976198c334808102660344073807f0f4a13d41e8869b0bde2fec370c541141917be33c86e11102220c56f8007113617bc5d386ff0f1e37e234dc989148e26ec4b58c2f0fc90206134872902be02043bf448f84aa0e6c3d58b1b155e10e4134839101f20cfc0468749009e123c01c81e3073604ca247c4c3091e1b5c34d47ab867e078c1cd87230f56040409480390f891eae1a983550e420cfc0f1808d0e92013c12a826907361a6c3d58439070e1b5c094803909851eae3eb833f8736187c490870f0e460d541a986d51436040419f8133007217de41484618a8221ea1e8c749009e239219fc1190a4d091e1cd8287078a018c568413d8a46134472c84a1011602c4395813302562af45b38399021d00764728e551a1e244c09e89a9003a29442ac87290a1e364c3a68deb02022d345ed85351b463a8c2d087c318fd04f62fb833f07c2104c09e8117122504f600e8a511caa1564394813d16ce239209ec5f7068a0cfc20984ed12a6239c6d1862b07c2002406880e713da2fcc49881ef101a29e40b5882f06ea0f4422e846104760b6c04383010fea32fc1238225027917de00e8a511caa26fc3b386c3003a29443b38e550ab21ca43d58a451a2e14445058521169a17dc52585411b4628cc31c8a4c8f5700242f48d28867f293c00e8a511caa1f0c4b886c2803b395400e40d38a1e1eaa00ec4e500122d04527872b14160cfc37d8abd003a178450c89a901a615046d189bf146618e46388a4b14992866505839b06a6093458d8a14867f293c50584550012160c2bb8d1b143226a41cd88cb067e19a43ff4a198bbe1cac06989bf0ede368c3158639125a292c52688e481a727cc4738b230c72034a50ac5411465284e0f281d3012d2846289848c88130ae42044a0582f607aa4ffc735167921d611d862b0d6e1834170887493f318e450549ed81c231224f4c50111e1279e2c380e7157a17340d5818693bf1d9c1b1c55906c527462ac8abc93970c8c4da49c3811e0aec49688e3098100d60c380350311215604786008b3f19742cf47b583ce11ea35dc75518221e3c1bb86bb03361ed442a49b98d0a26e21d3c39704aa0e9a418c8310951225e34e872c875b0a9c1fa86950e56177c1d682cd0c0e0cbc44b49bd92da2bc24dcc21b16e121d604781948f7b00245f846538c2a025a1b6c0090f7a1d4219fc26904aa1b3c3ff82bb10ea0db4720851305e21f4c18e8653067d00b616f82550c9d00ae016802b06cd1b0e39485590efd047636180f90239077e0ef80968cbf23c41e046218b4601a211fc23f012d125e24b88768b7b07542d480008aa70d2c3af862107561fd42a9884b094d12ce209873506961d6c415882d1042226c1d485bd0ef22c1c591865f099e18bc25945bd87be36a20b0c73506961d6c1e984130ea202943f8881b02d62294411882b0ef20ea41d5845f099e154432f85bd02c215d24d1c3eb179526763978c1093332444379498783aa07a404b4981883a045a4b4c21b154925362808000928f023428249358e8a16343d0492b8fa61bd22f9c809102629e4547889f174a17ca486c3f10ae22b52483c3f5147611d40f488f08fff09a43ff48db899e1974259409d8ee2052c04e48d98af216243ed48d3811e0dec6098b7f0d1a1dbc337866d107e07e450d42c1858237fa11ec08b0479210642085010a1e0e8c395804d05c2173455e8d930b4216a442f8e5d012e095c3274841809a171c02488ac8d1307a40ea86888a7721042a4854702223694543853b13e119de3958c131d3514ee63d8a0b16c618ac047872b0222098c4bf86770ad2161c19280d707e2317c45288170a760d9c4b18209155519de4bf82e10a1e282c4ee8b630c561cac2f48525169a364c06886771cba196c609864f041207dc11889e3057219b419289b31b2a1f942b9856d096519de068897f13ba15342d08943018603b4414815d1ce226cc1ec87fd14f2227c40c86770ce2258c1138628915b160c2bb8e5a9083044467f8a8680930dec024406985ca01a241cc7450ed2266224cc499107221023dbc62b0c762c323d8c5830aee33aa0b2c7b10f6d034e0698164822b034c08a47f181a61fc2020c0d30081029606980a4860f034c183486581a621920dcc0d30371191e06986468cef034c33b460981a61822448c0d314dd1c7e069871e90ff034c60647b381a61eca43cc0d31b5d0c66069831884fb034c13e414181a60502023c0d3008d21de0698aec8967034c259457581a615d23dac0d30f69008e0698022908f034c42347bb81a61eea3e5c0d30f95021e06980869083034c42047b781a61eda439c0d31b79212627d85c6907f003400b823090231f2412a8bd109511ffe12a8742867b024c19e47eb8bca1d423edccd10032006c00888d88f871f0c2a287270ab2332a3e1c7630eca397438d87270a4e1d8c3b287270fd61f6c3e1801a8fd71d8c3b287270f8600623edc7190ec61d9472e87db119a00e441447db8ec61d9435287048c8313ec32047d5803639e23e1c58f199503d607a8aca8acb11dc23e843712a1157e2ae855e8ac7158c2b287248f571d142c685308f2b0cd455882908f07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244411a41fd83fa0de23c2c5710382353218bc3f5062d1d261ce8749136a10ec191847485e7306c15782f303291d5e20183788e9311dc23e843d053d1b562878a1c8c272fb4309446381ae118a0e2c6c30ec61d943ed824a837706ec0e287ca8d9325544a588f516d624620efc1cf03bd19f650985c68bef14fc4e744e38cfa1412097c12d1cd204ba24bc5f7092e10144e444978bee272436481e106c6249c24b871b0ec61d9407580e309c63622364c49701ce1b062a389048beb18f42fa46b98ec62b221c2c0e70e52164c1c281db13a206ac6378d2c8bef17dc202854911fe2dac2a089ce8d37094c14344698e9a11a224bc7290b26125c02a8def16ad17de2a285f68beb086c2fa45f78bee23543e189d30c86181e6d189788bef1ca40f0836313be279c38d87630eca138c2a4827089c7164c02a872917ee240c27185cf01c606ac0c445518ede161c0f080eb030e06347418145006e025c45f8e8e80a3272c02844b38a1e0b840bc41418ea22c1c3158854818310643cc40a58e6a104c1a5882b02d60ddc416889b10421d6c1e980a507561ddc3bc8197018212cc2a884cf0281056e006815a8bdf0e0c3d3437986f2258a29cc5e106ae1c92285c08f0c0a181c02686b089c314442d0894315ae27f2226c70f1ae904f609e85c686f311341bc854112ce143c2a488f70c56193432486430c7224dc4b7896b05c21cac1d18b67157a215c11287df049e12d4261c6e9197d0de62a089670a8a160c2bb8ccf06f225cc5b1862b0c9a19243218639126e25bc4b582e1011e0dec32786770d1a12ae13a86ee889b113463683798a82259c2a2844d12b61cd42c687451586014c1bc896512dd0de63a2858d1a6a037c3a98bab199d0d361a68378892f1f0c6e4448f8f8609ca234c3531bed11364b189591782113222dc58716cd0c2e3b6830a889b24dc22688f7015a15044b1444d8a92258a220c269086d10fe2c989e284e71c9c1394437812213821eac1e10b0e364c0c784d10b8d0f463ab86b915a50f162be876508b50ebe2be8b8687172f0c47c438583b6161c2e64381930e11ea1b2cb4d1b82149219fc47b08ea078420642eb834e159a159c6a50d260062141c62b0c7621ac650417f83ca018c05c813306ca05fc2e3424d825202b20d4c53f015904de09d813710ed04a62a0897e815b0e6c094874d02022cac05681a9178e383c24641a982520e6c1598b1b00a60952056c12907360acc58d8255050602b4091824d10ce00e40d4829085670934094810107360e1451587e6850709340948101073604c470680630fce2c6c128828304a909ee126812902020e6c13d87e71636094412a82810507025c0d8805318f90a0603181e5026109ee094824d0e9a04041cd8e0d145607941c28806849b04a4080839b0a721b543918053178d091e16f81a98e622c12094c985035228bc25481290f9106a66b68a028253002c6d14127857e282a067c3e307c20f944928963141a164c47740a780162a6a02fc0611c55002e1cd862b0c6a18e43178a0b140e002c02f80a710522fbc3e980fd01d204ba053c6390c5e281c07c862b0c6a282c02f839b01c204ba02fc00b000a27241cd806100c620a41aa80f912fe2f84507805f041208ac13b896307160f8420880e1160204d40d48097087e26cc1a2875f075632645a7405f80c2002c41480f906aa018c1cd80e11602017c5f583810e26053c33b405f80c60e6c02f81a90512094404b405f81f20d541cd87d304f639040d4871501c2033a005c39b06a609341128c9715de0bac3e9832d01fa39041c587070882304c1594005800a017c08d800b024e089414180a70e2a1c1c1a441278016001402f810101f200c42fb405b875e1ed42da8555124214042e3400580b6049c360800b0736001401c812901fa0a7c04b828f07121f5a093c00b073607dc09f829f010310dc55d4005848e001422685f680b7020419f8281000a014c6f582470a82002c002887b146e0894093805a85030cfc123800500a637ac040800b0a8221ec4c28223044a259c5178215146a290c2a28280875f079c3da894d12410a060f3800b050200141cd8223044a016c3da89210a020d9664585c6867f0204005839b0072151413cc1e702650206005824704f220a4116808084f3002c1128081810225fa123c0f901c204a2040c00500a637ac501800b140e016c0938a0f048e1c1c38a871106920824068803901c2039c41489250446258c10a8a0d095626cc0408813151e2004338853f0d85091e002805b024e283c50385d700a637ac50189dd119e002c13c862b04120e6c6e589b3068a1d7c1d78247105207bc1118bbd12c61044490821507aa02645068a43124a0e4c0688b1f06ca20344108e130f0a37d4432850b05320a5409b8496848f002c13c839b000a016c0938a0f140e00e41148963042a283439480f5048e0e34490846b1879091e0058723069104a61cd8b15136a04a2040c3451501017e005839b04ee018c490838a80170e6c02f8081001604c208ec98d0caa2622005c00b00be0e6c031827b15a1020600582510101002e02f800b0736091c14f84691575020607e83890fae025a02fc9cb0789013e074888e807700ec4c54005873609543a48005050e0184031861f12420d541a986d5098620a426084b70202150474340058e92) (ReplayFast.packedGroup 6 0x1a441bc445b8d460de2200c6a106f10ff6353837887f70ff41bc422984520de2111c22306f108be117837886570cac1bc432d865a0de2197c32f06f10f5e200837884870fec1bc41638e8a1c0202cc0591a410076272898d0346058c00e89d7073a090c52883d70eda10cc72a82e50ca21eaa121c01d04850f5e529801d13ae00144d483431b46116c49883f10e922064452881706be0824751872b1b4618ac0d18163011e24b41eb86048e93368c31581a302c619c4751808f0e5624b436983d79416292c6138541149a28ca121c9d700a2058a0d1c9f912c5058e72a8163135225ac50580050a92244a0b1c98d12d60f5c068845b1262035c48981e7073a09e4030874914a2282c3c18393137e098c4f988e71896103415c832908f6247452981a3015215b40b1857304851d260f3855902790f5e4df845b12620f5c1a5896b06c2203468789130e92294c50587350daa28523a4c74915d21eea3a4c74903ce0ca414f840d0b4e15642e647f98bce323a03bc0eb00ee1fe222dc45b09c925ae4c6801d13ad259e07780ff0c4e0a7c680445b81ce259c522872b141615142a0845b1465259e2f48a5892c7368c4c6495b800230cc2e6486590ca0de20e8c39d012607444d342a185420de24acc50f1b262af45a6848880a3014456c419d833a2a4a49bca9913490b2e1658378924b02b44a58bd51279210e4ca80ad127d1d763ae884289af135c1bc4921900e23e248ccc29131923de09880c30265135e2c384d6913b284c424431b810e0c6a319c5831a4d100e11d820a866305ac4108adf0c650ade355840306620adc671487b94220d5439248779bca336243ac9e1046d21ae6f28af49047248423a481d881623fa3c3c5a10b9908de11b88f88a2b168428a81050ace17340ea81528d3b13f42e34237801208dc4898a550ea10ebe39483ae846f1e1c48b840b11fe156447c8237103a0fe447e8ce306f223d45db8813151e37ec487821b13e21ca46c9869d031e124426d898708e213ec584841f0de508de3c38917081623fc2ac88f919c60de46fd890f0436207420283cb066e241432189f10a1e1ca42928b4d1bbe1a742418c010bae261c23782370d3520762ac80550d3e33341b147878f0e1e263b086c28f0f1a7c34c868f078a09c21e9c34b08260f4c3ad80a508be273405081150752064416c8890822b1cd44128821103a226408a46e99bca1d42199c33306f101a62c680688d771a3c34f87da8d3b171c27d818f13e1102e20588f91b4618e4482466b8a1e12a230dc69d06f1162e2ac8786893b1cc43c442bd849a25d2133c655153d090e1ec84250eaa0d0c39a83ab0c3615044128823103a22ac3c786bb11b5089e3b186630cd61e0438783c0829f34646b88243011e08ec315886b093a0af4296864d04ce12a4507820b02ea14fc35b841f06f61c1c38a871109d627244c3897f0af60de4198869d0dee21543698ec10a02089c72e8097105215dc2d2814f0acd15ee3aa8735154a2b741a183ef15aa15a42e644eb8eaa1cd420e8876893b090c15e852d0c9a18ac11d8d71141a12a4105837b0ff510ae2bd858a857b192c326862b048608ec68c8a0b057a280c1b5c2e111390af611d82430c9a191432582bd141e1cd41b5887b14050dae1b583f58c9a280a1b5c2430c96193411d8a0b011e23dc133862b05c205d40ca89c9120a107c4da836b101a25fc1a18d37154a2c9c1af89b306f203441e583f10d3a24941da891886d7193447b8243047624143258a0b0c56023c1708195083e26d40ba88750c8a0af450787550e6a099c56f849d0f1e1e344d9841108560dac2cc8c5112fe277439a86e907960fd41af837914f2227c27546e9926e1ba423c493793ba023c39a891914f2227c2758a1706f113ae3aa83ef1b862b5440c854f0b72133c2754919954a0d7c1bc83f1124a05c4760848a91ef090c32688f705c2280a47bc23b0486191432582bd0a761934325862b1a32282c44ec64f141a1fee6fd889d0c4509f60c48d37015215ac13e43dd8eaa0d2c21283dd02e61fec1d541898686243201ac3f50ee207842bd814b031200d403889bc8adf1a2437b85cf0b4a23ca13eca79113e2034410816b06861d5421283d917ca07240b9856f04f9137633f84dc91df193c1bd82e111cb12a410540c7818e03b2470c22706f1235600d80110032122a440c67f07de398c55247c78f8e34da43dc755083a21d443bc78f10e322bc132897e857b193450382bd141521963e18b10845708ac1bc48578dea02ac120c50516420234058813f827e09022c5c8570b12162a42bcd270b0a21c2371c67f0dc51eee1ce87b48f570e043d587a0887f1ca421f471f8252215a323cd9b061e0fa46e1871f0f7636a432388e1108d18261f4845f08ca106c3044857930a215c4bc83e90e6a1d44315880711f221942cc8b5b131a143c4bf85450c72190c326858d0b42262449c8991011e0e8c20e899d0cee07b411280e1110921964c2875110ee2d6c432898c90ef0b8431c897e90cb201c47c87510c562614628897f0a8a18e4321864d131224e428783a3110a12d43ef86e7083e284c00048578e6a1d44395881199ea2622403c54912fd20066358378851b204412a828c8feb0cc41bc47e58b1e30123e2c3f506f11eae2d3829e8f4b15c46c54799811607440d78660846b)) (q (ReplayFast.packedGroup 6 0x42155c01301ca090c03a8183077a0b0c38e8721055619ba161c3510486039403a80670026060c02e8031077a0b441db82c505850b4e004873b12e90b0e23c859a80bb090c03a80e5002606340c1855b077a019c168823506a21c5c1a0872105a60b2c161867109be0c0400886af0d2a198c02e82ed077614f42c38dc70cb213dc0ca8da512a90eee046871707762d8c2fb405d80ea0394121801303060ef4161806705a20d4404b805d0b370e7c09944f787ca15a43be88a51142205c422835f09ae13dc52d453d80ea090c00980e503060ef4169818d0ab6137c00886950d5e0d4416182cb060219c41db89d3134a291c35e88c918d20322168c31d04520b2a0bec545140d004e00980e502fa03142c8857f00210aae17882d083b725d438f898e8397090c150823482fb004c07287230e1e3252009c1d70b3a076c0e58717002605f4155859b05f20bb429e863e8da3002468a463f8976141437a453d8c5631d429e459b8e3a1c5c39081950c56282429ecb6301910aae493817d0b3a0aac38e8721002619bc38b859b04a61d0c22b824300ea14f22cdc1d9124e1c8c1d183510b3618fa35ec9d307ca291a2cdc7350d7a166c4a746bd993e2cd4446463f92ea26a44d586bd134a11cc49d417d8b3a075c38b817d0bef032448f86d08a7b08a44de417d898a072c0ed878b0b661674155871d0e42004c33781d9036a0d4438b80531586249c33884c502fa194413785f7095e24dc29f8d9d146905f629e853f165228ca009c59d05560bf431f817d002518fe387872306ae278a27bc63f09ed255e07c812e8b7714942b485870ef216ec55048ad91e61ed242fc5771a05191e1f5881b02d6226c415830308be268c0db86468c43188406447d991ee1f62420c1db06491b3e03188f71cc1077e2e581df17711716030848a89af2514554899a8957299c192436d8ad215c44d8852285df0c9450889e283bf161c0b8824309ae278c50880eb00ea273429181df007a0bba160c6970bcd09ee1eb832481930324543412587c21b3a091c64d1645032606482c112ad032613180c913222f7413d84ab03a6284c3e9836d14921954507872b024a01840918841044a2c8c50886390a4e107c2fe86ee824b2f744c884ab04f60db45248a1303a61f4c507872b0caa22b4092822d1646217c31c8abd083e171437a412583a61f4c32a8841024a0a42456c225165912ae2558a0e9083195450a872b11ba22b45818e5a89572f744c880090ea218ac32186390a82292451b872b10820b84456864f0d1a23741bd84aa8193223413d80c91645245e57a888c8d9f0fb424b832484f71b3c48b854704f51b3e13d82c112ae06a44d6466b8f9219ac367427b84f62a1a512c587064909ee1608957135a09ec2a08a0e90cb0d143ad84dc861b101c432406d861a08440364a2383c20c9210bc8c5042e0df2510c39d1271287e1ef8b30943b0f7c53b49bf9a6e0724473c5eb16c5197e10289be859b1f143958d2b05460d5c613865f065e0b3246dc8190eaa1e3c4ce854f11b51aae30d86288a2f1cbc3aa86b7083e1e3c208838084e7145c139469b873a0ca447381e3136a0a8434d80610d55286617e8a1293cf1ca44f34947928e1bc250bc37b15f1066e0cd84f8942b13ec6d0458b8e52162a4fec5770b42063c2e68707130e2b0c02986148833106c20c8343112230e418c49d58d6e100a4a9c4550686352c623806e900314845a684a1097213ec3a98afd0b8d08f630d88010bfe39bc01c808280b7079c11e88f300b5219e09285c6851f219c379413f827e0a3a446c01d12a5179e00d888c854b179c152866e91bb1954609488d8032004446e888c86f3284471942ef85ea0bbc16542f38ec6275215bc2b706f1099e1338378806b00d41bc4235846a0de202fc05f06f10ae615c82f293f30ae46c8433f85720cfa0bfc2b902fd142e15c850a912f225c1bc499993320de23d6c7ad06f1241e4838378875b0eb41bc49ef9d820de24f6cd4306f1279e57f8378867b0ae419e44c989920de2476c8ed06f1277e710837885870b0c1bc431d863a0de22b2c56506f105460a88378876b0ed41bc47d585721f5241fc2b9107d0d3e1a783788d971b2c1bc47398e720de231bc63706f1275671183788cdb19b41bc472d8e5a0de200ac01506f1273665183789397287c1bc4317862e0de24dfc2b91ba91fe63fc8378937b2a5c1bc497d9a3a0de24b9c9ef06f1202e40583788b6f16dc1bc46198c320de24b8cd4506f113a615c84e892df32141bc496393aa0de23dfc7bf06f11cf639e837890b321641bc495f8572257a301c60306f11b6636c837882e305c41bc495196ea0de2228c45106f121464288378926325f41bc492f8572339a488c2b918b9239e65983788f5725441bc474999c60de2380c92f06f11ace48883788d63303c1bc46af94d20de2355cb1906f101c6038837886430c841bc431f863e0de203fc2b900fd0a9e1538378854b0a941bc46a985721ac2164c2c906f10b1616283788d2f1a5c1bc46958d2a0de2353c2b90d651a8e15c86ae80eb01d41bc42a385460de2203c40706f10ca6194837884630ae411842af85720aba169c2d306f10b3e167837885a30b441bc407980f20de2350c6a906f11a463558378856b0ae415a42cd859a0de216ac2d506f1103615c840c8ca3) (ReplayFast.packedGroup 6 0x2f144f684b6801f233c2a382b5140e277408889210372160c25c8017001e0d4c1518171064a03b40aa83170a460f244b7841104122d121c4c7550e5e34141a28adf183d0ad639582b4870f281c482850f0e9a277446784b90aee16842b389fd031e14d408281a71392185449087d30372025c4a88501094213042e7852318021ce21c2c9c706431e2c29d8b63128a2ff40168ea2862f24142a38be71ab215a42bb85870e0a0e1419241a382c6032438887090a1e152408889f5062e014c0d18d9719820c945f385270f86309c2b48a0d1366131c44c8a1e862f058c06487110e121c6428785490a8e04440868d9715c22b0c6608be70a4e16843e18c271cba15a42c38a0d136619a4192838906410bde3fe84c71019068e08885470b0e248428787090a421c440298ac30b420f5472e86650cd2368c31586350bca2be40d142b58b062d62086c7090a1e151c08685830a42126c26885470b06171c2a48a0702c603243978b050d122bd4505410d82c6032439787090a1e15242a38111056a2f9c0c780d118e21f0c4d98a0d021a0c940f089e30b9a24842d087050ffa368c334880d0c561b5430e899a821b0ad402982e10a1e15242a3811105ee1c142d08535016a17242e68507130e107c18b87190e12063c086804d04b6065218bc5470b4217344c382e10a1e14d40ae816301921524088856712420d9456b83f10e5614542158a07166e0c5a17bc15d02c6032415a80530a921cbc088809108560e1c17b88190ce2031c3958a0715ea2cdc505837b0e5a14ec4a240c78a1e2d9c5a680c714990e1e088854900a60e1c2b9856d0cb605743aa850f13ba1cbc384876f13662874490836517da250c4068da30b322b7c3c686dd05d110ae2a481630a762514452881702220bdc4908bed01ae26cc54583a713350ad60b180c90e5e15242a381110ad215642c38a0d064a1d5415a85990b5217041c38899114a2b7c40b87910a7610444a2829f05ee11ec1cb89f51b3224821c3c2f718bd0ad602985490a8e15dc38280910b0e0c942ac8a0d0ad20b842878163019214d415a8321070e10bc1c489b2870f0b8428785350a8e261c1c3800087130b843978a1f11321b544cd8b63071218ac0ca432182c603242a48a0d0a8e044421582f718be229440b832106821c3c2388920898f10943124471834a0d82190c54902c6032408882f718be14ec4a288a5102e0b842878321138e282c4908337005a0b7c3098ad71ce61bba215c549141a04441c243878a92151c08881ad012e1404505810906420e163b789b3143e229440b8bed124104260d6838701960422190c2e10a1e152408889c712420bfe6bb8a0685ef0fc449042b58aee1c1402986690cc60bdc1bd8a0b0e5e2bd4503872b138e050436980cb0d59058e2a4854719f61634069805302c60ad4162c5770b061c1215ac0b50b9a24744c383a50f45058e3b4838302c5071615089870029069606880d7144a2d9a0d0c549136505ee6bb89208243107c37741198242107c12d82b505fd011e0238750816700c42bc8dfb0789011e315862f0ccd00c601880c9008e1aec2ac81c50d86015427d811902f602cc0d085c917ce069450241a182f6046401880c9008e1aec36187670ab20154162838514261024190417b8062032402386bb0ab221240e241198062032402386bb0ab20154361871b038a301c27d872902f61bdc37982f7083e227408c89f0821b06846b48b67021910a63ef88e307770b84254417b82f60b162ac8dfa82f700c4064804700a60b143ed88d90d3e301c02a87290d861c6c400811996ce2b84424817b02320d92162c4bb0d1e0712072ca13134d011e02380e505890ede68c894e8767191463342c58ab237ec155cd19128a190c4a740e5808e15646fd8bfd066e011c315859501ca1bdc27d815080ef01dc43e4047808e1a3c3b186c2852b1b1c656405983ce314a023c047046e079c2ac884902a1011e02382ab0a92156402a846f10921c12023c2c5055600c4064872f02a2162427d874b1c96301c6fd874907660f2c1fc8325076e08dc49089110c262034409886f15be1f0402c85430a9221242e48a07130e11ac2388599118a1bcc3af86b7083e0bec2ea87970bae0e344608429008d04de1d48df5052a04da1dbc5890c810b16155803102a213ec1628939066e1bdc37982df0c160bb449043b38e1e1c743bf42ed94421ed2162c1510b120aac3a583cb09f60b142c4884903ce361411b42c58e9237ec01883370dee1bcc16f860b0f7608dc2a489f1140e1ca428785d70436377a155c69f02a3156439484c681cb1a7c36d8cdd00ef190c38240318ec21b0c34f803100ee16342d18e870a821c1203bc7610e0500c6347878880270d641ab801309121c8c38780e70a4d004e0188013058900c6018870f0b0a246a018c03101ca1c3c391835700ee15140a8897e80bb057421540379a5e2232009c3570e461c3c03b801301ca0aac2c988bf006e0172155c35108aa00c415581da82a3054450642c589e200c424b82ab81ca0aac4d742c3978624ea155c54502a31c8c1a0844d074615a41898a0680ef161c4f1405d831a0ecc0c240318486039403a80670556025c02e8031002606340c1855b077a0b4411a83510b0e01dc0998503073e054405c42ab848601d40728013031a060c2ad82ab00ee))) (q (q (ReplayFast.packedGroup 6 0x36dc3f3855f0f320e3c0ab8960802f25fc5b1802f002e2514007890506860fbc01888a5102e0d7c1068209151600a4068889902d630ec5038b630c560024395803b09b2019c50580470281019e26c872b073a0cdc609829105121c1465c85770a22155408f853f1286280a023c0d10ee6003c48289dd119e282c35482bf098a177c331892d008e20a405d80dd0f72057442785970a96079c2968cb911c9011e127883111c500ee3958b5d0a461bec55e86b516ce2c0c3008e5d095219dc331812711c500c60078905073a30ec50383ef16c618ac62f88190ad219c433f8a0b066e2fbc3958abd049220a200bc97f068630ec50383ef0c561d54007890504c635c431d864b029e30fc108880d14f22b540b58adf113e15a41dc87bd1032370c4d986710d0e023c4bf800913ba1cac37d8abd10aa1b4c4698c711052126c3ea83570a9a293400b82e8805f25fc5b1862b001e2414017803114f2227c62f88190ad219c4023803b1a3218ec39586fb157a21544708828808f079c0ec84aa8077003c4828945073a2d8c0188a79113e203456f882102d600ec533853f064a280c1eb89671b6d00ee4a28329073a0d0c0048035120e26ca01ac42502e60ee40cc82e30bc6174c297860d0aa500c61a1835f04122a2c068862b13ba233c01889b3015215a45ae80350662226201ac819137e19c41b88a0680630d0c1af8209151600a44ee88cf006207bc0b8832501aa00d42f482cd0442186c6b8403586d2281c063863709ad00c63e2890506d20d0c1af8209006a2a2c0688829006207641da4031920a0da41a1835f041200d4414835914221f1454580d10c5600c401d8a07018e135c34d839d0f2a23c201dc72b0c06149438285770ab614fc4b08a02806b18ac01a872b0746127c3f940358c56281c75184d7066e0e7402f4031875a031c3368ea2805f25fc1e583f107b20c944d981d902e2039c1da8829178a01d40338d9f00220a9c4e582d1046a1a5475140178a5e280a007c1110a8e27c4287800f002e283401785690aee161c3828325006227240b180c91242035c1f88d9518be26cc452876f102e230c1b0899b06821d341c240318a8e00bc2c38325001e15dc3828569002e283408889f1006a281c01880c901862482018c547022227c400b8a0d005e15a400785770e0a161c19280350062011c4cd403587d6143c08880350192317c01888a513362a243a68bcf13660d4421040358e56143c3a2858d01a609143b4883900a604242f7403187d6107462f8a9d134500be0888921002e283401880c9022200bc4fa800f13e2143c2a3803b139200d407689b309c21c140348053018e1cac5b38d971b4618ac31a85e514161a3446e8af904ce082435b86c7130e15ea063cbfd16c501a60078547005e04444f88017141a27d401880c90076272401a80ed1366138438281a30686143c17080c700d205c41ab8c3b138e281a076c3430e6a143c17b86d5034a307c3958a06818f02442a3800f002e2834088802f13ea00c4064803b139200d44f881a3064a031c215872b1b462064503862b0c8a3a8c3388a17128901a64f183f70e561544250882901c6148a01ac3cb07e20f641f783251366078401a8171139a2164414403b87ca2602018c111005e27d400b8a0d001e27c4287854702c61d142c680d3048a27240298ad716de1c143b485ef082224841f28116805f003c08889f10a1e151c01780310192034c2c0805307fe01a4395892105fe282a018c1111242005c506878b005e04444f8850f0a8e00c4503872b0bc211a429081a5184e26cc3fe8da314f218ac44f81c90a7619c45c289448063005c506878b005e0d4c08889f10e9a003c28785470bd2063c384803b1586014c12c853b1aee2d8c1c28945141618ac1c38704805f04444f8874d002e283400780310e562484503802f0e0a030c19080c8818704444f885470e9e35dc505402f806200bc291872b001e1284019803d092204444908a070e1227c43a6850f0a8e16842b389431586069c0298009002e283408889f10a8e2bd4505806901920ab4359853b16c6251431586bf051500be088892100121cac503870913e21d3400b8a0d0a1e151c01d8943020a2b0c083882900a600e40178af5141601a4064853b16c6251431586bf0fa60a2a023c74d064100ee088872b13e21d3400b8a0d001e151c2c685a101920c843824031822227c43a6800f0a1e151c0c78b67169a14844f1803b105224841b28325020a2b842c685a100a603243828c7f088204344d981bd1391005e2a3811113e2003c2ac8729031e005c3e1850f169a2d9c01888b90186250c2d082b30d8500c62ac872916ce044424140178f861ca408889f10a1e151c21f830d1242125c092846913ea260408b80c9082224d2007c0171392003c08889f10a1e151c15a8a07124235dc3a98a0a802f04444f8854702c6032428782b50b061cbc5038af5141613ec2de85c711e6011c4c3400f8a8e04444f8858d01921cbc28782b50972003c50680311a51003e08889210a8e04444f8858d01921d5439785a90b32143c15a8a070b06277446783e51aee06e44c0838914161acc22d899b136613ec0078017160a1bc435b878d1156226c47384be802f06e422d87550e5e005c3c686b7160a1bc200bc3e5097222bc4558817113621fc1b3832501a2) (ReplayFast.packedGroup 6 0x1d603a832481d703ac192418183020c920eec1dd0649075e0eb832483b3076419243f58b260c921f2c3f706490f8e202832481c7038c192407980f20c921f0c5910649052e0a58324828b0514192414982920c920a3c14706490f6e3c5844e87b31e2c22943d78f1616ca044c78b01110f563c586d687a31e2c2da40c98f4e03221e6c79d01910ed63d080c8875b1e7c06443a58f4603221c4c5a701910e0e1c180c8870f16bc0644385888a03221bbc44701910dd621e80c886e310ec064436b889203221b2c5ad01910d761d280c8868f10cc064433188720322195c6cd01910c8636280c881bf037c06443178f360322186c44301910b9617280c886171dac06442ff8ed2032217bc74501910b9e3a380c885c71db406442db800610745518b4a826f0f6c09b42d186a629ea166c73b0da9039e1aa80e685830fac3c242b78ce60f42159c0030be5049e0068126847b1cac11e41df92be077a146c17105190aa602688d2854f0fbc15442938a26258a01dc7c3007501b61f6806c8507120424c42758cf617d2139c7550f1d099e1f789b884cb1c9c41942498e5225f2122c771118d090e39487e4846b12ec15b422186ae23b2005c00b0bc900be141802e8423000c239420d8e5631c20fec003101100c62f4803083e3186c1334081873202020f7c72913a100b6134802c83971a3c28e41bd84ea0b9a0d0c7150e0e16ac6b141838686003c0018009041a267c415882d02d629c41bb85f1151505c605687c90a5a12a2093c0e112ad041e2d180c881731d3408385a90a69015e536831115c5004e00980b908020ff45274013802615f4004812707fa100402b4127881603243948b3a80271ca400985e70d22163c3bf40b98a8e1b0a009c0b900260c9409380c9081606f40d041278d2e1b0c0938e550d8a151c22a8da30c562c5c3db844b121e099c47a41278a8e29546d140b98e520fec04e85e70d2e07f204ec7290b1e1eb2009c72913be1cf4160400380060f8c093832480070f8c19283e507c20f2c22a85cb02e2000c1ae801303de027405c81831d3e18620c1c171028e0514447809700ea0a8416840b982e20d7403880630d62075c19581830172052c2698d26813b12b41f2809d1786294204ec1ef000611542e583e3064a0f941f083cb1d3e004c0b8835d013a1ac430c8d27028a01e40e5809683df11542e583e3064a000c00983e507c205c41e5800909761314153897110b20514447807505a212b411a8b50800711541f28ead000507b639584bb0829011602685df06f60652021c043008a1ef446041bb97520dd416d81ba83c30afc4b541c984860c920c9c96512d505961b3834706bd017e19682df00bd030607780d1158d02f63aa872f083a00a445288af097e1de43c7899d099e236c32e854f017a16e43238574817b1d54397841d0f1e0d0c58e80c10c1a0a4a014c41d1512205c40f8b8b08be2a2c4048627163a028405e802903260b6c0f88164837310743aa872f17162324454882a834f00243ad83451a11003e2a4800e834b1f443bb41a380121d544448c1e831b163406441738012058e36d8d2882af1d6c415889908be11743bc81c9060e15ac4394151949e26220a7c989140e15145278059866e01620a0c71d17b104ae5918ca106d226241a184ed164610442098dab0c760c2c4dd41278796049449383cd12b9047e27186ec822f14442bb8524821b330c0954109831a0c92082c67f07de2e22076c57d1bf5039e2af810481ab1cac369841f06f6261c72e85770ade140404b85a50b99034e173894704b9012625e866e805f18ac326863b1a3200bc6b88a0d0186188c34c87fb09360dec2718048819f151c48a40319a2e2e74528402f8062193401789c880d31aac31483ef1581017607d812e805f032429d802f120900f63468704806319343228a070c9611544b5803d00d200c431d82690a5a193431584a9141a1fbc3fd405b80ba0c92018c0c90eaa18ec047806904d200f4296872f0c9a18ac3958d710952016c06c81690fde1adc20a87050a22031c4d984170f1e14ec0f6840b01d200c2063c351196101a6326899b007a14fc03480c38c9a35c4035c0b3141901a6064806b0c961914326845512d6107439789dd00b625fc1a1826509da2294034406b883a1934438406991b6317a01ec6450c9a281c325845512d618ec01e804707ea192c326862b0a1e1cac04782e10192098c03480c3141a0dac311869900d6126c24982e704ba10c44a340c38e5610743aa86f900b60c942a3840b01ce07b42dd899c80d31cac04782e10192098c0598a0d00b613ac35b853b032a152c426883500d222d4338859f10aa0b5c12e4069883a1aac4bf82090fda202201ec64d007a280a033c57f064900f631d82690c8a193431580670ee6281c39387c31ae20dac311806b03ee00f450d898b04e5019e322864d140e032431d864d0c5635c4506806712fe1cac0478263062a26cc1a888d3149a10543b8870480cf023c02d872b0192186c35588e112fe1b4c4f782091316293461389b3068a2b5429d856912b2241202dc0cf12fd011e326899a80771b0c352869302a100ce0748399187a04cc30f80330a5500c60708828805f1e2c1318b63002e35c468c863b13360e640178a030a7e016a017c72b0732023c134850f17aa04041d189430996)) (q (ReplayFast.packedGroup 6 0x8a419682d50596240c32883bd0022019c0c543c586b20d5c442404985ca0e0c17f804904650ec604782e510aa1aa41c182ff02d211a42544395931e00146ec8954863b0cec23d42a18c3e0d4c1aa870f07320e3c155420781be0eb20ffc33108f507ce15083c08397018c47841779922042202ac72f00aa33cc52340558e5e015421d408381060a8a02ac1ff02fa07fc22a817712d607cc22a87670e5214fc10380550efe163c2be87db0a8a280c54c850f05c2072c1d8843683e711540ff817712d607cc10d831d03820e54462431d88aa05dc4b5800f103a1ca41fa89b117ce1dfc103c3c50d7507ce001872f08aa100402a83f7038223145008cf7072a151420b834510562774467882115be07ca02ac7290f02015422287630b1e1f6a0ffc72f016634a20d6c547081505fe1f38a8d08ba02cc188888c810717b4084405b8e5e08944aa80c30ea100060f38031066e00141ce847b0002009432a850115f22fbc14388f105fa0f640d6812d0e56147c04185fe8003016c05981e7073a0cdc23d8411000a26ac40d831d0a1e263c31380ef128616ac2d4800080b70c740f3839d066e11ec02d81b1035a143c4a1405b8166291c00289ab0e6a079c1ce833708f6016401880010b56140404b828711e20bf417c82f513821bbc01c834b0ebe0b7c2eb80530f9a14cc3c9850901f614c444787131cda081c02d83250445000645688f303ce02cc01880010dee1bcc0c682fd012e0f64483817f027e07fc0268a4687a300c400086f30aaa0f4418b431d81660aae2408a0c83ff02cc4aa8da5006202cc2c185771a4e0dec04882ab05ca0bfc22783ad063a19bc14a84bd03fe0f1c15742ab8166289415583ed131d0aae05985830aee349c1bd8031055627643f1895505be2be21ddc399010222b2155c72f092e02cc2c185771a4e0dec16f802d13561074137830108ba20b453885d1131d09be01886ee80ef1ed4192803f91e214040bf401f85be007c1dd864e806315dc00d82a701661b6c0188a471a22283201eca7910d21ea200dc577054e137c5b1801b007a1a34155403d8e0a1934681401b89be15dc15386710ad21d543ba8b63007a003c512862b113202cc01f80770c361a34137872b1cba0fcc00d801904e2336c246850b0a4e08245164077866e003c3aa8077102200b423f85410c8628bc48789a5073a12cc20887b488ff005c4cd403f89be15dc15386710ad21d543ba8b63007a2894452803f00ee194401683f3095a27244ee88cf08fe266a256c64313a6237c4f589a508ff00a438f403f854e19c42b4800f103a137c2bb87550eea2d8c01e8a25114a186c346826f02e20fcc00d801919a233ac01f847f0052336a01ecbfd0c7200f2255cdb9127d1266192807f11e2140430b449787661d42095c9a50256274a230c2e706d60eb2225c98706e2112a153c4df054e1a3423085770e090a9e05984df0aee0a9c5068d270cca198c23484818a8228d2234c18d05ee0f32153c4691a322894338856909020fcc153849900a611c424b44998166137c35386630cca19c42b482e5079a063424bc92f145e31144c242a7890211a468c856909060a9c09444838a82281a240c57709be194438284df08c315dc008801b11aa11c400c846088d315dc26f84690ca22354008801b00321c14238846088d302cc26f84690d4d11c60c682f7158511a6331866508d211c4239c73117fa1d42238c44f05ca252c0c683cc88d3198c33287330a821d444a28bfd089d0f1e17383c688971704225898688a70b941d6413f92aa20ec4d5408985fa022409f8063050d0b2602c80b3068e0a1c19285010592185a143c37506e2025a01cc061050e00e4099444f85be0b941e683ad0b5606c44954339887a1884172833888970cac1d2444986160bfc43e444785ce0cc41da443d85ca1c6418582ff067323540b4415f824a0b9412580df075a0dd41a3833111e60dc404b844702be1ca422287810d1e31e20afc12501be0b9412583ad06ea23cc1b88097088e0cc41a383cd01661d5c19c85b10e52143c63c81cb087a057a223c69f09fe1bca19cc12505ca092c06f8443079a15542ae824b16710bae4cd89751ada26920d7c1af05d50486193812084030ce410044458e52361a092c0b3024a13c211ac25b055d049639480b3024a279c3a482f3046a15f421fc5450e090496004844319f204940598445043610fc4a28547120a01440028ca5118a266c406875f0a7e10942598a02888b110c0be80b2888702cc3e187fb0d320134132837b023d11061ce81d908f910fe2a280b2887b0814157443b90221d4221cc72f119510ce4eb80b313b110c606f801e8857143c0c68942881f26c45128524854b0a9420787f8883f26c45b34415902e2342206c06716050f1e18683ac854726c4512852284432a9c461414b83920a8c110814b078d0f5e30883d6881314dc0d783d6863b02441c183cd04660634254423f8412086c4b9831d04a608fa0e7c5cd016a073c04b44078ca22662202c32b07590a3e38487070e160c8433783ad05ea025c280828f0b8d05760ae840887f705742cb41eb82ba07aa192c15d081901fe0ae807e80f7057403d415582ba05520a9c15d02a505660ae8158830b0614192418b83160c920c3c18706490fde2038324839f073c19241cd839a0c92038c0710649) (ReplayFast.packedGroup 6 0x2d406f82df03ca10c426a8651087a09543108cea8297109c1b4800d005e052c0ed84af1aee17441a1801d101a05ac43781b705561cd42158a8505a906de1b4802f0ba220340b5804314f2227c4178813151e086c34283031bda1df43bb89b705661d6426685750c12008c0df81b6829700340178b35003a09ac0c6847103221d4c029814b11a909ae00e832d09522ccc17280b501be0b7c0f284d502d210f438587210c420b9406f82df0fde02ac4994251966a0af2108c01d035f06bc01741f3835600720f5cad30dfe183a0adc4a9014e056a0f2c0df05be1bd20dbc1b70f9506e60f2894c835f1b4457a4145839205140f980968357316c57a4141831a0bdc171846902820ed20bec107076905e633a85d882b7095421840b581be1cb2006c00d02fa00bc00680b5127604d44a587331a6502d66338b22801b00340178de102f2056c32281ab12d602d470541ab842224820bcc02f0c8a05e20d0c2e705c6054418683c3079102d60c6842b0a1e1d4c0c885e7061615dc0d785cd016a07aa0c8c2ff064211a20c2c321071216ac20341578496063423485cd14320ed2006c00d02ae05f600788f482b7003c0204157801a00bc6ec8920808308dc48a400d805e01040ab884102b628944d882a30b8e173442485ed0a020e240d084a1030a025c00680770355056e4b581731851055e4aa80b302ae2232020c111005e371c0ad83b304ce24e41f482130612010443688a51a8d056e017817302b62bd44b5415b854626c451288411092173404185ed09420e2408381c902b606120bcc75102e7382409a86d082af35dc49c415185c60f1a0a7cb35005d04260a281f302f204220a5c30b0c410106544804108c9050617e8377012d00be0be802e822b20bc44f8de313b60c3c18c407785c60e14202402f89da281c017800f121e1504056402f89d613a44d2802f029605040ab8151022a0cdc1ce8077029d045608a814a82af13ac4d2898909d2291c0a5815711be27ac0a0802f029e1f144dd80a90ad2115457d839d065211ec2e385cd02a2140427d85990362025c2e982f9115e00e440b84a116ca230a0abc2db129d05062748a47131200bc1f8800913d6237c4e98751005202840dc88a50dbe12fa085c331072e001417381d5130e094458a838d02820d54223818d0215052e4c48da3140e2ff40a880df0a8211220a3c39901ea22b419280fd01e504d6080842a805f13b4017800f121e120c056412b85ce288c198839708f60cdc14f8389076a0e94030c71d05fe22cc3ee402f82fa13ac4208061134a13a4523802f022a04ac1ce814f07ca26ec4d88a250f06148c07785ed07ba04d40c2412b931213a452389eb11be274c20e8b550141045667f894e80c30184275410d866e0b7c25640a587ca0dba030c17d014a26c40178841144a0a8c095894f02e6291442485cd0bda12840c6818500c20432052c17d03b226c451282a30b8e2f9c2e684d1020e21f40528a450a020c840d08287075902964c486db1786253c1c98e588143000c05e8da2805f05f4017407588ee01c61ba87aa805f26242748a47001227ac46f84ff001e000c4878841144a26c415185cd0b8e11345f3859909a201d44dd83450eb600bc03889a5014a105c14d8751115e2b7c5448817104e117c22e835f03220ea405082d904d60452052c989020e21f417383ad06420e0c54a8a4480e313fc007890f108228944d8844d17ce01d44dd8413014900be2748a47131213fc007890f108228944d8844d17ce01d44dd875b068a17342cc8b5d0b8e000c22a800913d6237c20881b1014a2694038829b07b61d444578adf05ae0be45448827005e117c22e8191014204560ab889080e306c4420810706d6025c03880b117760612052c4e9148e262427f800f121e210451289b1089a2f9c03a89bb0eb60d1400189eb11be0da405283b7086a117c08a83d303220c1a03ac14b0392061c084814700e913fe4e98a2304f613ac041ca251362020a274c17d09d113de26d84d510ce148a276c989001233e44a7417382e62622275c00f121d13a6059815089c70d1c1d644e18eca38ba26fc107088d1366479863089af12a424943d187a2171a269c0ff0cc1133e18b85ce897b0e941c488ac8977173c00d86f2897320ec06f407987c201e4084407580ea218a224ca2f031a112423444ad81be1bd405585010815128e2b281cd03ba1eac411449d83d2360a24bc335050d1236509894d012d11263a98448878713a41c643b7934a27ac46f875b117620ec3f88161114a2f8a16dcd19117505161718377028907ce171838503e505160e48145078505e60388096805b375c004805500061d443aa862b005a190c16d88ef14061afc170850f13360d0c20e8179183d0b6e004802d0ea214b429f86430c560dec25d84a911de1fbc11d86bf0e0e1c544cd8d6305b60c04137402d801201543a880030db6237c4f580bd134a00b41db448182522612191c51119b50a164bf83a5031a15044c2427f83ce018c143847b066e0a7c191828504fe0e241d2885b04c2394c17f83b488af0cc417383ac889f146c24f898b18fd10de2ef88e113de21ec498440b85ca037c143843d040d0f9e1c488e8877b003c48a42d5831a11c41d284a30d6e127406f42cb8062115a114c18d0769062e2bb863281d701d407587230e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x38144ba402781660d2c01386c3111a2634338877a807b00f4003806104960eb405986c30ab213dc33186a280c3001c125800d0eae0d8a01ec007049600342338362804f2e8c7028a20800f0034013800706620e5c08581ff066e0a7c1c483a500c2111a003c02f001a009c003803d010a03041de80f103ce11ec23b8337053e00741c483cb1356263c19283430c5a0b8c09a40f1944611ec19b833501cb0a7c1c4895a8183021401e800d004e001c194847b03ce0ef2042c00d004e001c01e8085050e12741e58371082226ac4c78093077a026607280c10501024e4d58a3501e206140204085850e12740f48371077a01dc0c68178807b00340138007073a0ef200ac2f70451001e013800d005e00f400a812b072e042c0ff8329066e00740038084802b00f4013800d005e06bc00e8337002a02641c087b508f6024c19583a50b860cfc19b86f3074a0634083840708b63a1c2a182708133003401381af003a0e74086804b80a611c44f84015866e00541c087b5011a05044f84015866e0464086839d002a248402589f4810b00f4006832508ed001e1f982e30cf218f41808335053e05041c483a5076a1adc17286e315a607ac15b808511061d644c280071136150470d8909043a0a0a00ac2e30f8a071400a83c103aa1c5c0be809882ab0c9424e403d807a003414381e9129a05520bcc0e50302073a0aac00d004e0cc4108403d801a0a1c013834702aa12740bc8325007906160f48076807b05e40068287004e055424e83cb062e041c0c6837506621044017818503560074280803d0666101c74380f119b506160068331005e07cc1ba829f050e14043798333080e0b241384179801e0034143802702aa0dd414f818d03d20cc40178179003a14041e84179893a09ec0f4863d00ee099c47c4155801a009c017800f08ce0e74198818d18b60c5c14381e911f623e457a801d021a012c0c24137861615dc28881170a32054c2b3411994460f9423c409985c61f140e283c1077e0d640aa4077873a1b3a036c5431465009e0078026807b140408383170666101c6754027801a00bc013803d00820e544d5403d80da009c006802f007a23ec47c88f50716244c19882e70426191434283ef188a15a404c81d5130e23cc195807708c20e9447e82ff031a0d143bd8118813302642e6403d80da009c006803d127603cc0df403d801a01b4013802f007a04dc1f982130c8a079c34280f3188a15a42e6818d010d04de0798974807b00f4017806d042600340f38685004e04dc0bc8975073226341dd88ad063a12f411d84d301be25fc252898482f333840174137801a009c5e181bf12e900f60178027007a0032040c0fd0102097c1a98e7a80db009c006802f00da23ec19888f91aee244c09b81d5130e112c1958457074a1c2438d830b05fe170c290827109b6266209bc02f001a23e41988d77122602641d284470b9a0c84185858304e102660c689f080db0034017803d00da079c04c83a50b9a04dc1cc844703fe1c7417f832f063e1fd4130861e826f26a419087b08133079c1c4818d0f5611ec1cc8087934215044cd406d83ce35dc4ba839903fe0cbc3d582bf0c3e0e2438e8446807b0cc43688af500e226a2013c08712aa00f40d3803d004e021c020800d03ce00bc0c58954807b021c020800d007a01c4528403d810e00341a389c106960a1c04c8027008205e45858411005e255432289f711d6263c33d8213007a09b44128805075201b414c813682f300344aa802f02f206e40d3ca510972069c1d241b9805e00344aa817903ce062e5d181a1031505e64c7834713822edc4098a8f00e22944151849104e9021e013800d005e021c47a8939009635dc44680df00e20e944a280ef831a15044a54087804e03bc017873515ea338404340ef804e00341ba828703d203bc3e78913097223cc28086f30596171a038c37500e103be0178645001a099c1ba87cf131a01c64798178804f0034017802712aa01040f3807101de062c41d81a08317069c0c585cc834f063415541a185ca0bfc1c183ac81df263c2088347042e20340b5862701de10ac15541858fea11e41ba81a1050d009e006802f004e24e447a8d7703ce22343fa8179032e06141d285cd0642217a0c2c1970712041c68182ff030a1944190828f19120eb20cbc583109105e60f3837503720a1a013c02f00e200343e780271bb2021e4c684b90509009e322873508aa10441a38375050e1eac04c81e904a20fc41a18217118a2034409875b034e05ac41087c1151e0eac1d482c7163a189c2118139032e07d404387b30636200c1b9829d004e05e2135c9391ada25120dcc501037206341e84251931a12e42808333080e12ec0838cda8343140419984070976041c138407186d201c2079c1e707320cc423d847705ce051c192833d05c60d4407981a109be03e40aa41c7871206ca0dfca25144626c41cc82a30b8e09e42688b6c815f02bc3ec4071801a288c13d81bf07420054038847c837f0034511808282b70e64251413585ca0ed2006c02f001a056c09a41b79aee09420adc0b3003a35dc59a82bd124104d6007802f026a21da0a5c1c704cd04d6006802f02960af40db813513561b8405641359aee00741338643133604d40ad41b7829605cc006802f15ea00740db813519d106de19684a914e6) (ReplayFast.packedGroup 6 0x1f61f7864500f9032601e85450a8e2414003802f07de2cdc44f85470d0a086c43489b7114a205c55282ad005614fc7448165015a22da01ec03d017f00bc042c7e3000d00f6446803d010a02be0598ead00810216239803d000e22340428125019d02160038547103900f6446800700aa11cc0428841016627644aa8001141a15042e388490b9a28d4280803c810b11cc44680070156076409289550a7e0cdc1ce82df146a26c428789a70c2a0212055c00700aa1252051cb63000d027613480f5028e10b4192403d831e16a4329401385ee0c2c1b283b4800f004c2a380068027001c017803d002501d607080e91109004e00380750146278404e802f000e004c05784f11aee223418280090ae213244628a73065202ac3e34075815e004c03a80a381461ba40098da31441028e009802f0c8624141ce894480eb09ec03a80a3065223d203ac0a303b201d205dc28708ed02ae1ce80df05be02ac11f808b0815027604e89af000d024617280910706065204ec729015e004c1798757088a092c04e8cdb00121e040b18cde816b09ec0ad40b184f60ca422040af800e13c40178007016202ec05780b10026001c01789af04ce02d410d85710a7e0c4c3e3892506863a22057c0b1005e001c05780bb8c8a099c4d740b785c6138a057c0af016200bc00380b504ce033a05ac6430d8102be0178d77111a001c2a28945136202ba058c4730026057c01780071aee3952057c4730026001c16f80df066e079405583930a09028e23a847d03ba0a1a040c08108ea036c23b409b864e11ea042cc0306920a42040c37509b20a1a036c39906620b9c4da831d0102025a030c1d9073a0f8c23b84970881004e042801300c2001c01780af00da026c05140af9aee13c2036c06d00e7003c43a406d80c20074003802f00e6004c03682bd0e6a10ea036c2630232086c12581fd164629e4317882f00da10440bf409f961e07f2039c007013e00bc039806104c602bc0bd888c815f0fd4394824b0efe1a7c34785e7001e2a6417280df0a7e0f341b2890a813f01cc0308263005e1ca41fa841f1c12245c039872907ea26c4125877f0d3e1a3c04f84a116060042039c013000e00bc03980a3877a151c0a588f880e7001c0398061002600bc04dc0270136028c0d489aa8147009c04d8d0b1645026e08c868504360d0c06e831280e7001c04d806104c6001c4ec802f002625e44af80730a7e210a039c21b0d0a25a461882b0804f09340ed401380c200bc0138013003a100454c80b48027053c039802700c2028c12580131241028e08c8006813f1ca411c88bf1be614a2039c02700c2001c6d380730137151c47f407384c601cc4218541139101ce00e84011626092c1b48729049213843bf858f00e60c843798505011629fc1d683a505ee16c2013c0070a8e001c4d7808500c2001c01780f1016e190c48286430c5e18ac00e832d004e02bc15e83eb0382007406f832d04c622f405886710cea1a0c37884f513ba026c45288a315121ebc42e89db1ade028c232409b8ae21cd429f83eb1b6a027c42380230fc2214c04d88610f4a13e40cd8d6f08362baa04dc3eb1b6a2ffc0e0857115121ebc4ed8d6f08ca0c6404d816f02da02fc0a140b187d60b0407588a511462a243d7885d13b635bc051c41105ba22441f581c10ae20b94051809b0f4a05bc2cc80d10192356421e40af823200241f58571003a18bc06f86430c560da41a180af0ce219d434185eb0de207f427a880d102a29e40b5885d105e227c29f80431ade36d44ee8108815f2ffc46282e306d2007406f82e504c60b040758899114a228c4ee816b1512217402189db0822106406480a30161009e317801d04c602bc45e82bd12f60f4c013897707c2019c3368cda815f190c317862b021617ac08c832d01be042c33886f109ea1a0c33a800300120da41a180bb03fa36d4406881514f205ac42e882f008635bc29f89dd02c202bc084c02310f2214c08485be8217042c08cc53f021f02b4744410b80060cb405d8be30efa02be2b480af13650376159849106d902ee1b4800300122264452816b102e010c54581fd0412087c10780bb13ba037205dc2e501be1f7c05d834d047610c42e2828a816f368c47c8da3016d03ae2b883eb0ef9009e4d889770392009c07583c4821311640dd40f180c200bc0db886a816f2c8c15e40b18b321e92057c1c9136211340134085892a001a036c2e5040d009e013810880c30184135802e80c3001c017803d9bb213c2013c1d7028900360f3800500ed001e0038061001a001c125803d088e0e2422b802703ce07fc1788097016e15642e3403d801a001c12580b1002a00bc01e83f9118a1d5c05980af0d86156439489f9010a150c0368a33130e3814060c35d08a50216003824b015e02c400a8543130901b612580150166021403640af801a001c12580b1002a009c059823703ce11ec3618559015e171c26a85068163001c006803d004e0cc41ba828708d6003c11b80b105ee15640ab40b1846e15640f785c7021e02c409840859c0a0b940d080c118f1009e0068027000e0e74030c00f046d009e00380b304960034013845700c200f423780850d86198c35180c189aa171a042c559000d00f6003824b06c5009e1d08007001a0184017803d0166092c172836307960fe446280271352)) (q (ReplayFast.packedGroup 6 0x1d4254850f02020e8c097837f149902c61268939107a25fa057c01f12420004395807d090100660008269011e1cac02681ed0c3617fc25489ef0fd2262c3f780e101f22c042b1801881470c2c26f409380021cac28880c68103000413483970519007e4c7880711f21b4400f81db12fe0204000872b0db2064a042c00105ca023c395804d0c36037c35581ed01a60652040cdb1127100be41b896a803f1b44042801f09e2028c000808f0e560aec496839d021a00bc11280751422045c13c82b519b609dc048407985ca037c04080b70649007e04286d112ea007c016c939024625fa00fc001000e1d5404782bb073a25fc27880ab07e600b44c680791132208456f8541130a143c17082b5003e25dc1a584251bea0a5c0cc85d301261d7409d84a71096176a055c001011e0aec496872b081e02a438a8a110952093c32b40a980020b841ce89b103b2074409689a7053e03ec1298680814724e401c8918813b0c2c17f8cda810b1b44042893909e200f448c40858002023c39582bb125a08ac19486cb073a12c41488253049e018c4da809700ea122407b812c805f0004047872b005d020e000804d182501ee00082e5011e01340f680df0fde0ce203cc67f07e6206202ac23b11dd00f6000804d0c361fd406a86ee80730004047804d03da0b9406f840b087a06540b483cd011a097425483650ced00be302849b076100ae000808f0e560834526401f80021cac49683c508421c943b88cda800f17a4000c02b0002001c397802f08aa151c40e854500f2007c0568c9d1289007e175800700aa007c37c8000805700bc01c807b005600f401780011bb20014182407d800a0e64080812709960e3a015c427000e1cbc0178a73000e00ac397815f1a5100ae000802b1d1100fe2a2847e805700042a28007002e283200fc001000e00bc00f802b090a121c4e28055007e25ec0018dd9034625041a18118807f007c04e402b803e00ac003803f001e2074051802f1bb2190c1b480010232251201fc02f000e1cbc64e803e80f314fc000403f80560da401f82bd127100fe0008079035a001a015c01f0056001c01f877307ee0fd43948055112900fe0178a99007d01e600f8978807f001c397802f193a007c01f800700f200f403e893f127622dc00184bf0052229203ec079000e007c007881d007a00fc00084950002001c00184bf113222940b580430052046203cc01f000e1cbc01e8751007e00bc33c888d0ce2190c2f58945007e001c015872d0d6e27244cd872f083a07f44538272807f001c02a89d8803f007c000854513b9007e00f85470001007e239801f005609ec01f80bf11ea0e5c251403f805602d200fc001003e1514467401f800e0b4c678802b017e007c058893a803f00ac000853f007e007c05886c8807f00ac0588938803f000429f8a5d0056076413d89b100f20004003850f05c205dc2b4806700fa02a446a803f111a19b41bd893d003e0e7412989a6800302fc000406b80d6282a02fc0e101f21e0a000c03f005e09ac02f80ab111a00040428083000e1cbc01780af095211cc16f803d05d610741a18c1f02d62b7c5a589d504e502be00380830eaa00bc239803d05d610741a184b3183d020e1e583eb010502160428426807300e44e440839082020a02fc0ab015a14b41cd802b111a0cb425480a705be09a43fb825500be177406c873f0722046c1bc40938e5e1d541ef84250696024a055c085013b001c04cc00f10390216446800100f6001c017802b073a1324462805907960cb400280851a96026416f809d183e05ac56f82cd0772145c2548402813b00bc6b6899a813302145b9802e810b00ac0f3819712fe02642a0898513fa336c3288084813300bc01580b1073a1324462800512ea0d2c003832d03ce11ec208805907960b4c0cb87550bae04a44c289fd19b61944049889918be15a42e6818f03621c2c384829507b1024e4108adf111206641d58791027204ec286408586f61cb203dc02f001e241401cc6430145000644680b30056001c02a843312aa1fd405781e7073a000405881970b9a11ec2e381b10a02025c17c82f5007201ec250852301c2223c11182890dd60b3a03ec55700831024298402b805600fe00386db1a6100ae015803c805b02cc1318059066e0c9401f82ec805702ac015802f000e086c1f6808500821d5410a8b3700fa22944468817154a00b410d837d08c6231447a83a711f5010604280ab008215240578a0a810b00ac1f6802f043602ac00380850ee61d5410a8b3700fa2264452888d15be205c552802d013a24ec02c8337073a0b7c19285170f6a27a437a402d800e00bc10a802d07da2cdc45288170d0a086c5b882ad06ce190c24880d1058a148a042c0ab000e0154219802b0126021452880ab03ce282c2a08a330e5215646c9818f0b8e13f472c4085805e02cc042895481270fb400e800500b20cdc1ce80b313560c943da841111e210bc04c8092815713c401580ab005e086c0038a67114a205c55287550a8a01f42a38e89120a14fc05689448157036c06480aa81b734c400340c9800e1cbc3a88007005e18bc3218125141900ae015803d800e20445b1402b800e00bc01e875500fa032406d800f116200bc342821b07de001c59b889f10d226dc4528817055a00ac0b240db805e001c15684910545) (ReplayFast.packedGroup 6 0x11c6d14043841226543aa8075022e010c034896b0cfe015c188810502ce1d02034c08f00ea01340eb8ceb02de23bc1bd80c703ee06f4445826f1579010e0478075081e2894151841f0e2a144c06484a9026a124a015c0290eaa00240478075133625944b5804d029601a4018817b114a045c40b80d10a821ff41b089a113260d04015402f805201d40178187033a069c0df896b1a96222c33687b1157900be0148075039e00bc4cd402980ea0d0c491808300520824552806f15aa203453c856902d6227c09d8abd0086206400386710956058444340299246023c03a81790ce22d8c40c8899114a05ac40b8043151600a406889c9022e19240bd896a81070d0c0478075033a033c0638065028a05e408b867101a2088440c4065811e01d44d8840f144a045c391871b142204e40a281a9054900f67448035003e008c03a83430a7e01944af803d04120624552806f15aa20342b4816b083e010c5b180bd139d00f61a18755011e01d4067803d1362035c096808312d62d8c26e864904322724467841d0305019600f8343013208240dd81a71b8e000c0324099821a00f637c8494806b0264011c01f011e008c01a89af03ce00f4052812101c2013c07881f70256294402681d711de28343ea85770a821e1c51a4121814a08244d583430012072c1f6835f101a05ac0958a51009a0482095cb6116c5048603a811703ce26ac04781d70256349c09088ef197209720e5c08f00ea02ac2078a250546107c38a80c909ad02960048b6903ce023c03a804d029605ec01881170d162af43c385cd0a021b9c052804e807b007c4d78009007a2da20d7c16d011e01d40b180f70cc60364354418783760b0a01ac035030d06761048075034e06fc508840f07e22b542b48abd03331224290418796c635c4446864908fd05265b180379ae200da086c08f021a248c0a2c07501ee0514096410d9362035e03a840c814b1694254809704ae082a01ac023003e005c0528e89133600d406b810d107a24ea086c1e7073a0cdc09a80590f6a23dc0e5832481af01d44d88a2516ce021a01ac0751d12079c026808f029605ec0188787010d005e0268009011e01d41a180a507de035c1048aa515aa203453c856902d6208456f889f10322d8c33880170a8202fc09d8abd0a8a1934244803501e207ec49e802b1295035e1f7804d0eaa023c03a817b00d2229440b8017151615140688116814b00fc01e406580ea2b542b4895914bd008e1de8065003e0434104802280df1d5426e402380de008c0a489a911f6035c082402393ea1b6c1f7875500120d0c552818915aa203453c85730ada05ac56f889f1b86008c17489f110a6067429684a680df0fbc0528149135219fc03741498eaa0d0c26e89130a9211fa052c7550db6254c1af880d16c6003c4f889f5002e143c25984c70c9a151420888fd11ea288c052410d80ca007c086803f029213945b18649002e27d20a4c755011e01d40268069029605ec01888a5102e27d458180d11305043603a806f0ce219fc0a584e480df0fbc03a8819114a27c44fa8017102e0d0c2a28361144a03445b34065803e0024037806516d1038e3b8819880cb01940dd806f021a1392032c01f00de0194071810d96c635c469740e3911a27fc4d440cf80ea248c07b4065811e01d40b6810b035e0ca40d1801d028a19c4067848900ca0fc45b188190c92229448284151335033e0b684290e7236fc1ea406581c601d40d1816d028a04b4194808f021609ec0338149030e07340ee8065012e094c145406f803e00f4067806f05c227c2037c075039e069c026808f015e02fc50d819b007a082436d806f02ee0914096406f88aa352c486827b00de151c458827d11f9037609685e701ba0432000c27f00010796227800080b7016c00041db88860002089c1130001028621b8000800f001c050406980d200020ebc1ed000100ee01d800081db03b400040bd800e02f206ac0d5000103160628000808b0114000417182e20002012c0250001075646e8000839f1aac00041c98cd600020e2c23d0001070650a8000837f08bc00041bb845600020dcc3fd000106de3df8000836307c400041af869e00020d6c9ef000106ae30180008353114400041a791c200020d1c6cb0001066e36c8000833314e400041978a1600020c9c48f0001063e35c800083171f0c0004181912e00020bfc7ff000105f64e1800082f719dc000411d800e04720bcc855000105de154800082e72fbc000416f96fe00020b6c2bb000105963a1800082c7224c000408f811e00020b0c4b50001056e132800082af195c000404d809a00020a7cdd30001052e3148000828f1fa40004145901600020a1c5b700010506609800082771bec00041398526000209aca57000104c61d18000825f1c34000412d9cba0002095cb9d000104a64288000824f188c000412599fa000208dcdfb000104364668000821724b40004109800e2bda07cc693000103de302800081eb17e400040f1844a0002075c22d00010376350800081b71a9400040d989360002069c5fd000103262fd8000818f127c00040bf8bfe000205ac601000102c62f08000815f186c000409d8d32000203ac72b0001007e00f80af1242093449c80b100ea25ac61484f102e501d60008269011e1cac02681ed01be027430e8169032a))) (q (q (ReplayFast.packedGroup 6 0x1dc1ea8037041608ec6d1804311ae25d2011c0230052000a011c0230006010406d80f914be05b4015815f031601d404782e1149a00bc63c835b0c2203c401e404182da01d4047816302c2053c50d8a5f005f00ac07082e1005d00f63ef824f00730f541788cbe805f31440e883d68047000c01180298e5e057c59240238006014401540098056023c170850f00be04c4004401f8006007c03d81b703b600ba00fc00303b606dc3688b24803702cc5924017860a076c63d896a8013023c17083cf0081000e0018009002e007c00d8057005d006e172808f01be01340b480450951005e0018009002e015c017801e802f0b9403a808f01be01340eb80af039e18740b4843d035a028402a848a8013000c01c801f007a008c0278003007200f400f801d00122d846d14009800600e4011801b003e005c01e801d00ea077c6a58009008e1b9401e82e500562a940148209142606bc1298164808f29e444f84f3171900a6047816d021600ac01e82e500ea2a941b0820901a206bc01480f702ca1f7c254848901f632da011c0030072006c00f8017004600f401740238056079c055839d064a127405d401b803e00e400b80030046006c023804f92d600245e18094808f008c00d808f00560b9402f82e300ea079c1a381a1076a030409683890106025c2c1869c8073005c0018039003e013c4d580471b462d8402d8a50808f008c0238a50809f013c02d896b0a8a3a244e48bad1365016e172802b00ea023c06f804d03ae05a40ca843d0952143c526820105720d6c0708c510a4e0d940bd8c7901a619ba027c01f0012008c592801b85c60b9403a808f02da042c00d81af070603c4508872512da0d6409684b70d5202fa011c2e305ca00ac04780df009a006c02f80228037023c0b4807502161f7c00d84a88073005c001804f13561cd401c8b68809f005c00182e5003e002401c8b25005604441ce816d003a013c6698571114a205c2a2899b1102260c29f820901a2280c0d7879503a229ac0b2404f82da00ac1ce808f1362076405484a902ae05a40d78277026500e6172802b011e037c026803902d20e7425480790151005e00f8003002e013c02d89550186368a027c01f002e0024001804f16d1005e00f80090006005c02d803d1649017e03a8511048a038c09884c0807b013401e405b80560b9403a808f02da042c0dd819b00b606ac0a280650a220c2c0838577026e159c045819f0a0e173a00bc01f0006005c004804f00be2c940158075011e05b40dd81450a8a3a2429f89c91366280c5ff8067083d017e027800905ca2c9402dc075011e05b408581bb034618dc0a282450911013e03a819b010900ce08385770b99005e0278017005d006e6438a4c8033023c0ba8d3d02d1005e172802b00ea023c1ce816d021606ec194814505220a24288830b00c6094c1278725050e025c4da84c1019a032c1c381b28007023c0018269002e006400f80570956006c4aa83151382024c019802380ea023c02681d700b5006e02b805f029200ac02b826900ea023c0268045095205d40b4802304b61b9c00d867c80bf015c0a48a5f008b013404781d700ae09a401580751bd60404287853502621f9c2af817b11aa08c412c804480af05c40154033825625aa00cc02b000600cc02b802b04d201d40268019015e073c080850f0172069c29a86b312b216ac37b40338056000c019805782e20522019c02b003202bc02b401780ea00ac001807d0732001413480170542255404581e30066017c61e888f06a609641c68c7b14a2140419d83d0806700ac03a807d101d005e001801f002e0fbc3aa872f00560e64002826900ea023c039805f03ce00cc034867110322d8c44c862b15be0b44118848901ed01a6015800500d20522039c075005601f452f4023829620fc0a34017800600ac03a807d003200140a4400380461214243899713ee1cbc3aa8017138a10740018941038625ea001c9f70eaa121c242807512f60d0c00189fb034a203433881fd0412058a00bc9f7132e00ac4bd89dd002e20dc4f9402b80e600aa037c0db01f224ca015c01f001201bc0078081005623d46148913009a279401e402b922a01bc015817f0392037c1718913035e024447e4081801e007c04088f5001230da048c20910c9020e3ea8196810301bc015808f04aa05b40e481bb01220c2c06e407b831601d403d812906a609640d387f906460ffa03dc08f037206b41348a11110a0d540c9406980ea023c02680d500d2052a037c02b001e207404088f5107a241202ac26900ea023c05f8055095101a605f861d107e286a02dc1770faa05ea02bc26900ea023c02681d7039e047c05f81a706f6286c02ac0e7025900ae015800f120100ae039802a809f037c0c08038808f2d845914043831625dc4bc83f906c500ae00f802313ca00ac4fa4035848e0072015c009005605b401e8035003900f604781d701be01ec19c8191095100d63a88649001e2412017c009164900ae0078905024623d2014c16d05ca023c03d81af02d1008e00f808f00ea008c01a8029135627646d1862b16c225ac0eb89af01862554085802b0412016c0fe888f101a03840b5811716960154693402b811e01d40bc817b0062045c55e804f049e130c2144029806a007c0118075007a077c014802f0056010c07081351276) (ReplayFast.packedGroup 6 0x47c29f85450e0a0c840a08209021e107404f84ee801300244d7401380021252007c003057e0004004896b0a8a28341fa811a8013000c15f80088017001400180a71335002600180091b4a00142a289b101d203443b9800f002200344a289dd119e046408a8a79130500260018da5001222343b98545002200344a28003000a00042a2853f0ee601d401a80ad00a627744678a031d12143c5b380070a4e0bdc00580d90ac20fea008c0011391002644680af0012003e0018005111a014c05780750a7e15140848a03128a071401681b11c1e1222006c001000a009c49c400b80060014029807505ee143c0988e0f081a149c089803b091100260638d4f035900164f2800f004500060058005004a000401480030012014c198800d055500260f380170ee6004c15189b1144a031c09e40018016009400280010012079c00c801a801b063417b85310e360052004c00b000a0094000800d00062a54004400d801600140128001131e0044143801d001900460c58015090100260048011003e26ac05989a88023223405989548003000c0058025000a000454a8011010e0076001805308e10046004801f111a01c400f800300a6251400e832b0a82252c0c68010803b03bc1d2401187ce1232004c1e7006a0e7400e801118450006015800900061dcc1ce8001005e00dc01c834702aa0a1a01cc39d0db6079c3eb80e508f500de4d88278805f000c1ce81e700a60ca423d828708e20612015c97512fe26340158939097215044c2818d00e20e92015c1e704c600d419b801105d9009600580050047012c0014011866e0a1c28080250dea0a9c2674005800635040058011004600ac01780050a822512002c0050a8211fa017c54100d5008e008852d13e1004600182bf000600dc0058023001e00440108a028023000c4468039005e02cc01a8010801f000c00784391209008e001800b111a02bc3fa803d03ce00fc4a58035037600141ce86ef004611ea01fc00303ce223439887eb00061fd40578053006a050c0d881bb000a0e7437781731c1e11ec1448089091201d42878669040500f6001888d0fea002c029800f13e223d401a81b10376070403a8ac303aa168413840378006002c4c282bf006d00e603a8a25083d00de49c888d006a02cc01c80370022248201bca2300ea143c5128b4d0b9a00dc2d080b1007703c40bd4039800624e44468337006a02bc0dd8af91242288400287b50047022403a81d48017000c15f80030e622794011800b0ea1008e72a802313ca00e400185e5153500e6001839d006a0cdc01c8857065626d201cc003073a00d419b847b10ae0c8404440238006008c017403780ea0bba016c0b1034e02d2011c023000a2792011c003005a2794278802f073a008c001818b003a00d404e833704860904012402f8e6e1faa016c03f135d004e0f3800507320cc407982e7014607fc380831f065e1eac0818012805725240014023952a000a00fc83b0005006e09f8002802f000c1988399000a026c036401382b203f40e34011873a0cdc0e080590f6a05cc24c4009805a25d2001c0030316002402b802b1c12006c001818b001200ac0098269003e023c01b80170952163c017835306aa0d44011801101f20e0c3378235046500be001858f0316004c134801f00ea023c0c9802f126604bc1c1866f046607e412d8151055d00ae0158075011e37ac2878a4d02622f6a01bc00900ae000c0c5801304d2005c0f281270291005e004802b00ea00dc391835306aa005c0cc403780060024134801300ea062c3bf802f831601ba009c269031600ac03a85110afa0ffc0c98355002e1302004c003005601d4047800905ca004c01d8033020e017c0e981371081005e07480c48027297c01580031252023c00482e5002e143c098807503162934009801f005e057401b858f18f203e41c1866f00720124102839f0916038402e4039811e05b40b082b8806f01d46c98125025900be1ab83590047151441440178a1e01d42be836500be107c55e802309cd00260098003001200bc25480170166052200bc02b0ab204ec05981ef00ea023c0b68037002e058c0b08a1b029d00de0b6802b00ea131408b84c102fa093c0788038805f00ac00181ef0ab2007c0c58075011e0b842878a4d083e25641ab815d0b16005c2d08567004714d407f8152802f036c07c87da8013297c00480030026005a004c003001200ac009801f031601d40b6815b00461f6c07c818f0efe05741fa402380ea15f4222815d083d004e001802b0046004c014c1e7003300cc01d40138006008c1728013005200dc0c58075011e12a401780db01f231e4288857d0a4203d40ba8201003100be1728003031601d4047877f1c9a00bc024858f126500de0c5807507f20d1c05b8227088a11b429f8e868053000c172815f003e062c0158075011e05b4085805100c212a40ad817500fe05a428182fb0c2e0e0c143809718f20e1c1da40138006008c172818b005601d40478a4d005200bc06d80f918f215f41b28013157a107c273837502a500be172801f0006062c03a808f0efe39343c0858f18f20e0c0d0865f0cdd00a60118003011e01d40c5802b05ca0fe41a3805f016e089c236843e8047000c0af8455031600ac01185590d86079c01d85cd0b8e1e1c07c83af0b32396425480f5011a)) (q (ReplayFast.packedGroup 3 0x3c453c80b502f620bc44f8671015e1534019877d036a15cc304400d9272003408e8885015e00b2007c0031b4a003c009c0010006002405981e0801f000c3988b0700061cc43f58001000600244b58075022e00d4009800f041203c4075800d12be284429285270ad200c4244812d002a1bf400540158002000c01a800912d60d0c00a8017804201aa00ac003000a1cc456a87510f8e0c8465586ef029a1f4a008c0010006004431c8606802700044b58035001201d408b81d502f604b46a7400f800a01d40e281bb03aa04b2004c003057e0004001800f0e6225ac0098009013a13c408d80ed0b1e1fac0028075006a) (q (ReplayFast.packedGroup 1 0x3a4398807512d600343f580030012005c0018731119600140008011006a00244b5800f1362341c07080e90226034403a800b13ba233c4148a8b000e) (ReplayFast.packedGroup 0 0x31b4a004c00182bf00020014001800f01c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470572 : (runProg 6 (evenMask 217) (s2470572,get4 s2470572 0) p2470572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h90 h100 h106 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4104 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1540,Z2589⟩,⟨⟨(R u7 Z304 7),Z3826,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1009,(R u37 (R u1 Z1666 1) 37),Z2769⟩,⟨⟨Z529,Z3946,Z529,Z529⟩,Z1182,Z2057,(R u57 Z2925 57)⟩,⟨⟨Z697,(R Z4023 u90 90),Z697,Z697⟩,Z1372,Z2365,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,Z4124,Z887,Z887⟩,Z1563,Z2642⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R Z1761 u100 100),Z2794⟩,⟨⟨Z578,Z3965,Z578,Z578⟩,Z1212,(R (R u106 Z2164 106) u108 108),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z736 71),Z4042,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1444 u90 90) u124 124),Z2409,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4152,Z924,Z924⟩,Z1591,Z2660⟩,⟨⟨(R u1 Z398 1),Z3905,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1102,(R u101 Z1898 101),Z2832⟩,⟨⟨(R Z621 u5 5),Z3985,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1235,(R u60 (R u44 Z2231 44) 60),(R u57 Z3015 57)⟩,⟨⟨Z774,Z4063,Z774,Z774⟩,Z1495,Z2463,Z3335⟩⟩,⟨⟨⟨Z181,Z3764,Z181,Z181⟩,Z969,(R Z1630 u64 64),(R u37 Z2716 37)⟩,⟨⟨(R u106 Z470 106),Z3928,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u7 Z1141 7),(R u101 Z1940 101),(R Z2880 u64 64)⟩,⟨⟨Z656,Z4004,Z656,Z656⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),(R u121 Z3132 121)⟩,⟨⟨Z800,Z4083,Z800,Z800⟩,Z1511,(R u121 Z2523 121),Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z864,(R Z4109 u100 100),Z864,Z864⟩,(R Z1547 u90 90),Z2593⟩,⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1018,(R u101 (R u65 Z1692 65) 101),Z2774⟩,⟨⟨Z540,Z3950,Z540,Z540⟩,Z1193,Z2064,(R u121 Z2931 121)⟩,⟨⟨Z702,(R Z4028 u90 90),Z702,Z702⟩,Z1384,Z2369,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z4130,Z902,Z902⟩,Z1569,Z2646⟩,⟨⟨(R u71 Z362 71),Z3881,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,(R Z1813 u100 100),Z2798⟩,⟨⟨Z593,Z3972,Z593,Z593⟩,Z1219,(R u106 Z2168 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u71 Z745 71),Z4046,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1469,Z2415,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z4157,Z943,Z943⟩,Z1597,(R u60 Z2664 60)⟩,⟨⟨(R u65 Z424 65),Z3912,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1122,Z1905,Z2837⟩,⟨⟨Z632,Z3989,Z632,Z632⟩,(R u57 Z1245 57),(R u60 (R u44 Z2243 44) 60),(R u121 Z3039 121)⟩,⟨⟨Z783,(R Z4067 u100 100),Z783,Z783⟩,Z1499,(R (R Z2482 u108 108) u128 128),Z3382⟩⟩,⟨⟨⟨Z261,Z3778,Z261,Z261⟩,Z977,Z1634,(R u101 Z2740 101)⟩,⟨⟨(R u106 Z481 106),Z3932,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),Z2889⟩,⟨⟨Z673,Z4010,Z673,Z673⟩,Z1341,Z2329,(R u121 Z3142 121)⟩,⟨⟨Z804,Z4090,Z804,Z804⟩,Z1515,Z2541,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4116,Z875,Z875⟩,Z1553,Z2616⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1022,Z1712,Z2783⟩,⟨⟨Z546,Z3955,Z546,Z546⟩,Z1197,(R u121 (R u106 Z2096 106) 121),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z707 7),(R Z4033 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1391,(R u106 Z2373 106),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z911 u90 90),Z4142,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1582,Z2650⟩,⟨⟨(R u71 Z367 71),Z3895,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1072 u69 69),(R u37 Z1885 37),Z2803⟩,⟨⟨(R Z597 u108 108),Z3976,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1223,(R Z2217 u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z751 71),Z4052,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1478,Z2430,Z3321⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨Z948,Z4163,Z948,Z948⟩,Z1604,Z2677⟩,⟨⟨Z440,(R Z3916 u100 100),Z440,Z440⟩,Z1126,(R u101 Z1932 101),Z2847⟩,⟨⟨Z644,Z3994,Z644,Z644⟩,(R u121 Z1274 121),(R u37 Z2285 37),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z790,Z4072,Z790,Z790⟩,Z1503,(R (R Z2486 u108 108) u128 128),Z3388⟩⟩,⟨⟨⟨Z287,Z3789,Z287,Z287⟩,(R Z994 u28 28),Z1646,Z2753⟩,⟨⟨Z503,Z3938,Z503,Z503⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),Z2908⟩,⟨⟨Z679,Z4015,Z679,Z679⟩,Z1361,Z2345,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z814 1),Z4094,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1519,(R Z2565 u58 58),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,Z4120,Z881,Z881⟩,Z1558,Z2630⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,Z1032,(R Z1734 u42 42),Z2790⟩,⟨⟨Z573,Z3960,Z573,Z573⟩,Z1205,(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z720 7),Z4037,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1426,Z2382,Z3253⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z916 u90 90),Z4147,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1586,(R u60 Z2655 60)⟩,⟨⟨Z386,Z3900,Z386,Z386⟩,Z1076,(R u101 Z1891 101),Z2807⟩,⟨⟨Z605,(R Z3981 u90 90),Z605,Z605⟩,Z1227,(R Z2221 u108 108),(R u57 Z3011 57)⟩,⟨⟨Z764,Z4058,Z764,Z764⟩,Z1487,(R u44 Z2436 44),Z3327⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,Z958,Z1614,(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z454,Z3924,Z454,Z454⟩,(R u7 Z1132 7),(R u101 Z1936 101),Z2858⟩,⟨⟨(R Z650 u69 69),(R Z3999 u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u121 Z1280 121),(R u101 Z2310 101),(R u57 Z3111 57)⟩,⟨⟨Z796,Z4077,Z796,Z796⟩,Z1507,(R u57 Z2493 57),Z3424⟩⟩,⟨⟨⟨Z293,Z3822,Z293,Z293⟩,Z1000,(R Z1656 u128 128),Z2764⟩,⟨⟨Z522,(R Z3942 u90 90),Z522,Z522⟩,(R u71 Z1172 71),Z2032,(R u57 Z2919 57)⟩,⟨⟨Z685,(R Z4019 u90 90),Z685,Z685⟩,(R Z1365 u28 28),Z2358,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z843 65),Z4100,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1530,Z2579,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4106 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1541,Z2590⟩,⟨⟨(R u7 Z305 7),Z3827,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1012,(R u37 (R u1 Z1672 1) 37),Z2770⟩,⟨⟨Z531,Z3947,Z531,Z531⟩,Z1184,(R Z2058 u100 100),(R u57 Z2927 57)⟩,⟨⟨Z699,(R Z4024 u90 90),Z699,Z699⟩,Z1373,(R u106 Z2366 106),(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z891,Z4125,Z891,Z891⟩,Z1564,Z2643⟩,⟨⟨(R u7 Z344 7),Z3878,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,Z1765,Z2795⟩,⟨⟨Z583,Z3967,Z583,Z583⟩,Z1213,(R (R u106 Z2165 106) u108 108),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z739 71),Z4043,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1446 u90 90) u124 124),Z2411,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4153,Z926,Z926⟩,Z1592,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z415 65),Z3906,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,(R u101 Z1899 101),Z2833⟩,⟨⟨(R Z625 u5 5),Z3986,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2233 44) 60),(R u121 Z3036 121)⟩,⟨⟨Z775,Z4064,Z775,Z775⟩,Z1496,Z2465,Z3337⟩⟩,⟨⟨⟨Z184,Z3773,Z184,Z184⟩,Z970,(R (R Z1631 u28 28) u64 64),(R u101 Z2729 101)⟩,⟨⟨(R u106 Z473 106),Z3929,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u7 Z1145 7),(R u101 Z1941 101),(R Z2881 u64 64)⟩,⟨⟨Z659,(R Z4005 u100 100),Z659,Z659⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),(R u121 Z3136 121)⟩,⟨⟨Z801,Z4087,Z801,Z801⟩,Z1512,(R u121 Z2525 121),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z866,(R Z4110 u100 100),Z866,Z866⟩,(R Z1549 u90 90),Z2594⟩,⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u101 (R u65 Z1698 65) 101),Z2776⟩,⟨⟨Z541,Z3952,Z541,Z541⟩,Z1194,(R u57 Z2076 57),(R u121 Z2932 121)⟩,⟨⟨Z703,(R Z4029 u90 90),Z703,Z703⟩,Z1388,Z2370,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,Z4131,Z903,Z903⟩,Z1572,Z2647⟩,⟨⟨(R u71 Z364 71),Z3882,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1064,(R Z1814 u100 100),Z2799⟩,⟨⟨(R Z594 u108 108),Z3973,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1220,(R (R u106 Z2169 106) u108 108),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u71 Z746 71),Z4048,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1470,Z2418,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3699,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z944,Z4158,Z944,Z944⟩,Z1598,(R u60 Z2665 60)⟩,⟨⟨(R u65 Z427 65),Z3913,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1123,(R u37 Z1906 37),Z2839⟩,⟨⟨Z635,Z3991,Z635,Z635⟩,(R u57 Z1248 57),(R u44 (R Z2245 u42 42) 44),(R u121 Z3040 121)⟩,⟨⟨Z785,Z4068,Z785,Z785⟩,Z1500,(R Z2483 u108 108),Z3384⟩⟩,⟨⟨⟨Z264,Z3780,Z264,Z264⟩,Z983,Z1635,(R u101 Z2742 101)⟩,⟨⟨(R u106 Z484 106),Z3935,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1974 7) 37),Z2897⟩,⟨⟨Z675,Z4011,Z675,Z675⟩,Z1352,Z2332,(R u121 Z3143 121)⟩,⟨⟨Z805,Z4091,Z805,Z805⟩,Z1516,Z2554,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,Z4117,Z877,Z877⟩,Z1554,Z2618⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,Z1724,Z2784⟩,⟨⟨(R u44 Z550 44),Z3956,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1199,(R u121 (R u106 Z2100 106) 121),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z710 7),Z4034,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1392,(R u106 Z2374 106),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z912 u90 90),Z4143,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1583,Z2651⟩,⟨⟨(R u71 Z368 71),Z3896,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1073 u69 69),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R Z598 u108 108),Z3978,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1224,(R Z2218 u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z754,(R Z4053 u100 100),Z754,Z754⟩,Z1479,Z2432,Z3322⟩⟩,⟨⟨⟨Z152,Z3752,Z152,Z152⟩,⟨Z950,Z4164,Z950,Z950⟩,Z1605,Z2680⟩,⟨⟨Z443,Z3919,Z443,Z443⟩,Z1127,(R u101 Z1933 101),Z2850⟩,⟨⟨(R Z646 u69 69),Z3995,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1276 121),(R u37 Z2291 37),Z3105⟩,⟨⟨Z791,Z4073,Z791,Z791⟩,Z1504,(R (R Z2487 u108 108) u128 128),Z3390⟩⟩,⟨⟨⟨Z288,Z3810,Z288,Z288⟩,(R Z996 u28 28),Z1653,Z2755⟩,⟨⟨Z514,Z3939,Z514,Z514⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R Z2909 u128 128)⟩,⟨⟨Z680,Z4016,Z680,Z680⟩,(R Z1362 u28 28),Z2349,Z3158⟩,⟨⟨(R u1 Z817 1),Z4095,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1520,(R Z2566 u58 58),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z4121,Z882,Z882⟩,Z1559,Z2632⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1038,(R u106 Z1755 106),Z2791⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,Z1206,(R u106 Z2148 106),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z723 7),(R Z4038 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1428,Z2388,Z3257⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z4148,Z917,Z917⟩,Z1588,(R u60 Z2656 60)⟩,⟨⟨Z387,Z3902,Z387,Z387⟩,Z1083,(R u101 Z1892 101),Z2808⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,Z1228,Z2222,(R u57 Z3012 57)⟩,⟨⟨Z768,Z4059,Z768,Z768⟩,Z1489,(R u44 Z2442 44),Z3328⟩⟩,⟨⟨⟨Z160,Z3757,Z160,Z160⟩,Z961,(R Z1627 u28 28),Z2700⟩,⟨⟨Z457,Z3925,Z457,Z457⟩,(R u7 Z1135 7),(R u101 Z1937 101),Z2859⟩,⟨⟨(R Z651 u69 69),Z4000,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1282 u90 90),(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨Z797,Z4078,Z797,Z797⟩,Z1508,Z2511,Z3427⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1002,(R Z1657 u128 128),Z2766⟩,⟨⟨Z523,Z3943,Z523,Z523⟩,(R u71 Z1174 71),Z2051,(R u57 Z2920 57)⟩,⟨⟨Z690,(R Z4020 u90 90),Z690,Z690⟩,(R Z1366 u28 28),Z2359,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z845 65),Z4101,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1534,Z2583,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4107 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1542,Z2591⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1015,(R u37 (R u1 Z1677 1) 37),Z2771⟩,⟨⟨Z535,(R Z3948 u100 100),Z535,Z535⟩,Z1187,(R Z2059 u100 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z700,(R Z4026 u90 90),Z700,Z700⟩,Z1378,(R u106 Z2367 106),(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z4128,Z894,Z894⟩,Z1566,Z2644⟩,⟨⟨Z360,Z3879,Z360,Z360⟩,Z1056,Z1773,Z2796⟩,⟨⟨Z584,(R Z3968 u100 100),Z584,Z584⟩,Z1215,(R (R u106 Z2166 106) u108 108),(R u121 Z2945 121)⟩,⟨⟨(R u71 Z740 71),Z4044,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1447,Z2412,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z4154,Z938,Z938⟩,Z1594,(R u60 Z2662 60)⟩,⟨⟨(R u65 Z418 65),Z3908,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1115,(R u101 Z1901 101),Z2834⟩,⟨⟨Z628,(R Z3987 u100 100),Z628,Z628⟩,(R u57 Z1242 57),(R u60 (R u44 Z2240 44) 60),(R u121 Z3037 121)⟩,⟨⟨Z778,Z4065,Z778,Z778⟩,Z1497,Z2470,Z3339⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3775,(R Z189 u100 100),(R Z189 u100 100)⟩,Z971,(R (R Z1632 u28 28) u64 64),(R u101 Z2734 101)⟩,⟨⟨Z477,Z3930,Z477,Z477⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),(R Z2885 u64 64)⟩,⟨⟨Z661,Z4007,Z661,Z661⟩,(R Z1313 u58 58),(R u101 Z2322 101),(R u121 Z3137 121)⟩,⟨⟨Z802,Z4088,Z802,Z802⟩,Z1513,(R u121 Z2529 121),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z869,(R Z4112 u100 100),Z869,Z869⟩,(R Z1551 u90 90),Z2601⟩,⟨⟨(R u71 Z321 71),Z3837,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1020,(R u101 (R u65 Z1703 65) 101),Z2780⟩,⟨⟨Z544,Z3953,Z544,Z544⟩,Z1195,(R Z2086 u42 42),(R u121 Z2933 121)⟩,⟨⟨Z704,(R Z4030 u90 90),Z704,Z704⟩,Z1389,Z2371,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z4140,Z906,Z906⟩,Z1580,Z2648⟩,⟨⟨(R u71 Z365 71),Z3883,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,(R u44 Z1829 44),Z2801⟩,⟨⟨(R Z595 u108 108),Z3974,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1221,Z2170,Z2999⟩,⟨⟨(R u71 Z748 71),Z4049,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1472,Z2420,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3729,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z4160,Z945,Z945⟩,Z1600,(R u60 Z2667 60)⟩,⟨⟨(R u65 Z430 65),Z3914,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1124,(R u37 Z1910 37),Z2841⟩,⟨⟨Z637,Z3992,Z637,Z637⟩,(R u57 Z1251 57),Z2276,(R u121 Z3041 121)⟩,⟨⟨Z787,Z4069,Z787,Z787⟩,Z1501,(R (R Z2484 u108 108) u128 128),Z3385⟩⟩,⟨⟨⟨Z267,Z3783,Z267,Z267⟩,(R Z991 u28 28),Z1637,(R u101 Z2745 101)⟩,⟨⟨(R Z487 u90 90),Z3936,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),(R Z2906 u128 128)⟩,⟨⟨Z676,Z4012,Z676,Z676⟩,Z1355,Z2339,(R u121 Z3144 121)⟩,⟨⟨Z808,Z4092,Z808,Z808⟩,Z1517,(R Z2562 u58 58),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z4118,Z878,Z878⟩,Z1556,Z2626⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1025,Z1728,Z2786⟩,⟨⟨(R u44 Z553 44),Z3958,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1200,(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z713 7),Z4035,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1393,Z2375,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z914 u90 90),Z4145,(R Z914 u90 90),(R Z914 u90 90)⟩,Z1584,(R u60 Z2652 60)⟩,⟨⟨(R u71 Z369 71),Z3898,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1074 u69 69),(R u101 Z1889 101),Z2805⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,Z1225,(R Z2219 u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z758,Z4055,Z758,Z758⟩,Z1482,Z2434,Z3324⟩⟩,⟨⟨⟨Z153,Z3754,Z153,Z153⟩,⟨Z952,Z4167,Z952,Z952⟩,Z1606,Z2686⟩,⟨⟨Z446,Z3920,Z446,Z446⟩,Z1128,(R u101 Z1934 101),Z2855⟩,⟨⟨(R Z647 u69 69),Z3997,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1277 121),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨Z794,Z4074,Z794,Z794⟩,Z1505,Z2488,Z3397⟩⟩,⟨⟨⟨Z290,Z3816,Z290,Z290⟩,Z997,(R Z1654 u128 128),Z2758⟩,⟨⟨Z515,Z3940,Z515,Z515⟩,(R u71 Z1169 71),Z2011,(R Z2910 u128 128)⟩,⟨⟨Z682,(R Z4017 u90 90),Z682,Z682⟩,(R Z1363 u28 28),(R Z2351 u42 42),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4096,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1528,(R Z2567 u58 58),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z883,Z4122,Z883,Z883⟩,Z1560,Z2639⟩,⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u106 Z1756 106),Z2792⟩,⟨⟨Z575,Z3963,Z575,Z575⟩,Z1209,(R u106 Z2150 106),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z725 7),Z4039,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1437,Z2404,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z919,Z4149,Z919,Z919⟩,Z1589,(R u60 Z2658 60)⟩,⟨⟨(R u1 Z389 1),(R Z3903 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1089,(R u101 Z1895 101),Z2811⟩,⟨⟨Z611,Z3983,Z611,Z611⟩,Z1231,(R u44 Z2228 44),(R u57 Z3013 57)⟩,⟨⟨Z770,Z4060,Z770,Z770⟩,Z1490,(R u44 Z2448 44),Z3331⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,Z964,(R (R Z1628 u28 28) u64 64),(R u37 Z2703 37)⟩,⟨⟨(R Z462 u42 42),Z3926,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u7 Z1137 7),(R u101 Z1938 101),Z2860⟩,⟨⟨Z652,Z4001,Z652,Z652⟩,(R Z1309 u28 28),(R u101 Z2313 101),(R u57 Z3116 57)⟩,⟨⟨Z798,(R Z4079 u100 100),Z798,Z798⟩,Z1509,(R u121 Z2516 121),Z3443⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3824,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1004,(R Z1658 u128 128),Z2767⟩,⟨⟨Z525,Z3944,Z525,Z525⟩,(R u71 Z1175 71),Z2052,(R u57 Z2922 57)⟩,⟨⟨Z694,(R Z4021 u90 90),Z694,Z694⟩,Z1368,(R u106 Z2361 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z847 65),Z4102,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1535,Z2586,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z4108 u100 100),Z859,Z859⟩,Z1546,Z2592⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3830,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1017,(R u37 (R u1 Z1678 1) 37),Z2773⟩,⟨⟨Z538,Z3949,Z538,Z538⟩,Z1191,(R Z2060 u100 100),(R u121 Z2930 121)⟩,⟨⟨Z701,(R Z4027 u90 90),Z701,Z701⟩,Z1379,(R u106 Z2368 106),Z3209⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z4129,Z897,Z897⟩,Z1568,Z2645⟩,⟨⟨(R u71 Z361 71),Z3880,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,Z1787,Z2797⟩,⟨⟨Z586,Z3970,Z586,Z586⟩,Z1217,(R (R u106 Z2167 106) u108 108),(R u121 Z2977 121)⟩,⟨⟨(R u71 Z742 71),Z4045,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1461,Z2414,Z3263⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z4156,Z940,Z940⟩,Z1595,Z2663⟩,⟨⟨(R u65 Z421 65),Z3910,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1121,(R u101 (R Z1904 u69 69) 101),Z2836⟩,⟨⟨Z631,Z3988,Z631,Z631⟩,(R u57 Z1244 57),(R u60 (R u44 Z2242 44) 60),(R u121 Z3038 121)⟩,⟨⟨Z780,Z4066,Z780,Z780⟩,Z1498,Z2476,Z3341⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3776,(R Z190 u100 100),(R Z190 u100 100)⟩,Z974,Z1633,(R u101 Z2736 101)⟩,⟨⟨(R u106 Z479 106),Z3931,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1971 7) 37),Z2888⟩,⟨⟨Z663,Z4009,Z663,Z663⟩,(R (R Z1314 u28 28) u58 58),Z2325,(R u121 Z3138 121)⟩,⟨⟨Z803,Z4089,Z803,Z803⟩,Z1514,(R u121 Z2532 121),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z4113 u100 100),Z873,Z873⟩,(R Z1552 u90 90),Z2615⟩,⟨⟨(R u71 Z327 71),Z3841,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1021,(R u101 (R u65 Z1704 65) 101),Z2781⟩,⟨⟨Z545,Z3954,Z545,Z545⟩,Z1196,(R u121 (R u106 Z2093 106) 121),(R u121 Z2934 121)⟩,⟨⟨Z705,(R Z4032 u90 90),Z705,Z705⟩,Z1390,(R u106 Z2372 106),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z4141,Z909,Z909⟩,Z1581,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z366 71),Z3886,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1070 u69 69),(R u44 Z1833 44),Z2802⟩,⟨⟨(R Z596 u108 108),Z3975,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1222,(R u44 Z2177 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z749 71),Z4050,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1475,Z2424,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3732,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z4161,Z947,Z947⟩,Z1603,Z2674⟩,⟨⟨Z436,(R Z3915 u100 100),Z436,Z436⟩,Z1125,(R u37 Z1913 37),Z2843⟩,⟨⟨Z638,Z3993,Z638,Z638⟩,(R u57 Z1253 57),(R u37 Z2278 37),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z788,Z4071,Z788,Z788⟩,Z1502,(R Z2485 u128 128),Z3386⟩⟩,⟨⟨⟨Z284,Z3784,Z284,Z284⟩,(R Z992 u28 28),Z1644,Z2748⟩,⟨⟨Z493,Z3937,Z493,Z493⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),(R Z2907 u128 128)⟩,⟨⟨Z678,Z4013,Z678,Z678⟩,Z1358,Z2343,(R u121 Z3149 121)⟩,⟨⟨Z811,Z4093,Z811,Z811⟩,Z1518,(R Z2563 u58 58),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,Z4119,Z879,Z879⟩,Z1557,Z2627⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3868,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1028,Z1731,Z2788⟩,⟨⟨(R u44 Z559 44),Z3959,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1202,(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z716 7),Z4036,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1425,Z2379,Z3237⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z915 u90 90),Z4146,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1585,Z2654⟩,⟨⟨(R u71 Z370 71),Z3899,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1075 u69 69),(R u101 Z1890 101),Z2806⟩,⟨⟨Z602,Z3980,Z602,Z602⟩,Z1226,(R Z2220 u108 108),(R u57 Z3010 57)⟩,⟨⟨Z761,Z4057,Z761,Z761⟩,Z1485,Z2435,Z3325⟩⟩,⟨⟨⟨Z154,Z3755,Z154,Z154⟩,Z956,Z1608,(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z452,Z3923,Z452,Z452⟩,Z1129,(R u101 Z1935 101),Z2856⟩,⟨⟨(R Z649 u69 69),Z3998,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1279 121),(R u101 Z2307 101),(R u57 Z3110 57)⟩,⟨⟨Z795,Z4075,Z795,Z795⟩,Z1506,(R u57 Z2490 57),Z3412⟩⟩,⟨⟨⟨Z291,Z3820,Z291,Z291⟩,Z999,(R Z1655 u128 128),Z2762⟩,⟨⟨Z520,Z3941,Z520,Z520⟩,(R u71 Z1171 71),Z2028,(R Z2911 u128 128)⟩,⟨⟨Z683,(R Z4018 u90 90),Z683,Z683⟩,(R Z1364 u28 28),(R u106 Z2356 106),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z840 65),Z4099,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1529,Z2573,Z3506⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z884,Z4123,Z884,Z884⟩,Z1562,Z2641⟩,⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),(R u106 Z1758 106),Z2793⟩,⟨⟨Z577,Z3964,Z577,Z577⟩,Z1210,(R u106 Z2161 106),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z733 71),Z4040,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1442 u90 90) u124 124),Z2408,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨Z922,Z4151,Z922,Z922⟩,Z1590,Z2659⟩,⟨⟨(R u1 Z392 1),(R Z3904 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1097,(R u101 Z1896 101),Z2829⟩,⟨⟨(R Z620 u5 5),Z3984,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1232,(R u60 (R u44 Z2229 44) 60),(R u57 Z3014 57)⟩,⟨⟨Z772,Z4061,Z772,Z772⟩,Z1494,(R Z2459 u64 64),Z3333⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,Z966,(R (R Z1629 u28 28) u64 64),(R u37 Z2710 37)⟩,⟨⟨Z467,Z3927,Z467,Z467⟩,(R u7 Z1139 7),(R u101 Z1939 101),Z2872⟩,⟨⟨Z653,Z4002,Z653,Z653⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨Z799,(R Z4080 u100 100),Z799,Z799⟩,Z1510,(R u121 Z2519 121),Z3446⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1008,Z1659,Z2768⟩,⟨⟨Z526,Z3945,Z526,Z526⟩,Z1177,Z2053,(R u57 Z2923 57)⟩,⟨⟨Z696,(R (R Z4022 u90 90) u100 100),Z696,Z696⟩,Z1369,(R u106 Z2362 106),(R Z3205 u128 128)⟩,⟨⟨(R u65 Z849 65),(R Z4103 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1536,Z2588,Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470572 ok2470572)
