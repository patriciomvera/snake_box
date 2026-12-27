import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1798905 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 125905692565637) (lf 14027432133) (lf 141304157569216)) (node (lf 11678236816) (lf 4228243495) (lf 68725987057741) (lf 3178821)) (node (lf 10330428900450345598984) (lf 3825639465) (lf 129757943210148) (lf 138548935098396)) (node (lf 53330676293657) (lf 106115691421857) (lf 132507057873069) (lf 53330676293657))) (node (node (lf 13221568645) (lf 89464347826477860678582308) (lf 12396644407632368042000) (lf 3211529)) (node (lf 1543675923) (lf 62126769446959) (lf 123709890928797) (lf 3424597)) (node (lf 14698111123) (lf 35738221912093) (lf 860233) (lf 138551351017536)) (node (lf 106113677861009) (lf 55530236715013) (lf 1957999) (lf 106113677861009))) (node (node (lf 9740205143287027277828) (lf 1044931881915957384) (lf 1531270608053633044) (lf 3375385)) (node (lf 29139004465157) (lf 132504104607919) (lf 14967062686) (lf 3359079)) (node (lf 121508719763613) (lf 16980091053) (lf 131957033566408) (lf 121508719763613)) (node (lf 24741763391523) (lf 598087) (lf 9445818463007429755056) (lf 24741763391523))) (node (node (lf 42334217805837) (lf 97318390292645) (lf 123709622395033) (lf 3522861)) (node (lf 99516339626117) (lf 11363464596172608782372) (lf 827491) (lf 3449251)) (node (lf 12819112095) (lf 12953575583) (lf 59930565189677) (lf 12819112095)) (node (lf 88255274378863047984037892) (lf 745549) (lf 1711436586065690716) (lf 88255274378863047984037892)))) (node (node (node (lf 10872832132) (lf 8412526040113556504708) (lf 15906480325) (lf 3195139)) (node (lf 3288473609) (lf 12819243183) (lf 51132995575837) (lf 3457353)) (node (lf 87971199090824) (lf 4362543129) (lf 1612349146718289990) (lf 125355600674856)) (node (lf 88521357631641) (lf 141300197728433) (lf 139104396091621) (lf 88521357631641))) (node (node (lf 13221666949) (lf 97318121824421) (lf 123709085524113) (lf 3244301)) (node (lf 1220629) (lf 35737416605713) (lf 139103053717709) (lf 3277149)) (node (lf 51129505521685) (lf 68723570810925) (lf 62129454227497) (lf 1835104)) (node (lf 7084274890716363292816) (lf 11953940561512800755716) (lf 1648379043718709294) (lf 7084274890716363292816))) (node (node (lf 92919001325701) (lf 11611234467) (lf 120960776315076) (lf 3440925)) (node (lf 86321931657363) (lf 106114751766673) (lf 1585320401457348688) (lf 3285391)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 7449976939) (lf 8117414157133615939724)) (node (lf 55528357404707) (lf 12101532530700077023300) (lf 811091) (lf 55528357404707))) (node (node (lf 95118293082253) (lf 130303739125925) (lf 6376087579) (lf 3424565)) (node (lf 7822122132367603810436) (lf 11363464596172608667668) (lf 811043) (lf 3187075)) (node (lf 35736342749213) (lf 1564831) (lf 62129722662957) (lf 35736342749213)) (node (lf 125905424130211) (lf 1925339) (lf 1711436585126035516) (lf 125905424130211)))) (node (node (node (lf 4630585349) (lf 3154452519) (lf 8707854109071898083468) (lf 3285391)) (node (lf 10805715085) (lf 16040583343) (lf 123709890978005) (lf 3244363)) (node (lf 118757994471560) (lf 12752224426) (lf 1908841) (lf 125355869110316)) (node (lf 123705863954585) (lf 9445602264933595480224) (lf 132507057627309) (lf 123705863954585))) (node (node (lf 22541666164741) (lf 128104984289447) (lf 6107603027) (lf 3244303)) (node (lf 29139004465171) (lf 62125695639569) (lf 9298167940976811344076) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 12953559221) (lf 7584161865) (lf 138554572243056)) (node (lf 8265006124671490523280) (lf 117111478853765) (lf 1974385) (lf 8265006124671490523280))) (node (node (lf 110511187435657) (lf 1053937981860438178) (lf 990910679573102740) (lf 3326245)) (node (lf 117108525670547) (lf 132504104607913) (lf 1585320401457250336) (lf 3441009)) (node (lf 4228128799) (lf 103915996946589) (lf 16040960235) (lf 4228128799)) (node (lf 55528357437477) (lf 128106595131529) (lf 3080296) (lf 55528357437477))) (node (node (lf 918820095555379332) (lf 8707709976289488486540) (lf 53332555817045) (lf 3326269)) (node (lf 2080579607) (lf 12617949332) (lf 13134568226422340206660) (lf 3441021)) (node (lf 18143888220177) (lf 35738356260897) (lf 68726792429645) (lf 18143888220177)) (node (lf 99517413531813) (lf 6241787981) (lf 140754468700348) (lf 99517413531813)))) (node (node (node (lf 4630814725) (lf 11745419427) (lf 62128917192781) (lf 3482023)) (node (lf 11879587985) (lf 35737416622125) (lf 121510733455517) (lf 3178833)) (node (lf 10671595675) (lf 1548349) (lf 7047258153) (lf 131953475846196)) (node (lf 123705863938201) (lf 46734412161093) (lf 139104127393965) (lf 123705863938201))) (node (node (lf 40133852274697) (lf 792726454291169416) (lf 1744981) (lf 3178773)) (node (lf 46731190542357) (lf 106114751783085) (lf 9298167940976408625308) (lf 3424613)) (node (lf 121506840682651) (lf 12685058221) (lf 132506789388489) (lf 121506840682651)) (node (lf 11476967587) (lf 125908377182341) (lf 13577312605488242360368) (lf 11476967587))) (node (node (lf 900803498022609028) (lf 59927477723173) (lf 188022797156374) (lf 3408169)) (node (lf 117108525703317) (lf 8855301943827497287824) (lf 141302345474209) (lf 3252619)) (node (lf 4228112407) (lf 1564735) (lf 62129722712165) (lf 4228112407)) (node (lf 29140078338053) (lf 972891882211803272) (lf 25233784888) (lf 29140078338053))) (node (node (lf 148437157003280) (lf 3288719399) (lf 68725718605853) (lf 3440961)) (node (lf 18143619768329) (lf 35737953542185) (lf 13134568226422339960868) (lf 105563317338136)) (node (lf 53328528777233) (lf 11806208975238779568160) (lf 110016382146554406048989228) (lf 53328528777233)) (node (lf 125906229469349) (lf 7315497029) (lf 141304224686273) (lf 125906229469349))))) (node (node (node (node (lf 1204357) (lf 125906229436549) (lf 14832771277) (lf 141303352131776)) (node (lf 1187857) (lf 7449468967) (lf 53332555702301) (lf 3195205)) (node (lf 10330428900450345582600) (lf 3825639449) (lf 127558718357668) (lf 1277980)) (node (lf 53330676293649) (lf 141300197744829) (lf 139104127639781) (lf 53330676293649))) (node (node (lf 11074117765) (lf 89464347826474012186542088) (lf 12396716465226405969936) (lf 3227913)) (node (lf 3422740499) (lf 35737416605737) (lf 139103322218701) (lf 3473749)) (node (lf 981871590655615122) (lf 68723839311917) (lf 860201) (lf 1572928)) (node (lf 123705863905425) (lf 55531042086981) (lf 7584211051) (lf 123705863905425))) (node (node (lf 9740205152083120300036) (lf 1044931881915941000) (lf 1531274456545656852) (lf 3408153)) (node (lf 46732801187861) (lf 106114751766697) (lf 1843297) (lf 3457383)) (node (lf 121508719730837) (lf 16980091037) (lf 131957033566376) (lf 121508719730837)) (node (lf 29139809902627) (lf 1646665) (lf 1007715) (lf 29139809902627))) (node (node (lf 9887797112474236461060) (lf 103915728511147) (lf 123159866671304) (lf 3178801)) (node (lf 117108525670533) (lf 11363464596172608782356) (lf 7181475939) (lf 3473785)) (node (lf 12819095707) (lf 12953575599) (lf 68726792478765) (lf 12819095707)) (node (lf 88255274414891845003001860) (lf 181426532859980) (lf 1711436586065690684) (lf 88255274414891845003001860)))) (node (node (node (lf 1089541) (lf 1368103) (lf 13758931085) (lf 3227907)) (node (lf 5435957257) (lf 11745452199) (lf 68725718556701) (lf 3490121)) (node (lf 972865490711117960) (lf 3825541145) (lf 1612349146718289958) (lf 131952670539816)) (node (lf 106113677910173) (lf 869299194305052832) (lf 132507057823917) (lf 106113677910173))) (node (node (lf 13221798021) (lf 92919941079177) (lf 132505178546321) (lf 3326221)) (node (lf 15944596496403) (lf 62126769446957) (lf 121510330736797) (lf 3211615)) (node (lf 51131384602653) (lf 68723570810909) (lf 7047258185) (lf 131956697071716)) (node (lf 8265006124671624773784) (lf 11953940565911115702276) (lf 16108085482) (lf 8265006124671624773784))) (node (node (lf 110511187370117) (lf 15772000427) (lf 120960776315028) (lf 3522845)) (node (lf 99516071190675) (lf 132504104607917) (lf 12986944728738600452128) (lf 3309935)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 7315742819) (lf 8117414155484147122316)) (node (lf 55528894275619) (lf 12101532526851584983048) (lf 811059) (lf 55528894275619))) (node (node (lf 112710479126669) (lf 130304007577765) (lf 14967087323) (lf 3473717)) (node (lf 7822230220957683957892) (lf 103915996881045) (lf 1876069) (lf 3219847)) (node (lf 53328528793629) (lf 1581121) (lf 68727060930637) (lf 53328528793629)) (node (lf 99517413499043) (lf 15705260236) (lf 141304224653533) (lf 99517413499043)))) (node (node (node (lf 1409392645) (lf 1324083581899038754) (lf 1712209) (lf 3326211)) (node (lf 10805715081) (lf 8781505959783715651750) (lf 139103322218715) (lf 3260747)) (node (lf 972865490711117960) (lf 12752224410) (lf 7584161893) (lf 131952938975276)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 139104127590605) (lf 123708011454623))) (node (node (lf 40133852209157) (lf 128104447402121) (lf 5704933395) (lf 3260687)) (node (lf 46732801122323) (lf 62126769446929) (lf 8265136760400524181660) (lf 3490145)) (node (lf 88521223397525) (lf 12953559213) (lf 7584161833) (lf 1966192)) (node (lf 1335331) (lf 125907571875973) (lf 62129856946257) (lf 1335331))) (node (node (lf 110512261177481) (lf 1417261) (lf 188022797254726) (lf 3211559)) (node (lf 117110136283283) (lf 132503030800529) (lf 1585320401323032608) (lf 3457393)) (node (lf 6375612447) (lf 139100905971885) (lf 15906726059) (lf 6375612447)) (node (lf 29139809902597) (lf 119311039013001) (lf 25233784888) (lf 29139809902597))) (node (node (lf 918828891648401540) (lf 8707709974640019669132) (lf 68725987057755) (lf 3277119)) (node (lf 1252017190694215698) (lf 12148048020) (lf 13134568226422340206628) (lf 3506557)) (node (lf 35736342732825) (lf 35738356228129) (lf 68726792429613) (lf 35736342732825)) (node (lf 95119098552453) (lf 7315529805) (lf 139104060407996) (lf 95119098552453)))) (node (node (node (lf 9463472261) (lf 95668787273890) (lf 62128917192777) (lf 3514795)) (node (lf 14027202705) (lf 62125695688749) (lf 139103053766813) (lf 3211601)) (node (lf 10537361555) (lf 35738221977645) (lf 925801) (lf 1474612)) (node (lf 106113677893777) (lf 55530505183301) (lf 9298240007368016167116) (lf 106113677893777))) (node (node (lf 40134926016521) (lf 1044931881915957412) (lf 46734814781461) (lf 3211543)) (node (lf 29138736029701) (lf 132503030849709) (lf 6510338139) (lf 3457381)) (node (lf 121506572230805) (lf 12685058205) (lf 132506789388457) (lf 121506572230805)) (node (lf 11476983971) (lf 954875284611965060) (lf 13577312604388730732592) (lf 11476983971))) (node (node (lf 900812294115631236) (lf 90673421238059478307651620) (lf 123709622493385) (lf 3457321)) (node (lf 99516071190661) (lf 3557187619) (lf 141302345441441) (lf 3375481)) (node (lf 6375596055) (lf 174826577051678) (lf 68727060930667) (lf 6375596055)) (node (lf 55528894341157) (lf 1044949476249731208) (lf 8389615723) (lf 55528894341157))) (node (node (lf 1302673) (lf 4228259887) (lf 53332555767885) (lf 3473729)) (node (lf 18143619751945) (lf 35737953542169) (lf 128108474179749) (lf 1245208)) (node (lf 53330676293661) (lf 11806208975238511067168) (lf 110016824881924623630434348) (lf 53330676293661)) (node (lf 125905424130181) (lf 7315628109) (lf 141304224555201) (lf 125905424130181))))) (node (node (node (node (lf 1335429) (lf 8412490009117514285188) (lf 15906513101) (lf 3162371)) (node (lf 5435957261) (lf 7449600047) (lf 68725987057693) (lf 3227973)) (node (lf 88520954912905) (lf 35737953443865) (lf 129757741613220) (lf 98967321215016)) (node (lf 87046200935750735069642768) (lf 141300197744817) (lf 130307900350637) (lf 87046200935750735069642768))) (node (node (lf 13221601413) (lf 89464347826477860678582280) (lf 132506252353741) (lf 3293449)) (node (lf 10403094675) (lf 26941055115281) (lf 123709890863261) (lf 3490133)) (node (lf 1286173) (lf 68723839311901) (lf 7584161893) (lf 1638472)) (node (lf 123708011454617) (lf 55531042021381) (lf 62129856929839) (lf 123708011454617))) (node (node (lf 84122371432581) (lf 1400875) (lf 121510599237829) (lf 3490073)) (node (lf 46732801122309) (lf 97318390276241) (lf 53332690051153) (lf 3309933)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 131957033337000) (lf 6936696433977169445004)) (node (lf 55528088969251) (lf 57729796874309) (lf 1007699) (lf 55528088969251))) (node (node (lf 9887797121270329483268) (lf 97318390292621) (lf 1794139) (lf 3244337)) (node (lf 117110136348821) (lf 11363446580124630417428) (lf 6778806307) (lf 3506553)) (node (lf 1318945) (lf 12953575583) (lf 68727060930661) (lf 1318945)) (node (lf 95119098552483) (lf 1794253) (lf 1711436586065559612) (lf 95119098552483)))) (node (node (node (lf 1409359877) (lf 25841275035683) (lf 15906611405) (lf 3252619)) (node (lf 3288604689) (lf 12819226795) (lf 68725718491165) (lf 3162443)) (node (lf 118757994471572) (lf 12819194011) (lf 1612345847780524070) (lf 138549740404776)) (node (lf 123705863954589) (lf 1153027620231151792) (lf 139104396091597) (lf 123705863954589))) (node (node (lf 7231862348606289805445) (lf 128104447402149) (lf 132506252353681) (lf 3162383)) (node (lf 29138736029715) (lf 35737416572945) (lf 139103053717661) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 68723570745373) (lf 7047258153) (lf 138553766936676)) (node (lf 8265006124671624773776) (lf 117111747322053) (lf 16108085422) (lf 8265006124671624773776))) (node (node (lf 110512261111941) (lf 15772016811) (lf 118761551593620) (lf 3178785)) (node (lf 117108257235091) (lf 132503030833297) (lf 1585320401457348640) (lf 3342703)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 7449960547) (lf 8117414157133615890572)) (node (lf 29140078370853) (lf 12101532530700077023240) (lf 679987) (lf 29140078370853))) (node (node (lf 95118293049477) (lf 6936768500368374268044) (lf 14832853147) (lf 3506485)) (node (lf 17044108140563) (lf 103366241058964) (lf 59930430971941) (lf 3391869)) (node (lf 35736342749209) (lf 35738356260921) (lf 68727060930605) (lf 35736342749209)) (node (lf 125905692565667) (lf 1679437) (lf 140754468831452) (lf 125905692565667)))) (node (node (node (lf 2483134469) (lf 11342766243) (lf 53331750395977) (lf 3416479)) (node (lf 11879456905) (lf 1450033) (lf 123709890977949) (lf 3293515)) (node (lf 1269787) (lf 12617859226) (lf 860261) (lf 1409068)) (node (lf 88521223381137) (lf 1153027620096835744) (lf 139104127590573) (lf 88521223381137))) (node (node (lf 40134925950981) (lf 128104447385737) (lf 745555) (lf 3293455)) (node (lf 15944596496389) (lf 91882494582086001678942224) (lf 9298167940976811344028) (lf 3514795)) (node (lf 88521223397517) (lf 12953559197) (lf 62129453998121) (lf 2064508)) (node (lf 2617548835) (lf 125908377247941) (lf 13577312605488510992432) (lf 2617548835))) (node (node (lf 110512261243017) (lf 59926672416805) (lf 188022797254678) (lf 3309863)) (node (lf 86321931657349) (lf 132504104607889) (lf 123709890961617) (lf 3482023)) (node (lf 4228112411) (lf 139100905971869) (lf 130857723322538) (lf 4228112411)) (node (lf 55528894308389) (lf 128107668906121) (lf 3080248) (lf 55528894308389))) (node (node (lf 918828892453707908) (lf 8707709976289488437388) (lf 53332555816989) (lf 3350935)) (node (lf 1253401) (lf 103366241058964) (lf 13134550210374361710628) (lf 3539325)) (node (lf 53328528777241) (lf 35738356162593) (lf 59930162339885) (lf 53328528777241)) (node (lf 125905692598437) (lf 5436448781) (lf 1153060608667254972) (lf 125905692598437)))) (node (node (node (lf 10000343173) (lf 1384489) (lf 53331750363153) (lf 3547567)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 123709890928845) (lf 3244369)) (node (lf 14698127515) (lf 35738221977629) (lf 7584161865) (lf 125357211287616)) (node (lf 123705863938193) (lf 55531042054213) (lf 9298240007368016167084) (lf 123705863938193))) (node (node (lf 40134926082057) (lf 8560081976655523119240) (lf 1531274456545771588) (lf 3227927)) (node (lf 46730922074117) (lf 106114751783081) (lf 6510338079) (lf 3506533)) (node (lf 121506840682645) (lf 16980091061) (lf 128108474212521) (lf 121506840682645)) (node (lf 93469629776035) (lf 1026932878649892996) (lf 8892402629997261095088) (lf 93469629776035))) (node (node (lf 900812294652502148) (lf 90673421238059478307651596) (lf 123709622493337) (lf 3522857)) (node (lf 117108257235077) (lf 3557187603) (lf 9445746397715736690848) (lf 3408249)) (node (lf 6375858207) (lf 1581247) (lf 62129722712109) (lf 6375858207)) (node (lf 55528357404677) (lf 1044953874296242312) (lf 8389615707) (lf 55528357404677))) (node (node (lf 1433745) (lf 7449485359) (lf 68725987057749) (lf 3522881)) (node (lf 10330428900450345598996) (lf 4362543157) (lf 130307497435301) (lf 94568469331996)) (node (lf 35736342700049) (lf 11806208974138999439392) (lf 132507057873125) (lf 35736342700049)) (node (lf 99517413499013) (lf 6241755149) (lf 141303419248833) (lf 99517413499013))))) (node (node (node (node (lf 1335443) (lf 8412526037914533249156) (lf 14832738501) (lf 3187075)) (node (lf 2214731785) (lf 11879702699) (lf 68725718556749) (lf 3342661)) (node (lf 119307817394313) (lf 4362543145) (lf 1062977070777794724) (lf 105564391079976)) (node (lf 87046201075363972919820304) (lf 141300197744801) (lf 139104127639725) (lf 87046201075363972919820304))) (node (node (lf 11074183301) (lf 89464347826477860678565896) (lf 132506252353737) (lf 3178765)) (node (lf 10335977619) (lf 62125695672361) (lf 139103322218653) (lf 3359063)) (node (lf 33537319477269) (lf 33538661785629) (lf 62129454227529) (lf 1736788)) (node (lf 123708011454609) (lf 11953868503918762827780) (lf 7584210991) (lf 123708011454609))) (node (node (lf 92918464454789) (lf 11745468587) (lf 121510330671253) (lf 3522841)) (node (lf 83418980732527781374738436) (lf 132503030833321) (lf 53332555735073) (lf 3211631)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 1925227) (lf 8117414157133615939732)) (node (lf 29140078338083) (lf 44535120437257) (lf 1007667) (lf 29140078338083))) (node (node (lf 95117487743109) (lf 103915460059301) (lf 6376104027) (lf 3391797)) (node (lf 117110136283269) (lf 11363464594523139899412) (lf 876643) (lf 3539321)) (node (lf 18144022470681) (lf 1564847) (lf 62129722662989) (lf 18144022470681)) (node (lf 99517145063587) (lf 1925325) (lf 14020088513050138345532) (lf 99517145063587)))) (node (node (node (lf 2483101701) (lf 2751782947) (lf 14832738445) (lf 3260675)) (node (lf 5436219409) (lf 16040452263) (lf 105180088500219139439820828) (lf 3195211)) (node (lf 118757524668552) (lf 104466222497946) (lf 1612349146718060582) (lf 1376296)) (node (lf 106113677910169) (lf 1153027620231151776) (lf 139104396091565) (lf 106113677910169))) (node (node (lf 1122313) (lf 97318121824393) (lf 696403) (lf 3211535)) (node (lf 46730922074131) (lf 62126769446953) (lf 139103053652125) (lf 3408225)) (node (lf 85837127663781805736280076) (lf 11658630518499183001628) (lf 57731139051561) (lf 1867876)) (node (lf 8265006124671624741008) (lf 125908377215173) (lf 16040935598) (lf 8265006124671624741008))) (node (node (lf 92919001391241) (lf 15771984035) (lf 120960574849172) (lf 3178789)) (node (lf 99516339626131) (lf 106114751733905) (lf 12986944728738600452128) (lf 3408241)) (node (lf 1302559) (lf 139101174472861) (lf 8255299691) (lf 1302559)) (node (lf 24741763391493) (lf 12101532530700077006856) (lf 1666398938913718322) (lf 24741763391493))) (node (node (lf 112711552966797) (lf 8707709976289488486564) (lf 1810525) (lf 3522869)) (node (lf 1677910035) (lf 12617949348) (lf 59930162274341) (lf 3416479)) (node (lf 53330676293663) (lf 35738356260913) (lf 62129722466349) (lf 53330676293663)) (node (lf 125906229436579) (lf 5436448837) (lf 140754468831420) (lf 125906229436579)))) (node (node (node (lf 4630683653) (lf 11745435815) (lf 62127843418185) (lf 3449251)) (node (lf 14026940553) (lf 26941189365801) (lf 139103053766869) (lf 3342667)) (node (lf 87421711769747) (lf 12752076954) (lf 7047258185) (lf 125356405981236)) (node (lf 106113677893785) (lf 1613893) (lf 130307497500845) (lf 106113677893785))) (node (node (lf 22541666230281) (lf 128104984289417) (lf 679955) (lf 3326223)) (node (lf 29139004497941) (lf 97318524526761) (lf 9298154428528259072156) (lf 3391845)) (node (lf 103914654638235) (lf 16980123837) (lf 7047028777) (lf 103914654638235)) (node (lf 11208532131) (lf 117111747289221) (lf 13577312605488510795824) (lf 11208532131))) (node (node (lf 756688309946753156) (lf 59926672416781) (lf 188021991850006) (lf 3326247)) (node (lf 99516339658901) (lf 8855301943827497320592) (lf 141302345474265) (lf 3359091)) (node (lf 6375596059) (lf 139100905906333) (lf 1941613) (lf 6375596059)) (node (lf 55528088969221) (lf 1044953874766045380) (lf 25233784888) (lf 55528088969221))) (node (node (lf 385041) (lf 1433647) (lf 68725718605909) (lf 3408193)) (node (lf 18143619768341) (lf 1556646) (lf 13134568224772871192612) (lf 3383707)) (node (lf 35736342732817) (lf 11806208975238779568176) (lf 68726792233005) (lf 35736342732817)) (node (lf 99517145063557) (lf 6241755205) (lf 141304224686305) (lf 99517145063557)))) (node (node (node (lf 11074084997) (lf 26940786647049) (lf 62128917192721) (lf 3178761)) (node (lf 1204243) (lf 62125695688745) (lf 139103322218709) (lf 3391829)) (node (lf 10671579283) (lf 68723839311925) (lf 7584161833) (lf 131954281152576)) (node (lf 123708011454621) (lf 46734143692805) (lf 9298240007367613317292) (lf 123708011454621))) (node (node (lf 9740061028098951421956) (lf 1044928033423917192) (lf 1531274456545771540) (lf 3277079)) (node (lf 46732801155093) (lf 132503030849705) (lf 1576312652513886238) (lf 3539301)) (node (lf 121506840682637) (lf 12684992669) (lf 132506789159081) (lf 121506840682637)) (node (lf 1351717) (lf 1026937276964839556) (lf 9445818464106941382832) (lf 1351717))) (node (node (lf 900812294652559497) (lf 90673421238059478307602444) (lf 119311307448473) (lf 3457325)) (node (lf 117110136316053) (lf 1482805) (lf 9445746396616225063072) (lf 3424633)) (node (lf 10805829787) (lf 12953575599) (lf 68726792478821) (lf 10805829787)) (node (lf 55528894275589) (lf 1044953874766045320) (lf 2072701) (lf 55528894275589))) (node (node (lf 1433759) (lf 4228243499) (lf 53332555767837) (lf 3547567)) (node (lf 10330428896601853558792) (lf 31339638497305) (lf 129757943210180) (lf 105563585773596)) (node (lf 53328528744465) (lf 106115691421873) (lf 139104396091627) (lf 53328528744465)) (node (lf 125906229502117) (lf 7315496973) (lf 141304157569248) (lf 125906229502117))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1caa39bc2ab06ed 0x112239cc5150a36 0x12ec266473b875e 0x134a39fc4750e7b) (w 0x223a0c4190906 0x7dc00441b98372 0x634040474383ce 0xc341384745833a)) (q (w 0x1ba4331430d867e 0x1bbc33346638c5a 0x1b723a4c6dd0e8f 0x1d36376874b8dde) (w 0x19a23a7c5e30ba6 0x1b6434847518c2e 0x1d4e00083e30c16 0x19f23aac6ef0d3d))) (q (q (w 0x1b5435d47578c3a 0x182a3acc4f30cd6 0x18ba305c0010c1a 0x403c86090dd6) (w 0x1b7c37086788c1b 0x175c3aec3790eb7 0xc00382048ebf 0x1b0637b86c0840b)) (q (w 0x1a923b0c6ef0dd9 0x1d4437846a58c36 0x162c0ff85008ec7 0x175c30e86e68ecb) (w 0x2023b4c66f0ecf 0xb823b5c193034e 0x1a404e476d83b6 0x1dc60e682e08edf)))) (q (q (q (w 0x9d23b9c4850999 0x39417a477580d2 0x173e36b85ce8eef 0x179236bc1a30101) (w 0x33422547798916 0x1df6352866c8ef7 0x199c3bfc6ef0c85 0x1e0e30e866e8f03)) (q (w 0x1e16252849507d5 0xdf23c3c4ad0be5 0x1b8436f478982e6 0x1e36182837a8f17) (w 0x1e3e23f817b0999 0x37c3c8c34905e1 0x1e5619e82f08f27 0xbc23cbc33d05dd))) (q (q (w 0x1bbc357479981a6 0x1aca357c4cd0dda 0x12b42f846b38d6a 0x18bc375868e8f37) (w 0xbc23cec07907c6 0x694088479f81be 0x1b8435c47a188c2 0x1e8e28d85d28d73)) (q (w 0x1b723d2c5150ba5 0x1ea622087a78eaa 0x1eae22f80cd021d 0x17ba3d6c7470ced) (w 0x1e9c2eb47af8b2a 0x1ece06582f08f63 0x19f23dac47f0885 0x1d6c1bd467d8ece))))) (q (q (q (q (w 0x1ede21784408ecf 0x185e26986170d61 0xf7c1ee8401077d 0x10062c785ee877f) (w 0x1ed20f3c1e705dd 0x1bbc35b47b18f62 0x16ec27c86cf0f6b 0x1ee615e80808d9f)) (q (w 0x197a3ddc74b0d6d 0x1874325465f8daa 0xaf410b82408c97 0xd8e1b182f68f7b) (w 0x1efe14481610101 0xbda3e0c6b50de5 0x85c1b147c3842a 0x1aec36a86a286c7))) (q (q (w 0xd861b080808f8b 0x13d230dc61b0dc9 0x8e23e3c4e10a2a 0x1e0c17247c9842a) (w 0x1f3633e837c8f97 0x17423e7c75b06f9 0x185630a87d18dba 0x174c3e9c6190dc5)) (q (w 0xd4c17746bb8d76 0x1eb63d682e88fab 0x14023ebc1eb0fa9 0x7ac17a47d98b2a) (w 0x1f760f4823e8fb7 0x1102146c28d0101 0x6dc12147df8efa 0x1aec3e347e18482)))) (q (q (q (w 0x85c1b382f68fc7 0x1f9e1a185f08fcb 0xa323f4c2b70101 0xa36189831502c2) (w 0x85c17b47eb82be 0x1fbe1af83608fdb 0x1fc608c83690625 0x2023f9c2490629)) (q (w 0x14442e847f58232 0x1f3e3e785d48fef 0xc4a3fcc3670621 0x1a3c1f147fb8672) (w 0x1ff608d80a68d1f 0x1fd23ffc3af09fd 0x91c3fc47f5848e 0x1fe43f880808ff3))) (q (q (w 0x200e2e385e49003 0x1bc4350c6e10d41 0x201e29b85d8900b 0x22e1e5808b0791) (w 0x13c2404c42f08a9 0xdea405c5490a9a 0x6c2406c089010e 0x178a0d5c1ab00f6)) (q (w 0x1bac30441b18ec6 0x203e27084f28ec7 0x181e303868d07c5 0xb0616a82c10101) (w 0x13fa16ac5210bb1 0xafc040468d8afa 0x7ec1dc8502857f 0x204e1a485f09023)))))) (q (q (q (q (q (w 0x31c30286e90c71 0x26404040c78002 0x18cc36486728c73 0xbba40ac07906b6) (w 0x11b409148178662 0xca41704819814a 0x20761ae83129037 0xba2353c6f70d4d)) (q (w 0x125c227481f817e 0x208e3a482e09043 0x209627985c30bc5 0x1b5a413c74905c5) (w 0x92c13946d78322 0x25404048298682 0x1d0c11f823b0512 0x20ae1d98502812b))) (q (q (w 0x1b94416c6b50c89 0x20c62ec80fd105f 0x1a4a419c06f04e9 0x1aa4308c3e30c22) (w 0x1aa60e782268d27 0x175241ac8270bb1 0x2fc2204827904e 0x20e601e8102906f)) (q (w 0xe74221483b82ea 0x20fe1ce87b6907b 0x210627a85c90881 0x882421c18101f9) (w 0x149c27c48458416 0x13842784847873a 0x19663da86589093 0xde23bfc77f0d3d)))) (q (q (q (w 0x1a441f1484b82e6 0x213636e85d68d23 0x20ea427c41b09a5 0x7fc17a48518172) (w 0x21560fc82ee90a7 0x10fa42bc5690e65 0x216621785d70f4e 0x20ca42dc17b0f99)) (q (w 0x1ba4316485d8b32 0x196a42fc0790d32 0x1f4c32d46198c32 0x1f4e03782728cb7) (w 0x40a411c8230bad 0x18bc03c48618f02 0x218e17d87228c5f 0x219615583090f99))) (q (q (w 0x40c30ec61d0c8d 0x39438148678dce 0x21ae13a871490d3 0xbba3e0c7c10c89) (w 0x5d4269486d868a 0x198e331807890df 0x21c616482b90101 0xc3a439c3c10a19)) (q (w 0x82c11248758232 0x179c402843e90ef 0x21ee2e6843e90f3 0x199c34f887d85ca) (w 0x21fe20d83ce8ccf 0xba2440c39d1091 0x171421f488385f6 0x21de0178876910b))))) (q (q (q (q (w 0x1d4a443c47d087d 0x162444c4e709d2 0x2021e8c02107a2 0x66c445c18b06c6) (w 0xc0c05f8102911b 0x176430b86de911f 0x2dc08146178836 0xe0417b48918606)) (q (w 0xcec381438185da 0x155c2b9886a9127 0x17742ed875290d7 0x13c42f181cb0736) (w 0x138418f886b101e 0x225e256844e912b 0x1adc44b88950e69 0x1b7437086ef0de2))) (q (q (w 0x14ec39785d70dbe 0xfb41f546b78a22 0x176c0a583e3023a 0x178c34b846f0bba) (w 0x155c2a986750bd2 0x1e413a826d0c6e 0xa8415981590e2a 0xc7c1be837910ca)) (q (w 0x1b7c37086f10cf2 0x1cd21f6c3030bb2 0x1adc39983ed112e 0xc0c392851102ca) (w 0x50422746b78df6 0x222c39146b78d6e 0x1c9c38180ad0d6e 0x223c44881030202)))) (q (q (q (w 0x1ade37d81650606 0x1adc445c2f30e35 0x2c00f801b046e 0xf44017805900be) (w 0xe0439146b78126 0xe0618183090e36 0x50439a83ed0e45 0x1144256888d027e)) (q (w 0x223c44887270e06 0xe0408082f30e36 0x8dc119853f0e66 0x14440b2802f046a) (w 0x1134393413f87aa 0x1f3211ac165111e 0x8d444542378546 0xf5409f8057003e))) (q (q (w 0xf4401786fb0d6e 0xd8417b413f8126 0xc24119872306c6 0x2a400e810300ae) (w 0x59401786fb027e 0x20142f2413f8126 0x8ac40b4235910e 0xd8c040816105ee)) (q (w 0x40c02b83090e46 0xbc37d80a9003a 0xbca1b0c09302ca 0x5841c0c2f70456) (w 0x24c1b183d18102 0xbc409b80a687db 0x1fb410b81a9012a 0x24c1f683d100fe))))))) (q (q (q (q (q (q (w 0x4de3ae85d4812b 0x4fc049809500ad 0x15943a7409586c2 0x1d2c2ea41a98a4a) (w 0xbb21f6c6ed07a3 0x7c17946b78676 0xf3204ac361012a 0xa8c38a4361883a)) (q (w 0xc641a9874b90b6 0x1c0c394872305e2 0x62436b818f0e1e 0x1fc04a8055020a) (w 0x175c373867f0c8e 0x1fb61a087148ebb 0x1ca4391885b0546 0x1b5c0c7870f0e06))) (q (q (w 0xc6403f80550312 0x222e1a18702900b 0xbc40286fb1122 0x1b9c33f864702ca) (w 0xc4c3ae871b0bae 0x1bea3aec15f02c2 0xbc05481050206 0x154387480582ca)) (q (w 0x1bea44ac6fb111b 0x8ac17748998606 0x1c6c391870f0692 0x226e18183090616) (w 0x63c38783070e45 0x226c37d889d80aa 0x1c3a44dc16105ee 0x8ac17b489f8a46)))) (q (q (q (w 0x1cbc39985890a02 0x228628885150a36 0x226c3ae8161113e 0x226e2ab85f28ebb) (w 0x1e06081878105c5 0x227e0ea8529044d 0xbca451c33905e9 0x200a452c0a70e86)) (q (w 0x12143c088910f82 0x1752453c0b70656 0x186e44886450c36 0x29c2ea882f1009) (w 0x57c0b087c30012 0x86c17b4805809a 0x24c4028057000a 0xc5a02bc16100fe))) (q (q (w 0x240b082f70376 0x12c0af8105014e 0xc0444a404b80ae 0x12e38d804b0606) (w 0x1a7c393842f110d 0x2a400486ef01a6 0x22943e186430e52 0x1c3c04a876b009a)) (q (w 0x1bec184830b0e46 0x57c0b0807f113a 0x12e025875d0e6a 0x2562ea882f0129) (w 0xf8a02bc04b00ad 0x176c1f983178d2e 0x179426986750bba 0x1bc435886370bd2))))) (q (q (q (q (w 0xab414e86e100f2 0x18de2ea87cf0dbe 0x1ca43918325090a 0x1b5c0c7870f0e06) (w 0x12c02b80550312 0x1fc0b2875d0e6a 0x186c38d404b829e 0xc240b2802f012a)) (q (w 0x22842eb40578df6 0x224432286b50dca 0x1b9416a461b805e 0x1c0a322c6450d6a) (w 0x64c391874500ae 0x1c8a02bc07f0322 0x24c3f54697863e 0x186c39a46d78632))) (q (q (w 0x186e0178303114e 0x186c38d833105d9 0x16402f801d003e 0x62c0c787030df6) (w 0x12c0b0809302ca 0x1cba02fc0570e52 0x17a42ab886b0a0e 0x1cd4227846f0282)) (q (w 0x4fc4478727112e 0x1b8433f86f10c8e 0x175414a86df0dce 0x6c04a871b0f9e) (w 0xc2400e801f0042 0xbc37d80590356 0x1b5c025809302ca 0x25602b805f0e46)))) (q (q (q (w 0x1cd42c7834104e9 0xc1c0a7846f0c6e 0xd4c061871a827f 0x163c03282750262) (w 0x18dc2698735082a 0x4fc228872708fe 0x192431686e90c4e 0x1ccc38a80790d62)) (q (w 0xa8c156829d0dc2 0x216c36f8295055e 0x1c3c18385370bb2 0x7c010801b0092) (w 0x209a00dc14f0016 0x1bbc34f80c310f6 0x22098c5d50dba 0x1c9a09fc7c3014e))) (q (q (w 0x4fc02d41418186 0x4140c487030036 0x17c3918095020e 0x59402b87290dae) (w 0x1c940af81610126 0x1df421f401b8096 0x15e3d3843c8097 0x1b4202fc6d90c45)) (q (w 0x1a1204ac6df0dc2 0x181400041058db2 0x6540a641078dd2 0x12ec229413f80d2) (w 0x200c413414f886a 0x6ae027810882c3 0x14c120461b832a 0x924136424185a6)))))) (q (q (q (q (q (w 0xfb4401462383ca 0x1bc40b04627904e 0x2fc18186690dc2 0x1a7a0b0c46f0652) (w 0xb8c2e6843f07a2 0xca405f830302c2 0x1734413416188de 0x191e1f685e48c6f)) (q (w 0x12d625c83e50969 0x16ea25cc5330ba5 0x10bc22b46498836 0x17942e2843c8cd3) (w 0x1bbc378869f0d0b 0x1ac636f86dd0dc2 0x17a2368c3350625 0x1a9c36d46d787da))) (q (q (w 0x1d7616787b88e8b 0x12e23b5c0c310b1 0x2a4086477d8602 0x1742402c42f087e) (w 0x1bbc36e882f8a36 0x11bc2b685e90dda 0x12d2435c7330652 0x2072448c197034a)) (q (w 0x42425a81430276 0x177c21c88910f42 0xe4a0a1c301111a 0x50c2ea47a186ba) (w 0xc043b841438df6 0xb9c0548108911b 0x1541688243037e 0x224429c888d0e1e)))) (q (q (q (w 0x17a42b986fb0e5e 0x19fc378866f1006 0x177c36f86e70dc2 0x10e40a1832908de) (w 0x225619a87028287 0xe2a30ac6150dd9 0x10fc1ae80c3112a 0x1bc434f85e50b8a)) (q (w 0x1b7c36e86e10dde 0x11bc16885210ba2 0x1bb62ef84391122 0x1bc433788031119) (w 0x1b7c37386e10cfe 0x1b7e1948301100e 0x1c9436f86ed0e1d 0x50c194846f0df6))) (q (q (w 0x1b7e217843e8287 0x58443581430e45 0x5862ab85068287 0x10ee2e4843b09e9) (w 0x15e21780570ba9 0x1dba370c0690289 0x11b4189442b8856 0x5143fa82708ddb)) (q (w 0x12d437684b1081e 0x1dbc20684b08edf 0x91c18744b18dda 0x12c409c818b0102) (w 0x18ca258c4b50696 0x92c3c246338d92 0x2043f78119061e 0x1dbe16482b90696))))) (q (q (q (q (w 0x1e431686e90c99 0x66c09e84b08c9b 0x10ee21d843c827b 0xc42258c52b0bad) (w 0x1b742ea45538aa6 0xf461e886668f0b 0xd2c1ae813d0715 0x1caa09ec5df0872)) (q (w 0xb24400466783aa 0xf4209ec34b027a 0x4f439143d1817e 0x1fd61ae82f6827b) (w 0xc423a6c74d0bc1 0x227619f886b8496 0xe2a450c0550225 0xd2c0cf88a586ba))) (q (q (w 0x4f609e87230ede 0xe2a3b7c6dd0fed 0xe32453c35d0666 0x12d4199838b09b2) (w 0x13661ae85df0872 0x1c0c05f832b0c4d 0x103c13848a98df6 0x21ec17148ab881a)) (q (w 0x1bbc337869f10f7 0x19be37386dd0cfe 0x86c086800501d5 0xc4c17b84d7023e) (w 0xd740408333071e 0x10e425a82df1122 0xb2415c82c30bbe 0x226445440eb89b2)))) (q (q (q (w 0x4f439180eb08de 0x10aa075c1430e2a 0x924188413d80a2 0xb3415d80808287) (w 0x10ae37b85ce8577 0x20226bc11b0625 0x1ba432744d9858a 0x173e00081e10c0a)) (q (w 0x1efa302c5cb09e5 0x182400040998132 0xb6c0e9860a8c13 0x1d8c31d469f85ba) (w 0x18cc03c46ef8002 0x1bde45387228c67 0x203a3b1c8850bc9 0x161c41447bf8a2a))) (q (q (w 0x90629f82409053 0x185a368c35d0da1 0x184c00046178a62 0x630780008c27) (w 0x1e2307c63100f1 0x18d403c462d8c5a 0xf8e34a83e280f3 0x1b0a318c6d50d11)) (q (w 0x1b5436946358daa 0x1a2e35a868a8d13 0x1972330c67f0cc1 0x1ba4316465d8cfe) (w 0x19fe37586828c5b 0x1a3a304c6eb0c11 0x1b6431e46838dd6 0x636480008c7b)))))))) (q (q (q (q (q (q (q (w 0x1e2312c6ad0c49 0x1ab41f140798d5a 0x18ae33a862a87c7 0x195a328c6750ca1) (w 0x19d433846578cea 0x184e33a86128ce3 0xfaa33ac33f1001 0x782347c2710b02)) (q (w 0x182c32786910ae2 0x9403841e1820e 0x486090800880e3 0x1a42327c46d0629) (w 0x178c23c848d0bb6 0x21d404046958bd2 0x47c05346ad8fde 0xae416486ac8d6b))) (q (q (w 0xda418746ad8666 0xb7430546c38232 0x47436846c985b6 0xc44124821a8da3) (w 0x166c13a46d385ee 0xe2a2cdc3b90056 0xae436946d58586 0xd7419986d50716)) (q (w 0x79410a81bc8573 0xcfc3ba46d58492 0xa842ad879c8db3 0x1bae0e882268dd3) (w 0x140c28084090775 0x200615585ba8813 0x53243ac0cf05e1 0x7ac177489181c2)))) (q (q (q (w 0x22a605f82e2914f 0x89a456c433087d 0x17d2457c03d0a6a 0xe7442048b18b1e) (w 0x106c36748b38a5e 0x1d4a367c2a70ad2 0x10fa45ac0b3018a 0x13ca45bc0b908fe)) (q (w 0x1d5441e48b983a2 0x2e423f88510c86 0x108c303869890a3 0xe3c1b288709177) (w 0x173441b48bd872a 0x1af43c186a505ca 0x17ca35fc4f50d7e 0xbc08148bf8b06))) (q (q (w 0x10c4238843e9183 0x156427184f29187 0x231e21184d0918b 0x1a42464c3650581) (w 0x7f417648cb8ace 0x1a0a467c0e1119b 0x234646284f90746 0x10fa0c3c64d030d)) (q (w 0xdea469c43108ce 0x17ca46ac2ad02fa 0x1c5439788d78b2a 0x236e2fc873291b3) (w 0x4ac21f48dd8e46 0x10fc1fb844091bf 0x88427785b491c3 0x13be14f8281050a))))) (q (q (q (q (w 0x14cc15787670bb1 0x238e2ca872a8ecf 0x23961f883ef0885 0x1ccc473c5f70e51) (w 0x17ee2fd872891d3 0x182c31785a50d21 0x5ec1bc45a58c12 0x5e60bc84d291d7)) (q (w 0x1a42476c1c509e5 0x162438848ef8d92 0x163c47147118e26 0x238e15282268e27) (w 0x1082478c5890bd9 0x16ec141885f90be 0x159c34148f38b6a 0x1042462c8c511a2))) (q (q (w 0x6d411248d180de 0x1b401648f5844e 0xc40eb822691ef 0xeee1dd850491f3) (w 0x1aa247dc17d0c1d 0x23241c746a98062 0x1d6c1bb48c9872a 0x23b627288ec91fb)) (q (w 0x40c22180310751 0x1a4c24743a99072 0xab40be837c891f 0x23fe218843c8d27) (w 0x15e4480c3e30d89 0xe940eb88408af3 0x21b2420c7b50eaa 0xb2c37b490383fe)))) (q (q (q (w 0x1a44272860a920b 0x24262e4850c920f 0x882485c4e309e1 0x22486c28304fa) (w 0x22e2487c0e1019e 0xb243ba491189c6 0x10f41f784228eeb 0x244e0c0847d09a6)) (q (w 0xe3a48ac47d0c8d 0x153421549178fde 0x153615787888857 0x1e261a880cf05e9) (w 0x246637e88750011 0x246e27885c90879 0xbc248ec39d0a5e 0x15cc45c491f868e))) (q (q (w 0xb2c1a283949243 0x3c4077860c9247 0x24462b08910924b 0x2d601880b50205) (w 0xb9235fc1d50d7d 0x1afc2e585c90fbe 0xf6235fc2ff03aa 0x9c07447df872e)) (q (w 0x7c419c82ee924f 0xafe16982be9253 0xb92128c1bb04a1 0xa2c12842d383be) (w 0x16ec344867a84a3 0x4b400980648cf7 0x22ba009c469025e 0x3f2032c305055e)))))) (q (q (q (q (q (w 0x4b60b9843f0efe 0x10f2234c0bf0d7d 0xe5235fc4f10f8a 0xe323bfc19b059e) (w 0x245c3f7818b0f72 0x6043c6477f8efe 0x106c29a85b88f1b 0x11c423d88b48f73)) (q (w 0x11ee05b883a88e3 0x112a3e2c6c10a11 0x172428448b5892e 0x15662ac88ca922f) (w 0x1f52465c42f08a5 0x106c268492b83e2 0x24be438838c925b 0xbca498c32306ed))) (q (q (w 0x12f440a493381be 0x24de00b80c6926b 0x170c3a6c74d0ba1 0x24ee0ff82f29273) (w 0x1dca49ec0a101e5 0x1abc2f2493f82ea 0x10bc23e82348d5f 0xba434f82e2846b)) (q (w 0x25062ed85e28d3f 0x1ba615086e90f3a 0x8822adc55b1281 0x11a24a0c52903aa) (w 0x157c3484469873a 0x22a42e2804a9287 0x12e05f88030bca 0x1bc43c186a110f5)))) (q (q (q (w 0x12e05f804b0dea 0x13c44a2c5c30bc1 0x62c3f7892e928f 0x754407492f8336) (w 0x1814170480f8aca 0x1b2405682e29293 0x252e317860f0c12 0x220c17080bb0d91)) (q (w 0x253e2e184f0929b 0x1e7231ac6350d45 0x1a42351c4bd0976 0x178c1fd895188e6) (w 0x17742f249538bca 0x255e06c845092ab 0x256605780bd0c11 0x256e2af81c50ea5))) (q (q (w 0x25760c0847d0999 0x11624afc6ab097d 0x6041be49618782 0x176c2b185e292c7) (w 0x25960da82e08ac7 0x2024b3c5230ba5 0x17ca4b4c19b0316 0xad24b5c4af0b1a)) (q (w 0x72c305496d83b6 0x25b60ea896c92df 0x25c617085cb09e9 0x208a4b9c0b105c5) (w 0x25d62e5852d03aa 0x9f613e82790a15 0x1334047815d0c1d 0x20524bbc27b09a6))))) (q (q (q (q (w 0x1e2c2ea49798112 0x11fc098497b8cf2 0x13ca4bec31d05fa 0x200c170497f8f76) (w 0x260e32d82269303 0x1a060838681074d 0x2616110865b0bad 0x15cc40d85c70bc5)) (q (w 0x12344a1498783b6 0x200c30585e308f2 0x2c406085c705b6 0x250e19582e905c2) (w 0x189a23cc47912a9 0x12141958303016e 0x241e271890692ab 0x26262e5897f0bad))) (q (q (w 0x262e22085c909e1 0x26242ec87491035 0x178a4c6c57303b6 0xb924c7c5db0abe) (w 0x26460ea82dd015a 0x17824c9c3510eed 0x7bc1774995910a 0x18e60af8638932f)) (q (w 0x266615782f906ed 0xbec1bc499b863e 0xcac18e8720933b 0x136614484d8933f) (w 0x1b7a234c52f08d1 0x1bc43b149a18916 0x268e33687510d4a 0x2696086801d0221)))) (q (q (q (w 0x40a02dc05b0221 0x90a019c0bb0066 0x144c28549a780aa 0xd4417649a989c2) (w 0x218e431871a9357 0x26b6270851309e5 0x224d7c35d0719 0x25a24d8c44b01a6)) (q (w 0xbb2149c38b0526 0xcf418949b383ee 0x26de19d82f0936b 0x1d0a4d9c0e11365) (w 0x7ec12149b98f32 0x242648484569377 0xb1402381f30485 0x112c20383bc937b))) (q (q (w 0x1d843424407889a 0x1ae448d46858eaa 0x1ae62f386f10d42 0x1afe2e185c50d7d) (w 0x246e1cd83a10ea5 0x21ca4dfc98f12a5 0x52a439c51709c2 0x26b24e0c33f0236)) (q (w 0x1ef24d6c1db0ad2 0x8ea02cc07d00b2 0x85c15e8059003e 0x160c2f740598f7a) (w 0xebc29e84fe857b 0x1ef62ca827489ff 0x1a9c360891708ad 0x104409c8122922f))))))) (q (q (q (q (q (q (w 0x9841348313013a 0xc015801f04ce 0x161c2fa401f80ce 0xc142a6406786ae) (w 0x79c4d9800884cf 0xc7c025454d90ea 0xffc097404b88fa 0x106c28e83c887ff)) (q (w 0x270e2c385ee90eb 0x6b24e2c055021d 0x92c18a401b8036 0x36c0fb82f2938f) (w 0x272e054810e9393 0xe7428686350881 0x18d6270842f0782 0xc424e6c46b0981))) (q (q (w 0x122c09649cf848e 0x6ee0dd821a825b 0xc7c18d88d90e69 0x46c00449d18632) (w 0xcfc0a6814700da 0x1c6205807093a7 0x1c42205c0cd0d69 0x17ec39146b58e26)) (q (w 0x1c4e03d87ea8e23 0x22023bac34b0ee9 0xc1434947eb8a2e 0x220617f89908d27) (w 0x1d9a00dc0930035 0x147c4074093860e 0x203e1a5892e8ecf 0x1b3a012c0250b35)))) (q (q (q (w 0x14a427745358a6a 0x166e15986e889df 0x16762ce83e70b3d 0x14d2012c3b70049) (w 0x2e4096453583a2 0x167e24b85ec825b 0xc4a367c11d0295 0x14bc37546e9867e)) (q (w 0x196632c88468dd7 0x22e20c2c64d0309 0x182a326c4e10d76 0x26da35dc1d30386) (w 0x12042f4484781ae 0x25324c8c571125f 0x7540f0494d863e 0x26de08e831283c3))) (q (q (w 0x14024eac24704d9 0x1d5443e49d78afa 0x1d543b0899493b3 0x15cc1ce86b8932b) (w 0x1e603c86ca8d73 0x1b2e0bf80370201 0x5224edc06d04e9 0x1f2c37349dd823a)) (q (w 0x277e1ce898a8f97 0x264a3a6c47d0e99 0x129c2f849e183fe 0xd7e1af830e93c7) (w 0x22ba4f2c78b0971 0x196e29985d90cb6 0x2102057c0af1159 0x26241724841817a))))) (q (q (q (q (w 0xcfc08e87f2915b 0x22be1ab88d68fe7 0xb8a4f3c0c10d91 0x27a63a387611006) (w 0x51c0a5809100e5 0xd8601d836080e7 0x27ae2f7840d0be1 0x1c2a4f6c56509f1)) (q (w 0x1caa289c7090a26 0x144e28985190a3e 0x264a4f7c59707d5 0x164434749f183d6) (w 0x161c1f5468f84e2 0x12b42f989f38b32 0x27de3f989f5867e 0x27ba4fcc0690ce9))) (q (q (w 0xcfc18a49ef8b0a 0xaec34749fb8492 0xc540b189f90fe6 0x1a3e124833f0622) (w 0x19dc3da87670e5d 0x27bc13947679336 0x1d9c38d499b83da 0x1ccc4f7c7230ecf)) (q (w 0x174c3dd87be93fb 0x1c7c39582f913ff 0x1c3c39a89ef0e32 0x1e6c1ae83590a26) (w 0x12ac208472b867e 0x16b42aa83eb0823 0x1b743da84f5072e 0x1c84183896709c2)))) (q (q (q (w 0x1ab428985650e1a 0x58c14480810136 0x27ec347855704e2 0x1fcc12489f91336) (w 0x1d6c4cc4721867e 0xbe43adc31f12ce 0x1c5c39687090e3a 0x9c435683590e42)) (q (w 0x27e44cd89f10aae 0x1c2619f87f30492 0xbe418f88fd12cd 0x1c2c39887190e3e) (w 0x9c414a86ad0e12 0x266c1ac872b0aae 0x1e6c34787f30492 0x1c264f889f9067e))) (q (q (w 0x199e38586670e31 0x754396875b0e39 0x1c2e1ac871b0602 0xbf433ec67d06ed) (w 0x1c143868707063e 0x1ab433383590e16 0x1c240df826d052a 0x1fcc124899b0a26)) (q (w 0x27e419f879b0d1e 0x1364311451393e2 0xcfc4fd81630a26 0xd7430044d993f2) (w 0x13664fb84d90d1e 0x1fa2289c7bb0f8d 0x50a300c623058a 0x1a0226cc33f09b2)))))) (q (q (q (q (q (w 0x1cd21e3c011078e 0x199e138862393e6 0x1fcc12489f90d5a 0x1c263918707867e) (w 0x9244fc862304e5 0x1c3a311c33f0fe6 0x17ca385c62303ca 0x1a6c210470d895e)) (q (w 0x13d41d2839d0c12 0x130c17285cb05ba 0x19c0a686030152 0x129c30185ee80cf) (w 0x16d42dc856700ce 0x1b8c3c187b50d12 0x14cc2d886e70dba 0xc1c25c4067860e))) (q (q (w 0x1bbe377893c8e2f 0x1c5a38cc0c50166 0xfac2aa85a100ce 0xa2416c80830e1a) (w 0x1cd438d83110132 0x6fc38385b10366 0x188c0f5826b03ca 0x1fcc12489f9052a)) (q (w 0x1c9c384870b067e 0x27e44cd872f09b2 0x199c19f87f30492 0xcfc3f9824913f2) (w 0x19c347873280cf 0x41e083861e80cf 0x1bc43c186a110f9 0x2fc23e85e10dea)))) (q (q (q (w 0x9ae054899483cb 0x50c1ac81eb13dd 0x1fcc4cd806706d6 0x136619f89f90492) (w 0x266c26c82ef0ecd 0x27e4124814306b2 0x136603387f3067e 0x1c3a311c0d705d9)) (q (w 0xc5408c860109b2 0x1ccc19f89f90492 0x13663f983eb0b02 0xcfc0a1835d0e3d) (w 0x13643f983eb0b02 0xcfc1ae81428ccf 0x9244fc899b13de 0x1fcc0a1835900ce))) (q (q (w 0x1c8a333c667067e 0x7ac13686ad09b2 0x27e4124833f0cce 0xc5408c86010e1e) (w 0x136619f89f90492 0x155415d82890b59 0xc5408c84d904e2 0x9244fc83eb0286)) (q (w 0xa4a144c33f0fe6 0x27e4356826d036e 0xa4e1ae8249067e 0xa4c45389fd0e1d) (w 0x19c3f9899b0b56 0x1b0c300828907ce 0x19e19f89f90492 0xa4e15d859104e1))))) (q (q (q (q (w 0xa4c03383590285 0x9244fc82890d86 0x56407e4067867e 0xa8c0e6825a8513) (w 0xc240b987ce89b3 0x16b628a89fe8b57 0xbc2300c2a90f39 0x199e1a482ef124e)) (q (w 0x17d213cc2790445 0x1a3e174846f0632 0xbb2350c0e5123d 0x7cc4ed46c383e2) (w 0x40c00782e88e0f 0x17c30747098176 0x1e72386c0410e17 0xc744754717811e))) (q (q (w 0x1c7e0e682e88e3b 0x1a42390c0db05d9 0x49c46f472b8d76 0x1cb64f382e8824f) (w 0xe2a398c1d51159 0xc94133475b832e 0x15ac24685e884cf 0x1fa62b585e88ecf)) (q (w 0x114a2b5c56b125d 0xb0c37b47f38782 0x2b405d86128def 0x5e620f817890fb) (w 0x60c46fc2b306f9 0x1cde18d873691d7 0x20da47ec3410be5 0xfc42684927873a)))) (q (q (q (w 0x14a4279492f899a 0xe161c282f69337 0x276e22480290895 0x210e05f82fb1085) (w 0x13de27b839708a1 0x1bfa34bc6970e69 0x1c064cf8701063e 0x9b445580270299)) (q (w 0xca439a499f80de 0x1d6417049e78e2a 0x27be4bb83788eb3 0x17024f9c3570f5d) (w 0x258a4fbc2950826 0x1fe436949f98556 0x27f61ac82f693f7 0x4024ffc27b1295))) (q (q (w 0x129c3814a0182b2 0x203c45e4a038e52 0x281629987cc901f 0x2812422c84505ed) (w 0x276c0044a05855e 0xed61da83ea940f 0x1c92368c6d107d5 0x125c1f54a099072)) (q (w 0x140a254c4a91417 0x85c04043b5876a 0x283e1fb83c8941b 0x2052508c5830a09) (w 0x151c3ce4a1382ba 0x285e0288080942b 0x1f72022c0450225 0x65409e4113842a))))))))) (q (q (q (q (q (q (q (q (w 0xd042f7413d859a 0x1f660fa87d88fbb 0x20247bc0d511ed 0x141250cc1a1031e) (w 0x97a50dc3b90402 0x15be2b7806180c2 0x141250ec13d0ce9 0x1ac0a64a1f8b0a)) (q (w 0xd343d7406b895e 0xa601485029443 0xfe1e5808b007d 0x1c540f581fd0011) (w 0x288e0df82270546 0x20f2512c31d05d1 0xe743da87550876 0x138c27284708877))) (q (q (w 0x75427a843b1166 0x11c61ce87b50eaa 0x139617e83070e09 0x17c42f9858f0c05) (w 0x1cb639682e08e0b 0x24f407980a3104d 0x22ce1a088d6907b 0x289e16e80b1104d)) (q (w 0x183a396c6bb0e59 0x31a0b4c16902ee 0x209c17081d30386 0x1b9c3c185cd086e) (w 0x1e6a0e9c3010baa 0x30c36f479b86ae 0xc641764a2988fe 0x28b6151837c9457)))) (q (q (q (w 0xd4c38a8a2f860e 0xa8c1bb4a318632 0x1b840404a338636 0xc6c26c46e18236) (w 0x12b41ab870489b3 0x60c1088814946b 0x734517822102de 0x148c18d82a31466)) (q (w 0x44108870c946f 0x75444f89410f8e 0xabc049872f02de 0x4f4301873313e6) (w 0x19d41e180f50106 0x28dc38a86dd0f6a 0x175437387570cba 0x1c3625783ea827b))) (q (q (w 0x4f41ac835713f5 0x28dc38a8a3508c6 0x175437387570cba 0x4f6272871b0e1e) (w 0x1c9425e815912c1 0xab414e845f0c1e 0x1cb43e783790e4e 0x5ec18e897d144e)) (q (w 0x1d5c3c1813d0e06 0x175436d86e70d4e 0x4f6272871b0e1e 0x1ca2043c0870309) (w 0x1624301413d827a 0x5124a0c5f30be2 0x18fc07949618312 0x4f609e872293e7))))) (q (q (q (q (w 0x2cc41183f90e55 0x176c2ee80570bd2 0x11f44f485230b8e 0x1d8434b8735122a) (w 0x143a395c5d50dba 0xa741088377050a 0x12f441e863f0c66 0xf04229845706c2)) (q (w 0x148c0e9845f0e4a 0x3d439586970e4e 0x1b6c36086a7024a 0x1b9434586e70eae) (w 0x1c3c09e84e50baa 0x1cb44f7450f8e36 0x5ec242885b144e 0x1c3c39a87030a46))) (q (q (w 0x1b943ab87830d66 0x139438085d50dce 0x1ca409e850f0e36 0xa2c0dd413d8e46) (w 0x1d1c3aa887a8377 0x162c15d827489cb 0x2a451882f08577 0x1c0c0bd847f087e)) (q (w 0xab449a450f908e 0x1dcc3af837d04f6 0x211c381817b064a 0x143e217850f0e6a) (w 0x1d543738757027a 0x176437286b30dba 0x148c3918729060e 0x1d2c38147018e1e)))) (q (q (q (w 0xc64183884706a6 0xde414e89348e57 0x1c0c0bd885b0ee6 0xd843958735108e) (w 0xbc439283190782 0x1c04393845f01be 0x1b943ab868b0d66 0xc1c29185d90dce)) (q (w 0x1c3c3918729027a 0x1c0650682f6827b 0x1cae17e897b06ed 0x20243a5c7450ba9) (w 0x424024800890f7 0x186c3e187010312 0x1c041b480808e03 0x36430d87e50ffa))) (q (q (w 0x24560c480808e03 0x10fc11f87550edd 0x182432982128edf 0x245630d891493df) (w 0x1c524fdc1090fca 0x27ea4d6c733135a 0x9043014a0d80aa 0xda41a180810be2)) (q (w 0x1cd410a87c30fca 0x10fc443800908de 0x283405480d50192 0x10bc4be84630e06) (w 0x1b743aa813d0872 0x1c8c39482fd0baa 0x31c0da850c8483 0x1c0439348879112)))))) (q (q (q (q (q (w 0x30425e86ee8e03 0x13a4171845308ae 0x82c28685cb0b92 0x289c1bc835905ee) (w 0x1c04381817b063a 0x1e0c3ab86c101ea 0x1a9c1e085210dce 0x13a617e85d50db6)) (q (w 0x904393845f0e4a 0x9063918729027a 0x1b1e34186c70b51 0xa0c1cd85690ac2) (w 0x21cc28484f50f7e 0x1a9c36087b5029e 0x13842e886db0dba 0x7c40fc87150e5e))) (q (q (w 0xf0406f82f3037e 0x1ca439284630a42 0x185630a85e48ddf 0xfd42b485611175) (w 0x4bc3df84d30e7e 0x20c32587b50d66 0x6b437386dd0dca 0x145408a815f0ba2)) (q (w 0x1d0c38a872f014e 0xc640df81f103f2 0x1c0c23f82f105e6 0xf0c0848165108e) (w 0x1bbc22f872700aa 0x4f4120871b0e52 0x11fc10a876e822b 0x36c3a187030012)))) (q (q (q (w 0x45405480cb01ae 0x117c02a8727085e 0x1ca4120871b0dde 0xe5c43a4115827a) (w 0x90618d8a2c827b 0xfd631d820f0c11 0x28ba1d8c3b10059 0x1a0231dc17b0642)) (q (w 0x14e43ff46ef87f2 0x12b41ab85f28e03 0x1ffe18d871e8edf 0x28361d7853907ad) (w 0x28b627085191241 0x1cb639682dd12e5 0x1f3a4b0c11912c1 0x60e18382ad0306))) (q (q (w 0xc6c0e687ad1465 0x37c3ca47ad85f2 0x171c2e1875892e7 0x28c6064810e8eb3) (w 0x28ce1d7853d07b9 0x32c0874a3980aa 0x28f606f810e9477 0x101a318c6310dc5)) (q (w 0x12406f82f303f2 0x23da203ca3d00aa 0x28f61d988f78402 0x28fe02b84c50791) (w 0x222407983f50a19 0x1a5c23788d887eb 0x2cc413843f0632 0xe641cf83f505ba))))) (q (q (q (q (w 0x114c33484bd147e 0x1a9c1e08471029e 0x1b743aa86db0d82 0x28dc29186e50d16) (w 0x1754373865d0eae 0xe662178723060e 0xfd64be80670e05 0x11f439a835711b1)) (q (w 0x1f7a238c71508de 0x11c4269843d0826 0x24064810b02ca 0x1b743aa84eb147a) (w 0x11c638a86e50d66 0xe5c1ee8a1d0a85 0x11c439781d50f8e 0x1c0c36e87b507ea))) (q (q (w 0x1d5c51b871512fa 0xc1c2ea86e70cba 0xe64392842f0e46 0x19d21fac0f50e1e) (w 0xfd41cc872500a2 0x45407a8a370e2a 0x1754373865d0eae 0x25f4381870f060e)) (q (w 0x143a028c7230e52 0x1d5437387570a46 0x175437286b30dba 0x1ca41ccc70f060e) (w 0x14639180510e36 0x1b743aa89cb087d 0xba21fac42f0baa 0xc6c397847183b6)))) (q (q (q (w 0x1b541a187151282 0x27ec05480d50012 0xfd4237847d0e6a 0x175437387831462) (w 0x1ca44be870305fa 0xfd608a80510e46 0x18fc48a82770c65 0x10fc054893d021a)) (q (w 0xf3425e84c5083a 0x14841e084530cd2 0xfd401780550e4a 0x14408a80f5085e) (w 0x1b6c353897d0e06 0x1b9434586dd0eaa 0x1c8c39482fd0baa 0x107615587ce87eb))) (q (q (w 0x1c6a287c115021d 0x1fdc11f4543908e 0x243aa82150dba 0x143c05480db087e) (w 0x150c381847f085e 0x45451d87430e52 0x8fe1fa871b00a2 0x174436e87551009)) (q (w 0x15400d87250a42 0x150c381847f047e 0x1ca408a805107ea 0x19c3ff87148037) (w 0x6e00d872680a3 0x65431982770101 0x20f4085863f0312 0x74c2298457097a))))))) (q (q (q (q (q (q (w 0x49406c8a350d2e 0x6c21c811501ea 0x28dc38a86db0d4e 0x259c373865d0eae) (w 0x42e391872905f2 0x12f40c4c15908b1 0xde4396829d0c1e 0x1c0c0bd831d06fa)) (q (w 0x1c941e083610216 0x1d5c36d86a70a46 0x1b9434586e70f06 0x1c8c17c872912ce) (w 0x3641d7844c8217 0xb6c16e8936847f 0x7543e3882305d2 0x28d434b823f0e5e))) (q (q (w 0x10e408a80f5024a 0x1b743da85230036 0x19743ab8a370e2a 0xbe44b386e70f06) (w 0x42c11fc7230e52 0x120c25e88c687eb 0xa744bb869d0c1e 0xde4502872d0306)) (q (w 0x1c0c0bd831d06fa 0x42c1e183f508b3 0x1acc37387830eae 0xbe439489670dca) (w 0x221c170410b8e46 0x200c22b80a1002e 0x1a5c23781d313d2 0x36451a84510e6a)))) (q (q (q (w 0x10e408a80f5024a 0x1d8436085230036 0x1d5c51b87150dba 0x53c37387830cba) (w 0xbe44b386db0d4e 0x2861cb87290e46 0x25dc30784c50311 0xdf41bc872d053a)) (q (w 0x284381817b063a 0xd841e583cd082a 0x1b6c35385230782 0x1a2c37387830eae) (w 0x1ca44b386e50d66 0x1162050c72305f2 0xbc0508725047e 0x1d5c3c186b30216))) (q (q (w 0xbe44b386e70dca 0x1c6c39187290e1e 0x42e19c87148143 0xc1c18c885b0546) (w 0x1ca442387030a46 0x1c3c05080df05e2 0x1c92050c01b0e46 0x1ca421c84e9138a)) (q (w 0x28406c84070e36 0x62639181150036 0x101c38d843909d1 0x6fc3e441d38e4a) (w 0x33406e82e90012 0xa543c189c50152 0x1542ea87cf0dce 0x1ca40bd82fd03a6))))) (q (q (q (q (w 0x1c6c0c48703063a 0x45400d80a1080e 0xe74289401b8e46 0x7bc00440a185aa) (w 0xe9427a41158406 0x74e1fd84f88313 0x24c211fc3a300ae 0xc7409b43f58546)) (q (w 0x1316480857a88b3 0xfaa0c4c1d70311 0x12bc03682011052 0x75e1a188d70936) (w 0x13a608d89c707d5 0x17bc24d857f07d5 0x2332287c5f113d6 0x58c091451381b6))) (q (q (w 0x150e1ab88b082c7 0xde2262c3f30989 0xc5231fc17b064a 0x1dc20b1c31102c6) (w 0x106c40043158636 0x1c12293c5270ad2 0x32c17947058682 0x32c06d80088ee3)) (q (w 0x1d0c39080088f93 0x1e72390c1e70f66 0xee447b47df853a 0x6fc0b047f78092) (w 0x1f7e15687de82c3 0x74a400c0d71355 0x1b2417041d387ee 0x18243108042900b)))) (q (q (q (w 0x173416d82dd124e 0x10c0768106907b 0x41e3a389d881db 0x12bc443c5990be5) (w 0xad633182b49113 0x2772331c6ed0965 0x92c13748b18936 0x27ac33148cd8b0e)) (q (w 0xd0c28746638be2 0xb8c23b88ee8a1f 0x40a46cc74713d2 0xbc11e40318062) (w 0x19d416686d8847b 0x1d842b188d8859b 0x7540e6857891df 0x18062b1860091ef))) (q (q (w 0x142a480c5930be5 0xa8c37549158502 0x240625789008dd7 0x249e01e8537044d) (w 0xc215dc2010575 0x145c31a4031817a 0x145e23b85e4817b 0x1de231ac42f0fe5)) (q (w 0x7c44004779864a 0x1e5c3d98114926f 0x74412d4115867a 0x45e08b80a6927b) (w 0x23663b0855b11b1 0x13a23e0c7c101f9 0xa3224ac495094a 0xf442f49ab80d2)))))) (q (q (q (q (q (w 0x91c16c485f806e 0x271e00c86c885b3 0x272e08d8495028d 0x276607d88e510bd) (w 0x23ea032c65900c9 0x1f043bc465982da 0x228a3bcc1730172 0x129c3f347c183fa)) (q (w 0x252c32c88de9147 0x163c3ee48df8d92 0x211c49486fc91f7 0x237e16d88de9297) (w 0x173446f80190881 0x1e0c3ab8827103e 0x175436e87550dce 0x5cc22c48df817e))) (q (q (w 0x27760bb837c88b3 0x16d42dc83f30841 0x27ee16e82e293d3 0x13c11c4a1d8166) (w 0x6ae0d081aa946b 0x22ba025c2fb0095 0xcfc2744a378936 0x28f606887fc89d3)) (q (w 0x22c21a0c3411199 0xd5c44448b18686 0x125619f84949113 0xc52120c2f90481) (w 0xcfc4e5431585f2 0x272e03389d2919b 0x1b8232dc30b0cb5 0xbec4a646e1867e)))) (q (q (q (w 0x146628c864c929b 0x180200fc07b003d 0xc0c1e846018646 0x1936180897487a3) (w 0x261a4bac3071409 0xbec22c49878652 0x7e1f2801e88b3 0x1802477c32911dd)) (q (w 0x172c27846018532 0x1960e8806493a7 0x2816495825105ed 0x79c01380a50011) (w 0xcf44da82ef05e2 0x29062b884f0947f 0x290e06d820305e5 0x27ca022c0dd0089))) (q (q (w 0x71c3a940018002 0x2916015800893e7 0x2772523c0dd08a1 0xee45234a49855a) (w 0x10942c888d0948f 0x119c21a8452884b 0x114e0688008886b 0x532233c9db1361)) (q (w 0x2b434f48d181c6 0x14224d8c94d0d76 0xbec4d844e789ce 0xcec3bb49b1863e) (w 0x218643082e893b7 0x292e19d83390df9 0x13d23e2c7c50db5 0x1102526c1d50c9a))))) (q (q (q (q (w 0x1b743aa86378c6e 0x293e295839d0ba6 0x23fa512c0c31449 0x14ac2e848ff88ee) (w 0x1b240e3881a94a3 0x7641744a538c16 0x1cc252aca53018a 0x1ad62ab86b50a5a)) (q (w 0x13a22a1c5f70a85 0x51a398c9c100de 0x233252bc14b1356 0x33e06789c11356) (w 0x241c27a895b09e1 0x129c2a148cd91fe 0x23fe48384f48a87 0x145a483c9c7103d))) (q (q (w 0x121c3f445178bba 0x256e29685d88fd3 0x18424d5ca4b05e1 0x17a434285db07f2) (w 0x18463b085170bca 0x219a342c0a91355 0x18cc3e785d50112 0x219e342835b0ce6)) (q (w 0x3f432086a71011 0x1a14433815902ba 0x24644d986fc8c83 0x1a16525892903ce) (w 0x1e7424385710bd1 0x1f3a37ec517131e 0x1906320880984f6 0x190418286850e1d)))) (q (q (q (w 0x40c04486328c83 0xd6c33986110c86 0x4b2319c48b0172 0x19da096c7790b8a) (w 0x18cc339837d0c22 0x4b40ac848b06b6 0x190418488090612 0x5640ae887a825b)) (q (w 0x4b4154881506b7 0x17a2096c8090f9e 0xf1421046118aee 0x1dc14285b70b6a) (w 0x4b6184812c80ef 0xcee381833b0a99 0x97412d801500c5 0x12940378890802b))) (q (q (w 0x26dc26b83eb0012 0x1c5438181430496 0x121c308425d8e52 0x38410182f4878b) (w 0xe5c0dc85048843 0x3dc39784410842 0x5443d85570ae6 0x135c355862b097e)) (q (w 0xc443818683062e 0x6040be816d02e6 0x1d543738661085e 0x1d841e285630a2e) (w 0x9fc44985d50dba 0x5b40b98359102a 0x4b41b9837502fa 0x292c12e8310802b)))))))) (q (q (q (q (q (q (q (w 0x5940b98181002a 0x1f0200ac359025a 0x50c26b800901c2 0xc641ac87150e06) (w 0x5600a8323064a 0x1d4a070c74b1195 0x1e0c4d8412d8a2e 0xa260a8828884bb)) (q (w 0xdce05f82fb104d 0xcfc252c9b707d5 0x1ccc38a8547084a 0xe5c46c88ef0ea6) (w 0x1d5440f86370032 0x1b9c36e87030f06 0x121c24582db05ba 0xdcc2ea846f08ee))) (q (q (w 0x177c1b586970c4e 0x12e0258729017e 0x1c6c1ac836b10c6 0x7441104015802a) (w 0x10c421f44258a52 0x5f415987ce8863 0x10fe1aa89e28567 0x198a243c3530f5d)) (q (w 0x25e444745b7867a 0x1b9c13d861d0512 0xbec2ea897b06fa 0x26244114611817e) (w 0xfaa320c1db0c67 0x4744f585ef0aa6 0x16de4da833d0b6e 0x277a321c59907d5)))) (q (q (q (w 0x198e29585d70f76 0x1cbc38a852d046d 0x25d439985890b1e 0x19ce0c08610846f) (w 0x1c0c50183550be5 0x13341408a128d0b 0x1b9432e86b30442 0x1cbc29685d90dce)) (q (w 0x2040df84210106 0x93c12682f50012 0xc4426b87f10276 0xfac2378359136a) (w 0x17cc0b9888a8277 0x1754337846f0c22 0x93605f80150e6a 0x1964474837500ed))) (q (q (w 0x19cc30883f70d3a 0x209c3378637120e 0x1e0c05f80150e6a 0x1a2436e87550dce) (w 0x285203bc5d50dc6 0x9ec25d808f07de 0x15c26684d307d6 0x11bc257849b0f9e)) (q (w 0xd5434285f30302 0x1acc1ad80150e6a 0xc2438185d50dca 0x1ccc157893c80af) (w 0x1634387872f0e2a 0xfac50289010b32 0xc442a989b7048a 0x198402b855706aa))))) (q (q (q (q (w 0xd6438185d50dce 0x15e18480150e6a 0x11bc2ea87a70dbd 0x17c2210c5f3049f) (w 0x5439a8309049e 0x1c5420e88e8849f 0x1c3c3aa892b116e 0x93c2ea82370dba)) (q (w 0x10bc00a87350842 0x15c05c81730612 0x15e00a8735067a 0x15c38d83090499) (w 0x1dc1a1824e846f 0x1cd438182370aae 0x15c38d80bf002a 0x5cc30840778612))) (q (q (w 0x15e02b871b00ee 0x1cd203bc3550a99 0x129c2db4237867a 0x2e405f87030e36) (w 0xd6421c824f0be2 0x15c18c80150e6a 0x1a14257813a849b 0x26dc2a6870f0be6)) (q (w 0x1c5209dc3590e06 0x24042cc872f0a32 0x4ec2ab855307d6 0x15343878359136e) (w 0xc6400a87350e06 0x15c1b6837106de 0x161c2cc84a48277 0x2fc18d84210e2a)))) (q (q (q (w 0xd64381813b0e36 0xdb418c80150e6a 0x13bc42f413b80ae 0x2814292870f0b76) (w 0x16542c383110e5e 0x1c6c38a88e90aae 0x108408187b711c2 0x2e418e8321116e)) (q (w 0x1d54344824d0276 0x1b74371861d0cba 0xd641ad85d50dce 0xc6421780150e6a) (w 0x15c1b8836f06da 0xf1428b8600802b 0x15e3ab876106ee 0x4ee3f485170b35))) (q (q (w 0x4ea126c181026d 0x4ee1bc837702da 0x93e15785330cf9 0x12fa1adc0150499) (w 0x1254067436d82b6 0x15a403240cf8236 0xdbe15088de80cb 0x1b743ab87610275)) (q (w 0x4da09dc0150dce 0xdc60b98137802a 0x15a24ac0b91341 0x4dc37386dd02da) (w 0xcea02bc0150baa 0x1b64040433b86e2 0x9dc1b481bf0aae 0xad4025881f0bc6)))))) (q (q (q (q (q (w 0x5f438a87830ec2 0x1b9c36e813b02da 0x4dc02b85c7052a 0x1c6c1b9872b0baa) (w 0x1c0c00a821d0676 0x20cc1dd404b86e2 0x233c397858b03fe 0xa7438a86fd06a2)) (q (w 0x1a4c1fa816d052a 0x1d5c3b0837906ee 0x1c9440386e70dba 0x1ccc1b887030872) (w 0x54025870f049e 0x9de3b287148277 0x93c399853900ae 0x4ec00a804b0e1e))) (q (q (w 0x5b414e86fc80af 0x1d841bc83770d26 0x176437386dd0eae 0x196209dc0150a5a) (w 0x4dc14e86e704ba 0x15c38d872b0baa 0x12c387813b0e5e 0x10fc381404b802a)) (q (w 0x4dc39488e902e6 0x1cd400a824f06b6 0x15e19d870f0096 0x5b4451836f11d1) (w 0x116439581370e06 0x1ca40258735002a 0xc2402b871b06b6 0x11c0f9802c8097)))) (q (q (q (w 0x17842e1899a808f 0x4de4a284f280af 0x2460a58091028d 0x231441f800f0085) (w 0x230c316862f0c3e 0x3b60e580ec8277 0x19c06788cf0011 0x256434d8912819f)) (q (w 0x1784476891d0b8a 0x24c296847d132a 0x1ed43aa80150302 0x15c4351425d8ec2) (w 0x257414e825d0abe 0x1d5c359878d11aa 0x176437386dd0dca 0x1cbc361870f0a5a))) (q (q (w 0x33c394890f1276 0x54191871500ce 0x2762067c04b0632 0x23cc212425d921a) (w 0x1cba032c2a300ca 0x243c4728065132e 0x5b402583190152 0x1d5400a809302fa)) (q (w 0x16ec373865d0dba 0x155c2ec86e30d12 0x14cc15181250d0a 0x1dc38784c311d2) (w 0x1960678735087e 0xbd40df825d044d 0x1a242dd85b500ca 0x1b74371865d0eaa))))) (q (q (q (q (w 0x14cc0b685d90dce 0x1a1447485570126 0xc6400a84c3087e 0x1c3c15181250096) (w 0x196067873500ee 0x194394897b0f19 0x1dc38780150546 0x22032c0cf0e6a)) (q (w 0x19c467890f0ffa 0x12c18c80650e2a 0x1ccc2c7842080cb 0x1c54495870f0126) (w 0xc9405c83210e6a 0x54032870302e6 0x22032c04b0632 0x19c51b81d709d2))) (q (q (w 0x33e0ef896e80ef 0x7cc38388290c85 0x524458811b0012 0x19c3948a03033a) (w 0x976162870300d2 0x173441e8011106d 0x6fc0fa82e50e5e 0x3b219dc70f017e)) (q (w 0xa84456813b074a 0x1ccc292898b0cc6 0x155c2ca858f0e5e 0xdec447833b0db2) (w 0xb1404180bf002a 0x1ed43aa87830eae 0x1b9c30e88430dba 0x1c0c33a825d0baa)))) (q (q (q (w 0xc7418d87150e1e 0xdac032871b0d2e 0x9740c0804b0632 0x1a5c18c870f0cea) (w 0x1c5418e870306d6 0x12c032871b0636 0x196448689e881db 0xabc17286c90d3a)) (q (w 0x11a429288410126 0x150c4e8873303aa 0x1b7405f87291406 0x1b8c344865d0f06) (w 0x1754373875711aa 0x1c0c18d871501da 0x19438d8697063a 0x4ee00a804b06d6))) (q (q (w 0x295c4a08027040d 0xb341e8830d08de 0x1ccc35a821f0da6 0x1e34049888f052a) (w 0x1a409d84c30302 0x1e0c30e86750ff2 0x8742ea86e70eae 0x1c0c38a806701da)) (q (w 0x1a5c05f831d0636 0x541b580650e36 0x1c0a00ac04b0632 0x7c448787150642) (w 0x1c3c17782f103ce 0xc6400a830510c6 0x294a00ac36b0096 0x123a025c2e3015a))))))) (q (q (q (q (q (q (w 0x11cc357406587e2 0x206c4a685c70d22 0x12a076c1810646 0x17744a9404b8d92) (w 0x147433d413b8d22 0x81e20d82ab13f2 0xec20f4c1e90475 0x92c136404d809a)) (q (w 0xcfc036802d004a 0x7cc036804c804b 0x87e24c86ce809b 0x27ca11dc18106f1) (w 0x3b405d80ad08e6 0x574144892f099a 0x8ec2b188150302 0x1e0c30e87610d66))) (q (q (w 0x1b9415482990eae 0x17543e786e70dba 0x2532076c1810646 0xa32025c04b03b2) (w 0x1e42d4425d8122 0x9b60a88a0080f3 0xb360d18a190035 0x2092121c53b0485)) (q (w 0xc242ea43058ae6 0x176c0ae87168677 0x179449f84d307e6 0x1d8435984790bd2) (w 0x60419d86dd0dca 0x25ec4b1827b090a 0x133219dc309064a 0x1b9435981811426)))) (q (q (q (w 0x14ac181882286b7 0xdc6242861486df 0xba21b9c52f1241 0x1d643a743a58e92) (w 0xeee29283030763 0x108629283030ba5 0xeea212c5250ba5 0xf443043bb8aca)) (q (w 0x11a60af814c887f 0xd7a25fc5150fc5 0xd7e19f8969048e 0x1a42273c5a309cd) (w 0x13a62b185e90902 0x13da277c3370bdd 0xba417080a90b96 0x1d543b0876289ef))) (q (q (w 0x176c2af85e08a87 0x10fe0e6843e8a9b 0x132e34d84230995 0x16ea2a9c1cd0441) (w 0x163615585d9012a 0x11c22dbc5250c81 0xeb41f546018636 0x1e742cd89dc875b)) (q (w 0x18462ad84790ece 0x1fba02dc9a500b5 0xe540d0c38d0342 0x7040e787528c2b) (w 0xf1428b86908383 0x24e427941cf8ac6 0x206c2e3874e878b 0x287409646418ada))))) (q (q (q (q (w 0x2b605689fa825b 0xc0419481cd0c81 0x46c12e46418a66 0x134c047822684bb) (w 0x25320bfc17f006e 0x7441824643819e 0x21a182c7610f6a 0x88411381510502)) (q (w 0x21e32e875706ee 0x16ec2ee84c700c9 0x15b42ad874f0bd2 0x1b8c34486dd0ec2) (w 0x20841f540658ba6 0x522263c8bf0772 0x234232cc33f06be 0xc741be466380da))) (q (q (w 0xc14426467382f6 0x25ec31f467b8a5a 0xd943ae433b8676 0xbda33ec395071e) (w 0x6ee1888a3f0376 0xbc40fb80a50371 0xbb20dcc331102e 0x11cc2f041f781ce)) (q (w 0x150c36e42ed8bba 0x47401180728d0b 0x6f2011c3e5043e 0x3c4ff469b8416) (w 0xde43e781590112 0xba40c080fd0206 0x22617e82e305b6 0x1abe15a89b10c1d)))) (q (q (q (w 0xd7c123813504e1 0x8540f446c392d2 0x1b3e02489ba83d3 0x1b4e19a835d0eb5) (w 0xc0c295898906dd 0x1bf61ae87c286df 0xc0c0c0831b0839 0x4ce099835e8e0f)) (q (w 0x73a38bc0cf0d21 0x64174472b94a6 0x1ca31bc0c50c6e 0x19ca039c4c7023a) (w 0xd3446b474b855e 0x1d6e22f8a388eb3 0x1e723b1c3631431 0x213c496847302ba))) (q (q (w 0x2072150c2a106ea 0xd344e1437588da 0x1de635288848ecb 0x15e37986bd00ad) (w 0x1812379c35d0621 0x18163b681db0ad2 0xd3415c87f91431 0x1e9e43b82f68edb)) (q (w 0x734110820b0fe9 0x11a40a547e3854e 0xcac24584e488d3 0x1ff614885ae89cb) (w 0x1caa404c48b0261 0x31405987830ec2 0x175441386e70dba 0x1df43a48640904b)))))) (q (q (q (q (q (w 0xb4e05d82d28c83 0x10c23bec1ff143d 0x173443c443188ee 0x22142f344778b8e) (w 0x1d4435286f10bcf 0xcac23b82e70cda 0x209a336c48b0186 0x72c0f04829863e)) (q (w 0x17a417082d30bba 0x2b44c388030bca 0xedc20841e1931e 0x91c00f808085a7) (w 0x21c44cf8275061a 0x103403681190272 0x1c7a00fc33f0806 0x11f436b4139864e))) (q (q (w 0x16744388024861b 0x38c1dc802b0042 0x204389838a8043 0x19c0b1402b8fde) (w 0x21c20b1c0070492 0xede45e8615031e 0x100e35386c11211 0x245207fc0ef01fd)) (q (w 0x20d440a85cb0b4e 0x1b0428d80c302ee 0xdf439b81510db6 0x1e8c37387570556) (w 0x18120bbc31b05fa 0x4643ae44118636 0x154a2cec38b0626 0xc9c2384553854e)))) (q (q (q (w 0x18563f7839288e3 0x18e20d0c1a11191 0x207433e89af050e 0xc4619b835d0622) (w 0x41a36bc7ef0625 0x1b9c3c186dd0d1e 0x1c7e1a187868d1f 0x13de3c187b509ed)) (q (w 0xbf428a87690c01 0xd342fc84008ed3 0x20f63b18108906f 0x1ce24b83e500e5) (w 0x175a421c32110c9 0x49c1bb47a98f52 0x1d54373875706f6 0x63c16041278dba))) (q (q (w 0x122c35c418f8342 0xcac24585e88343 0x99408c865886f7 0x209235cc6ad10e2) (w 0xa142d448258652 0x1fbc1c081088b53 0xe061b181ab1432 0x20aa427c3050db9)) (q (w 0x25fc2e8482b8a7a 0x122c2f3485f8b86 0x179e3b08755065a 0x9ce125858504e5) (w 0x2b40f083f70d01 0x1e0c3da876109e2 0x1b740ef81cb0b86 0x10841dd874f0dce))))) (q (q (q (q (w 0x14942b28015063e 0x218629f89a683c3 0x246048828d028d 0x1ab2146c333101d) (w 0x21c44ea426184c2 0x1ab6199818b12d2 0x1a7c35d80c51009 0x14a40ea83b0818b)) (q (w 0x92c379469f8aca 0x1b0c010844e8d77 0x8635c86630316 0xbc20c5c0e70f81) (w 0xccc1db47c1868a 0x1c0c4aa86fa876f 0x203e00d8729100b 0x1be618182fd0df1))) (q (q (w 0x9238bc7170af1 0x9b4004802f03e6 0x1c3c40a8067147a 0xaac15788eb0e2a) (w 0x9ec40785df0b62 0x2a43e78295049a 0x1d5c3c1831f0112 0x1be42ea86e70c3a)) (q (w 0x1ca439181810036 0x1b42c882d2804b 0x104c4db800907d6 0xcfc0338a3d113a) (w 0x57407684d10e2a 0xc7c1268359101e 0x1be42ea86e50d66 0x1ca439181810036)))) (q (q (w 0x11a22c8c0250e66 0x272c00481af00da 0x11bc19f8067147a 0x1abc041808f09a6) (w 0x93413d880f0e2a 0xc7c04480a90f9e 0x1b9435987570f06 0x1be42ea86e70c3a)) (q (w 0x1ca439181810036 0x1be40768591004a 0x1c9c39487230036 0x6c37d8723002a) (w 0x4b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1254513718196753809412),(9,386605299887101609996139603396765012959248),(10,5704785945),(13,15033958553),(15,66800715568068329194348677),(16,41875550190287726104123453998432944261),(17,544759813833350968602218700948),(18,123158188236853),(20,1044961018638409861),(21,869298093988102288),(24,84627943571740694122012677),(25,84627500849889522162540549),(31,6653284013773255429744325292130308),(34,7969952794534355280005),(35,59243748495756043683463301),(37,8052879221495243162489908097294361),(38,64382716264812289597800581),(40,762620333719513949387190771732),(43,1059714456729599077424986136612),(44,8560190076241323565208),(45,7969894252137715802256),(47,3252489),(48,742796667409426589647404040221),(50,20771479603941440980312412563540549660),(51,11611168925),(53,76472122102460217629507729),(56,108312365498509),(57,626466878962208630990259331220),(59,1139536613497741469),(60,4132570630346781212688),(67,4828252908898573475156243050080639426922512408),(68,6491133728861120664053764839383060),(69,12101532526851584983057),(72,990895282651873428),(73,508942496181854240),(74,3088753),(76,12819243169),(80,454910296508006436),(86,11363464596172608577555),(87,1531274456545304595),(90,84626873593025476553809925),(94,454910296507858964),(98,983017481616919004014505697298),(99,25388696716618210033680388),(103,1787984580960362514),(112,51682751332408),(117,995364242830393397),(127,10330428896601719332872),(130,3252549),(131,126033911278571412229750804),(133,12685058092),(137,1044961018974068872),(138,139103590326425),(139,87421711712403),(144,120407396147332),(147,933432482320402334296666669085),(150,517280375533227853162701345636634838974468),(152,3394583748519991353373),(153,869289846644121749),(155,940942028867007175288410570788),(156,93089354384378223936118804),(157,119697676230352541602906172),(158,12101951383608974975046),(159,66497856833785376866992273),(160,116551789551637),(161,104466222522531),(167,188022998655046),(176,1044961020785565733),(177,119859385311395),(180,1783461189653897245),(187,4169347002364370198557),(188,12987016787981905403921),(191,58492035665299827319150884659315023889),(193,436884902009708561),(194,29015916919841163728584720),(195,29016581061176261829951504),(196,107598235323386772274356229),(197,117110136479877),(199,9445818439364976582809),(208,2535603289261842370909834196656157),(212,4612235519711112560696),(213,869287647083921553),(216,1391681012522385468),(220,869294245361819803),(221,139100973138101),(224,32039854976019254292553746),(231,14611532742961547149357),(233,13134550210374026240036),(235,1139536611417235589),(240,309519165702315779799353040921),(242,2535603290470620616562527376277529),(243,103366241099939),(244,1044961019443880099),(251,959370086870974597),(258,1026915284316102803),(259,2292179709580269043101901573693465),(271,8080633274370043838604),(282,4612235510913945796628),(283,12685058172),(285,96717644530288698296041497),(286,8560081976655523119113),(287,107598235323379624912027684),(288,11806208970289970487328),(289,8892362064611037708424),(294,3578961118364319547417),(295,4169256928723025199145),(296,128654404575399),(302,8117414157683371704467),(304,869292046472749213),(307,96718677764131256136867865),(309,15385255662544969498709),(310,10330460438842279403528),(313,8671001142323861291148),(315,1085495068914524204),(316,732891937394511141577309847560),(318,1612345847780352047),(324,10330460438842279403540),(326,140750441783453),(329,72845344643623477803466892),(336,479138344104290253687168187326037024448528),(345,4169256927623244881937),(346,33851730937318615227285520),(348,12953428128),(349,72846230087339015056490629),(350,1153060608600219836),(351,132503030800542),(352,132504104607902),(358,95668317397137),(361,71334482607099954548801669),(362,25233530936),(364,72542633523834308227563664),(374,1711436585126076507),(386,126035128849273409461657641),(390,4612172460519162609720),(392,140754468479145),(394,11363487112521276825641),(395,224307486343244),(413,4612122903329129078809),(416,1139539910153576612),(429,933436109466796060207466356752),(431,869289846644121754),(432,99135754568056224639950865),(433,12953444521),(438,1576312652513886231),(439,32644723700693638750437401),(440,4612235514763041800221),(441,107599010086637867270250537),(442,121510733291708),(445,14020088505352013127709),(448,869294245227470996),(450,141300197630118),(460,6678478043539405709377),(466,13909115278344526790676),(468,3791567736222743791548801064851199639081394196),(470,1053962173867958469),(472,309517654655852327595556642852),(474,8634121187518332969124),(475,140750441783449),(477,37783101282014371338551321),(479,70126110225840184923062404),(482,107599010118166365076160548),(483,25390430926758660729356297),(488,414377898519330841),(497,222658218901580),(502,3121208),(506,96718677547956825762406441),(511,703182888937228214509074882586),(512,1153060609002537133),(513,1860043825406590998),(515,972894629648474265),(516,8560320691077555454084),(517,117108659921043),(520,7221300424120186246954465341382701),(526,4169256927623245045792),(528,1693415589076705305),(530,206715770150968),(533,15237560105068705497138),(536,1531292598890307604),(538,188022730219590),(541,126034354072506568654004260),(543,1480764470798203218742284264874004),(553,959355791609077892),(556,292768064196550681),(563,990910679572979874),(568,93091014604860054992822292),(571,37782916774054981961932820),(572,1711436583984922653),(573,693275741144415474181533311001),(579,1153060608197173421),(583,32040076413534074370097180),(586,1531292598487195673),(594,1053954475742953629),(596,139103926198485),(600,206714964615224),(602,1135030266232471708),(604,206715769782313),(607,55529901064228),(610,37480832969676654895570988),(611,626466878999102127934845124741),(613,65139311478969251879728870530467758096),(619,104466222391443),(620,90673421260580225223573545),(626,126035128763680277060100116),(627,1612350796187107398),(628,980563363679057028011201626157),(631,140754468831425),(635,589438349979010674738063554657467647828004),(639,1062975420436652201),(647,140754468872349),(649,846776247359053957),(651,1711436583985127484),(652,486444288851681321),(659,111225344823623436009480237),(666,34155881083305464107999273),(673,15385147558010426982420),(678,1711436585059000412),(681,732894659248524234065264844838),(684,1783487582161379418),(685,1711436585461702716),(689,1711436585058664493),(693,14020088508101597700156),(695,742798178566701107933872422941),(700,33853944816854227697106988),(710,34156139369251541522776109),(717,7707625168552931266524532009476126),(718,7121298999746523037853),(719,1153060608667246805),(722,2292187135104995111894308496736260),(724,1648379043718709311),(725,292766964349378585),(726,59380406353956),(731,34156139355729746920382509),(743,30224768984008544149979140),(755,126035128867279010871353364),(765,141304224292960),(768,93091014645394101443600404),(770,7221300424120186246951716562313261),(771,213862125879372),(772,216056316706820),(773,218255339962372),(774,1697253593662491852804),(775,217706389553168),(776,63144820480375836871562656831991169053),(777,224852409729028),(778,1153027619291398288),(779,4169401060404647886880),(780,3481897),(781,761194658957262993),(782,3547417),(785,846776246755106969),(786,3318025),(787,4612100382582213353492),(789,3350797),(790,213858098855952),(791,215507366297616),(792,3088713),(793,32644834507258870775586852),(794,188022797279305),(795,102770058244431842367676421),(796,97318457319579),(797,11806353092075116109853),(798,3252503),(799,96718677692073663508447261),(800,563012079385419817),(801,983017483092843182443794210834),(802,18858188856),(803,563017029805113400),(804,111225344855152483302449200),(805,3547421),(806,454917992216961065),(807,121510733250730),(808,3350821),(811,3350823),(812,8117436682278578372748),(813,4169292949822187536409),(814,3547433),(815,3481901),(816,3547437),(817,66498779238551853317988485),(819,76472380379406792505098386),(820,188022193176598),(822,4612172453919945162781),(823,113944653082427319707410452),(824,3350845),(825,96717644530285399291330589),(826,11611119760),(829,4612140914978859622441),(830,1153027620096778400),(831,3219781),(832,25390246441303525124358148),(833,216061149134924),(834,13909408032113662853140),(836,3481969),(837,3514697),(838,1085496718383685828),(839,7647102322350059201193706504093716),(840,217710416576588),(841,11806208974137992618001),(842,14611532742963090653213),(843,138551350501429),(845,93469495549991),(847,37783101282014371540017193),(848,117110941851805),(849,3911146645022182850576),(850,3514709),(851,3383639),(852,732891937394506636878170759173),(854,7121222425358181310604),(856,13909408032113662918716),(857,3514721),(858,6247608627217580028064861037862932),(859,99516809453716),(860,990898032773275805),(861,129205569814701),(863,37178453918299661143810116),(864,3383655),(865,71333744647249071774638237),(867,4132570630349734379566),(868,218256615301124),(869,84628386293598462681464849),(871,8560320671284265689221),(872,128656552239261),(873,106114684526745),(874,11611218083),(875,106115489808528),(876,8707655931444088512657),(879,186923151433748),(880,52594656447348684939755667),(884,104465215758490),(885,732891031327407791653662302216),(886,121510733267132),(887,32946327961800136819097604),(889,12953551018),(891,869289847181017152),(892,105563317280821),(894,12953395363),(896,1085497267938042057),(898,1139533865792569517),(899,4169401045559898644505),(900,762655691221028792943574720517),(901,145688377933840),(902,1139539363418030237),(904,141304223498304),(905,12617785503),(907,2271899778577406276405672693506066),(908,25691629174821564790792213),(910,96717644530288698027581469),(911,139104060350621),(912,103366241099929),(917,63144577091452130386294810275813146628),(918,119997251061348118198296605),(920,8117549272269262586003),(923,96718234826099056733233197),(924,16107995241),(925,1031445275444158665),(926,1585320401323122720),(927,1585320401255530525),(928,12987016787980898795549),(929,99517145063570),(930,3088727),(931,3416373),(932,3088693),(933,792315780876008604274939731997),(934,4612235516962535120981),(935,4612235516962534817848),(936,3449141),(937,3911115109376611991556),(938,3416405),(939,3547457),(940,1139536614571647149),(941,1031441426146467993),(942,106114751733918),(943,3837215535396253270048),(944,3416445),(945,106114214797465),(946,1153060608599924909),(947,14020088508100255383581),(948,454899300049461268),(949,3837337145230307532829),(950,139101174341785),(951,1139540462392418461),(952,99516809420947),(953,12987070831177568092189),(954,8707732492637753811089),(955,959370086870974621),(956,1932111866281762836),(957,990910679572750483),(958,1058471819668267181),(959,1153027620096778397),(960,148569731631300307184785719304),(961,3547445),(962,3407928),(963,1139540462392541341),(964,815246651317002387),(965,3449209),(966,96717644530288697490612249),(967,12986944728738130567197),(968,139101174407316),(969,1139527816666587289),(970,16980025492),(971,16980025508),(972,117110606307475),(973,1153060607123366045),(974,3911115109377417396240),(975,117110606307481),(976,140750441808032),(977,25233858616),(978,25233760312),(979,89467521031280895870763049),(980,3837305618384453828628),(981,959377231817367688),(982,2398355981899217051668),(983,1153060608197230765),(984,31435650361174013675544596),(985,103366240968851),(986,3416421),(987,186922681532436),(988,111225344864155832655675433),(989,3088741),(990,76473007546184552854880396),(991,195720318328868),(992,106115020202132),(993,12752068771),(994,1697917539638329414),(995,195719848296484),(996,99516675203221),(997,13909097262296548540436),(998,3837215534296473141280),(999,292766964886405152),(1000,3407976),(1001,71334187369105191335133341),(1002,139100369035428),(1003,139100369035427),(1004,1139538264442904745),(1005,846776247359135892),(1006,140754468831405),(1007,32039854976030249945735198),(1008,1044931881915932808),(1009,732918838097174094407449026601),(1010,1433769),(1011,140754468700317),(1012,14020088508100792393788),(1013,1603340847750488137),(1014,16980090924),(1015,12953575568),(1016,12617769117),(1017,188022797254729),(1018,1581222),(1019,69218862265128575325905029),(1020,12617900205),(1021,104465752760474),(1022,16040935615),(1023,93089686439286747905204244),(1024,815246651317002393),(1025,1711436584052031539),(1026,702645113142911029),(1027,206713085427753),(1028,4612068857384821760029),(1029,13134581738870691110980),(1030,11806208975238510813193),(1032,1044961021926908037),(1033,1153060607593291957),(1034,34637703528464),(1035,12953493668),(1036,995382389537726613),(1037,93091900048575593386975268),(1038,12953551002),(1039,93090424327065744601022489),(1040,1139531116543770772),(1041,3837193014099111723044),(1042,4612068855185597153325),(1043,270246767524986900),(1044,4611978783193049743380),(1045,1031434826929176709),(1046,3514649),(1047,3080305),(1048,3837174986504583430164),(1049,71334187369106840803901597),(1050,3837193014099111723028),(1051,139104395731117),(1052,84627500849882925092773908),(1053,693275741144415467583658205204),(1054,869287647083921544),(1055,1531279404348022804),(1056,126034354072502717410123781),(1057,34155991619639322710614041),(1058,89467520882635719351541796),(1059,12147990681),(1060,1603340847951945796),(1061,96716463925156082222342169),(1062,27918139448),(1063,113945870653127117714595881),(1064,250093207523047756379608817689),(1065,1031427680908976276),(1066,125906699329705),(1067,131948711026733),(1068,468424944486121492),(1069,31435650271097623081779229),(1070,76472122102469014796402845),(1071,554002134774620196),(1072,8892235963821471334553),(1076,117110136283164),(1077,129205368488109),(1078,106115020202148),(1079,12986944727638283100185),(1080,106114751766686),(1081,196819359965222),(1082,12101573072442572193860),(1086,1842001386934575125),(1087,99136086640987943144554504),(1088,11363649242107258019859),(1089,93089686457301145810575380),(1091,1139531665762648237),(1092,139101979648157),(1094,11363464594523139973161),(1097,12685058076),(1098,12953559068),(1099,1139527816867717268),(1100,10201014325),(1101,139102986403949),(1102,129205368365213),(1103,732894659137843769623208861704),(1104,7969898756287098986644),(1106,106115489988768),(1107,103366241132707),(1108,93090424327065744601137177),(1109,8154384221869138354346),(1111,1139536614571483293),(1112,1139531112986681484),(1113,139103590645933),(1114,1139531116745236628),(1115,12544222866021097381913),(1116,107598382910851810972770345),(1117,33853834064321745101848592),(1118,1153027620096811168),(1119,1139539913710731452),(1120,10330793705214771929108),(1121,1531277205727518740),(1123,7140240110045289805714232455725072),(1124,1153054008711544992),(1126,484618585220795953409587248946360388567044),(1127,846776247359086725),(1129,1531276106215890964),(1131,1139536614571606189),(1133,141304224292976),(1134,141304223629376),(1136,1531270608053706772),(1137,732891937394493123879929782280),(1139,141304224686176),(1140,141304223629408),(1141,96718234970215894344990737),(1142,13134568226422339739683),(1144,1153060609002873052),(1146,89464347826477860678557704),(1147,277331515939624789600301817893),(1148,732891939054749633958316810245),(1149,140754468872365),(1150,139104060407981),(1151,7220795340956863731536012347850756),(1152,1139536613564973213),(1153,125907034874029),(1154,1085473624679514176),(1157,13134568228071808999492),(1159,99516675235989),(1160,13134563722822712401961),(1162,13208364209916231540783),(1163,1860047126223437846),(1165,32040260867454665727688722),(1167,106115020071060),(1169,9445818439364506919072),(1170,1697253590914048327684),(1171,89463204128345290686365721),(1172,12148121769),(1173,139100369035433),(1176,96718677547956825762431021),(1177,117110136406169),(1178,436901394885492752),(1179,815246651652546713),(1183,12987070831177568067609),(1185,940927521757140248149421752349),(1187,940942028867007175288410570820),(1188,7221300422609028972433430093930532),(1189,815244451554623516),(1191,13134635782615975370820),(1192,14610384314612012785740),(1193,119697676230361338300080188),(1194,563003283292266521),(1195,8117540287062857719961),(1197,206714964475945),(1199,1765463836863447070),(1200,6936691930377474965644),(1201,96717644530287598515912729),(1202,93089501971846011145216035),(1203,25233391657),(1204,106114550341789),(1205,1139543210634739869),(1206,752701397534941437366261555216),(1208,7221300421399992323735570958688292),(1209,139102516584601),(1211,119696643086575925438324768),(1213,2629688),(1214,436895897461628957),(1216,940927521757099717952000139300),(1217,113945095673674101466365960),(1218,3837174995301750325284),(1219,114859316620744659197927469),(1222,4612154448317730168877),(1223,1711436585059000380),(1224,14020088501504527933500),(1225,959366238043406493),(1227,125906699329699),(1228,96718234826099057001668649),(1229,107598567396306946577735716),(1230,96716463925156082021040153),(1231,507612242114560930430376452229),(1233,11400650838089163833364),(1234,118757994471557),(1235,8560194570494699405465),(1236,1612350796388409382),(1238,1603413420282781749),(1239,140750441906352),(1240,119997251354087041779703833),(1243,120409275465885),(1244,959370086871015589),(1246,1044930232648343685),(1247,119697676230361337964535868),(1250,972888031773270164),(1252,99517144965253),(1253,990887036516016276),(1254,14967087262),(1255,104466222538925),(1256,990846897965473845),(1257,13134568226422339960883),(1259,1085496718383685796),(1261,117110136406173),(1264,1031441424804323485),(1266,231454781407273),(1267,138550008324149),(1268,7464758664006427647793953608433680),(1269,140754468577468),(1270,107599010140684363212816420),(1271,1697280620209132158980),(1272,959366238043398301),(1274,1139530566787768477),(1275,9445818463007428714545),(1278,1359935),(1281,139103052759068),(1283,990910679572824210),(1284,84632186322877647318884372),(1285,1139539363417989324),(1286,8892362086604223414473),(1287,99135754550045674891190342),(1288,1139539913710534820),(1291,905319193217540233),(1292,106114550341785),(1293,1062975420436422789),(1294,11363577188362517651475),(1296,1153060608197271725),(1297,6004041426848692729930975642198024),(1298,93090424349583742737874973),(1299,270246767524814867),(1300,1531277205324603421),(1301,99516809379901),(1302,1603350193598996521),(1303,11806208974138261184544),(1304,972863841443668104),(1305,8449581680389965291656),(1306,6494015113553259995281),(1309,972877035583201416),(1310,14295474323),(1312,107599010100150317097787460),(1313,125906229338245),(1314,108312969625746),(1315,8449599696438547390597),(1316,96716463916146682937712657),(1318,107598235323370277922316329),(1319,30528513220557679190515732),(1320,25233760329),(1321,983017483092640513862955843588),(1322,8052879221495981032252856479358994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1798905,get4 s1798905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1798905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1292076c01b0df5 0xd0c2f9896b0afe 0xc6c399899d06b2 0x175437387570e0e) (w 0x1ca40c0801b0df2 0x3b400a8727095a 0x6bc3828714835f 0x3b400a8727095a)) (q (w 0x222012c0250e6a 0x94381831d016e 0x1b9c3ab87830c3a 0x1be439480ed0baa) (w 0x1a7a00dc7230036 0x282a012c7350d2e 0x1f744f585f10b0e 0x1ccc2ab820681db))) (q (q (w 0x12b438a88f10bda 0x120426941af8f36 0x4743744207882a 0x133404786a288d3) (w 0x10c136408f89a6 0xa842cd80bb00be 0x1f3c12680890276 0x1acc30e86dd0ec2)) (q (w 0x11cc24081810dca 0x1754373875711d6 0xd6a02fc31f05f6 0x9340c187cf04f6) (w 0x2542150c18112ce 0xb5218fc9770902 0x6c2252c7f30e8a 0x4a417141b18652)))) (q (q (q (w 0x1934279412b8256 0x17c42f683190aae 0x6e2fb801a8b23 0x1b743da81d50b21) (w 0x1646180852d0ba6 0x1ca222dc45b0e51 0x127c394419f833e 0x117622e8728893f)) (q (w 0x1ca22cdc5fd0e51 0x67439444a7894e 0x6660cc8728833b 0x1ca2250c4a10e51) (w 0x127439444a38946 0x109e2138728893b 0x1ca2214c4290e51 0x1354394442d885a))) (q (q (w 0x1186230872889ab 0x1ca226dc4db0e51 0x124439441a5834a 0x124e24987288923) (w 0x1ca20c9c1930e51 0x63439441918322 0x69e0d38728831b 0x1ca20d1c1a30e51)) (q (w 0x137439444df89be 0x12d626184b489bb 0x12ca2fbc4c30c05 0x130c0d644b38986) (w 0x118e2618462835b 0x6a261c4c30bfd 0x1f4166401b8bf2 0xb3617f847a80fb))))) (q (q (q (q (w 0x16da23dc4ad11ad 0xcac40445b78ad2 0x17fe17c874a8bfb 0x1ca011c4990045) (w 0xdac37b407388f6 0x180e1b5890488f7 0x17c202bc56500ad 0xabc32d469f893e)) (q (w 0x1ba621385c08d5f 0x20e22fac4a30be9 0x69408646f78616 0x1ca60fc87708e0b) (w 0x1d162f481bf1455 0x1a1623e86850ba1 0xa6e2d3829b0b71 0x97c2dd808500c5))) (q (q (w 0x1bfc1cf82ab03c6 0x178c2e283310882 0x194431582df0ada 0x156c21887e9062e) (w 0x150c245894b0632 0x87407488550632 0x14c40d9800709d6 0x1d843aa86e70cc2)) (q (w 0x20bc37186890dba 0x1605480050872 0xe5c230842907b1 0x18e36f87b708fe) (w 0xbba042c18f1191 0x59426f40e98692 0x78e2fd85f4831f 0x175a10dc1b70435)))) (q (q (q (w 0xdf216fc0bf0f96 0xa1430842ef855e 0x1d8434485b500ca 0x5442b686dd0dc6) (w 0x1a42032c32306fa 0xe7e1d38151820a 0x1cba1ecc8470e05 0x1ed42ab85891172)) (q (w 0xb7c36e868f0b96 0x2fc0e6830b0bae 0x146439742df8a46 0xd242f785570b12) (w 0x1c8c18582df0e36 0xd3420042df802a 0x1c8c46e82df0e2a 0x1c5216fc733002a))) (q (q (w 0x4e435a84018fba 0x2dc399801b0616 0x1d1c36e89668863 0x1c0a218c30b0862) (w 0x1ccc00d84310a1e 0x15fc01183ea8863 0xbd44b587870b1e 0x1c9c399835501ca)) (q (w 0x8e218871b05be 0x10c42f783490e35 0x1c8c39988dd0b12 0x127424883ea8863) (w 0xed64eb83b48883 0x23222a1c30b12cd 0x17422d3c347033e 0x33400445f58a46)))))) (q (q (q (q (q (w 0x16e03d805a8c23 0x15e203dc11d0121 0x18e2048c3fb0a92 0x1fba04cc099139e) (w 0xccc45e838d034e 0x194629f86e88c57 0x1ad619a819f0721 0xf7a374c42d09b9)) (q (w 0x1eec4cd46ff884e 0x1bc42f085c3084a 0x2023a5c56513ca 0x212a3b8c193034e) (w 0x69c33e479b864a 0xd9417b47bb8fde 0x26bc38982c08f97 0x243a3eec3311192))) (q (q (w 0xd1c404c91f132e 0x203e0ce8080868f 0x1b9c3ab80651261 0xf043e248398ba6) (w 0x17b23e2c52105aa 0xc6409845ed893e 0x16242f7846f1406 0x1c5a425c01b11e2)) (q (w 0x176c1fc82e1104a 0x191c35885e91006 0x287436e87610a2e 0x1ac62ea86e70f06) (w 0x35606a80c90011 0x73c38a80671396 0x5437d88270d92 0x1b743aa86370ec2)))) (q (q (q (w 0xbf42ea86e70f06 0x21564e58714904b 0x66441280a90e56 0x1ac4237848b0e06) (w 0x1cd434b8a1d0c6e 0x1e0c3aa87611096 0xdac2ea86e70dba 0x5437d85b105fa)) (q (w 0x209628d87328e57 0x29521f6c2fd07d9 0x1d1c3c24863943a 0xfb40e788630f0b) (w 0x1cd417e836b0d2e 0x6400b82e887db 0x180c36187028033 0xc644f3832b0b16))) (q (q (w 0x45c04048658e6a 0x218208bc0c90c36 0x14841738725037e 0x268c11a86850b8e) (w 0xd8c08b87030186 0x1bec36781e90012 0x11f443286b10606 0x45e29d85b10e6a)) (q (w 0x28d2065c0cb0701 0x1f0c10a87ef059e 0x1d0c1c080db0012 0x15408940db8196) (w 0x1408a8734846b 0x1ccc0fc82f301ae 0x1629e87250a76 0x1ca40028a430011))))) (q (q (q (q (w 0x2411a8408800b 0x10e439481f91486 0x24cc3934005800a 0x1c0a002c1f9000a) (w 0x1524363411586e2 0x1efc29382830aea 0x1a240a788730a12 0x1b8c35386c10f6a)) (q (w 0xf0452886db0dba 0x117c392851509c2 0x32c203872308ba 0x1d0c0df80050e5e) (w 0x32e49981f10e2a 0x1c540d085730d7d 0x14ac1ce848b1252 0x32c39380050e5e))) (q (q (w 0x1c8444987210632 0x8d614180788343 0x1cd4167c3550e41 0x1cbc49b87150ae6) (w 0x145439742e7800a 0x6fc35b4371800a 0xb3c39a874d10be 0x1439780d705ce)) (q (w 0xf12167c0cb0e4e 0x18c16b42e78e8a 0x6f43818263050e 0x1d5405480d70472) (w 0x2436e82f3042a 0x28ec2e8853f0e86 0x1c8400283bf01b6 0x1c9c1b880551392)))) (q (q (q (w 0x215c38a40638196 0x6fc0f8853f0f7e 0xe5c20982f307b6 0x1b7c21e84d30152) (w 0x1d543da86b302f6 0x1b74372872308fe 0xb3c2e880db0e06 0x18c230842f0a2a)) (q (w 0x1cbc065872700aa 0x68411b4005800a 0x1639080050e4a 0xa0c40585b300f1) (w 0x1fac04583c902b6 0x18d433488730a12 0x1a9c36087b50d16 0xe7436d86dd0dca))) (q (q (w 0x248a031c3c109c2 0x26e43cb40798b36 0x1284381408b867a 0x1d0c0fb80088197) (w 0x1bca06dc79903ce 0x1c8c198881d0372 0x8e430e88c08343 0x16ac2ea82950dce)) (q (w 0x240b982150612 0x39407380d30e06 0x36c18c82f30152 0x1bec0d080150e4e) (w 0xc242d640db800a 0x6fc00286fb0342 0x1cbc0f887150ae6 0xef206dc0db03f2))))))) (q (q (q (q (q (q (w 0x34c233844f08b6 0x1cd20dcc003000e 0x5439380db0116 0x1600286fb0342) (w 0x178c2a585490f89 0x12a43ac408b8bb6 0x69c50c88048343 0x3ac393419b8336)) (q (w 0x22c424c81bd8e6a 0x12ac25781bc83cf 0x243c38d81e707d6 0x1c8c19981450cb2) (w 0x117c4e2414580ce 0x30c05b87270df6 0x1c943c282e90152 0xec4296852b0e1e))) (q (q (w 0x15439241bd8656 0x76c2b981bc83cf 0xb74058883483e3 0x1b743b084790e2e) (w 0x250a0fbc4ed0ba6 0x1b9c36e87830ec2 0x157c2b881f70baa 0x7c60f8832b0aca)) (q (w 0x2c41fb891b0d01 0x20d427885e906f6 0x176c2ee87b50ec2 0x1d3c36e85c70b86) (w 0x77c28a832b0ba6 0x2c60f881bd0396 0xcac245866f0bad 0xcdc39141bd816e)))) (q (q (q (w 0x7de00d85f683e3 0x1c320fcc5250c09 0x211c37d42378936 0x1c6c002870f0046) (w 0x8e2d8850f0036 0x214a131c7990011 0x17cc254877d088e 0x22143c59506a6)) (q (w 0xb3e3d98513114e 0x79216bc37507d5 0x7542b280570ef2 0x15e17f847d017e) (w 0x1b40f2c4d70011 0x2217fc06704ea 0x7e033811b003e 0xccc13086c30715))) (q (q (w 0x47400f83ea84c3 0x9861ae8260803f 0xbfc18782650289 0xdac13087750fde) (w 0x7e00f835f0666 0x7e00f840d0da1 0x1cd401080570e4d 0x1ccc38d872f0e1e)) (q (w 0x7f410081f30b32 0x1ab400483eb0526 0x1bec08d811d048e 0x57c3618969026a) (w 0x272c0cb835f033e 0x7c35c80670666 0x101404e80808043 0x267c00e8275048e))))) (q (q (q (q (w 0x46c08c8009004e 0x76033806f0292 0x47432c80690dad 0x84099801d07d6) (w 0x1aec199801f0d72 0x11b425b401d8666 0x20412388ab061e 0x64c0d388710fde)) (q (w 0x193a00fc333096a 0x13bc3b283eb04d2 0x2062010c33313d6 0x15e3fd87950e26) (w 0x1c6c1e8876d0df5 0xccc010838700ae 0xae40df846f003a 0x1ccc2b281368043))) (q (q (w 0x1ed43b088bd0b36 0x1cbc29685f50dba 0x1c6c00281ff0e1e 0x1cd425a801f01d6) (w 0xccc1b581bf0042 0x7e21c846f003a 0x1cd407588170e35 0x2132010c01f06d6)) (q (w 0x1c3c0ea852d020e 0x1cbc37d83030622 0x30c19987af076e 0x7c01080e90e36) (w 0x15e00e870308de 0x41c0ea85050e5d 0x17543d886dd072e 0x41e06183010a66)))) (q (q (q (w 0xd0413a840f05ad 0x17ac083870f0586 0x1c6c02b871111ba 0xdac00f802101d2) (w 0x11bc00e87030666 0x1c9c35d84a8803f 0x1c2010c333003e 0x9cc13785050592)) (q (w 0x15e12583330b0a 0x22f2038c3330d75 0x9d416580990986 0x11041f5840d081e) (w 0x7c393833300e2 0x2072038c46d0042 0x2602038c0710666 0x98a04cc32b0602))) (q (q (w 0x1c9c199818b03d6 0x2c200fc071003e 0x7cc397870f0602 0x1cd400e87030402) (w 0x7c38d80710042 0x41e0b1800880e3 0x47c040819b0571 0x8439a83130ff2)) (q (w 0x1c4083801f0e36 0x7e199835d0dda 0x221c39a819b0715 0xfac43882f10e36) (w 0x48408f80a50102 0xd7443583130ff2 0x1c001801f0666 0x6241d187528007)))))) (q (q (q (q (q (w 0x23b42f085c309e2 0x7438140078a9a 0x7e2ef832b13ce 0x860ed857306dd) (w 0x255a038c6070c3d 0xe74393845d0942 0x166c3dd40a5872e 0x41c2cd838c820f)) (q (w 0x1d741c6410785a2 0x17ec33e87bb0326 0x47600d88fa8237 0x4862cd81a50725) (w 0x131a099c1fb1055 0x1184450413581ce 0x117424f877a826f 0xa940c38100828b))) (q (q (w 0x526493803d052e 0x57e22d842709bd 0x1f4c419809705b1 0x9cc1f5859705a6) (w 0xee4036802d043e 0xa64307402d867e 0x10a426e40978552 0x11f435841638346)) (q (w 0x1d8443181ce830f 0x64e37386dd0f06 0x66e0d181910101 0x198a0d3c39713a5) (w 0x208434f83bd09b6 0x1b720e7c357093e 0x18520f9c6e709ee 0x7ee11c8763009e)))) (q (q (q (w 0x87e261845d0e4d 0x124004840b0101 0xd8c3b181090356 0x1842024c3830f86) (w 0x1f0c02480dd81ba 0x17ec10f40498706 0xe2402484630242 0x1aac1b640498706)) (q (w 0x1fa42ad86830cd2 0x145c39986350782 0x1b7435387350ec2 0xc6429085d10db6) (w 0x98609085fb0e4a 0xe24024843908c6 0x28a438140498706 0x1d5438d872704c7))) (q (q (w 0xd241a785d10dba 0x269c43085110986 0xe24024845f08c2 0x1c9c06a82628093) (w 0x1d8c45242638e36 0x1d5413142658092 0x3a441285d10dba 0xe1410a81090986)) (q (w 0x117c02a876304ca 0x9a4168886084d3 0x42406e846284d3 0x9941c28215045e) (w 0x1cba132c76304d2 0x1b743aa8725107e 0x1022134c7390ba2 0x2a413480298052))))) (q (q (q (q (w 0x8c41178109043e 0x11842cd8763070a 0x229413285fb08ba 0xbda024c7630092) (w 0x8e410fc04f0fde 0x28640864239870a 0x100c36d85d084cb 0x1cba134c3c10a42)) (q (w 0x1c9c20485d100c6 0x26941198009019a 0x8541e185210222 0x8e410b82651432) (w 0x79c08842338092 0x8e410b8a190466 0x1f2413140498092 0x146c2e886dd0eaa))) (q (q (w 0x8bc08480dd81ba 0x19f41bf87c305ee 0x6aa0f3c0490ec6 0xe4c10a87ef01ba) (w 0x1d8c02481e703f6 0x7ec1bf82f681bb 0x6ae02487630cfa 0xd741c982d10e65)) (q (w 0x376024876301ba 0x79e02a84610221 0x124027822f0c29 0x1c920fdc1ab0ec6) (w 0xa43978727017a 0x2a410583930462 0x3740f3845d06ba 0x1d8c0d581090222)))) (q (q (q (w 0x87a014c1fb0092 0x20f2024c0290456 0x8d448b40bd804e 0x1ba43f740dd8806) (w 0x6ae0d281210b36 0x7ee014822d0fe9 0x20f210fc3370985 0x1f2c3ae422b8c22)) (q (w 0x6de01481b70fc2 0x6dc01480bd0455 0x82205ec1fb0e4e 0x87c2fc811708f6) (w 0x45c0f38260822f 0xe4c0138215017a 0x2864114838b05d6 0x1c6c014883d042e))) (q (q (w 0x2864114838b05d6 0xd74014883d042e 0x26b438d40278fea 0x1fbc21684de8053) (w 0x9a05ec4c108d6 0xda417b40278092 0x12610a81e9057e 0x20208bc5210e49)) (q (w 0x173a08fc11f0fca 0x173a0dbc2db0c6e 0xb8c31b8a4f05b6 0x1c9c381831d144a) (w 0x3243c1875503d3 0x1b9c36e80a9019a 0x94c03e85d30212 0x13c04f82fd043a)))))))) (q (q (q (q (q (q (q (w 0x25f4395873283f7 0x1c9c381872f02ee 0x2a406680c90ed2 0x7ec38a807d0212) (w 0x13e3928117009e 0x13c053c11f014d 0x5dc4258732823f 0x1c0c39783ed12fa)) (q (w 0x33406487690e4e 0x47e17e811f0152 0x2a406680c903d1 0x47c053809f05fa) (w 0x1b9c36e87830eaa 0x45c10e804f0ba6 0x208a027c2fd0e4a 0xa0c4f785cd036a))) (q (q (w 0x1a9c201891708ae 0x173421b82e30182 0x1b9c353878308ae 0x29e1e082d50db6) (w 0x25641780950a4d 0x1bfa060c1a30221 0x257a064c05508c2 0x238446980cd8d06)) (q (w 0x68e32b8316823f 0x141423085890a89 0xbc39781110a06 0xa8c110822503a2) (w 0x1cd40c887d50e2a 0x1c0c1cb848b08fe 0x2a406b87a910b2 0x86c37382f30cba)))) (q (q (q (w 0x82c217852312ce 0xc1c03f836905ee 0x86c17b41918e1e 0x1c9c06f82f306d2) (w 0x28203fc07f0322 0x6b2050c1bf060e 0x43c08880d700fa 0x155c2f987348323)) (q (w 0x216428c846f0916 0xbac38181eb0e2a 0x14b405480d70f92 0x288c19c8204836b) (w 0xbc44b386e70cba 0xc1c0da810f005e 0x43e387852d09d6 0x1ccc17b82910b79))) (q (q (w 0x88c14a82af0416 0x285c1e983d5044e 0x211c0d641e9805e 0x7a40da810900fa) (w 0x19743da87bf0aae 0x11842ec86e70dba 0x6fc0508725021e 0x14b4183807f06d6)) (q (w 0x27f4406407d8e1e 0x18fc49a878e8143 0x1f5440087350e06 0xa8c14e82ad0e2a) (w 0x6240204109860e 0x1a8c31684e30c3e 0x35c179410f897a 0x43a0c4c78f0e06))))) (q (q (q (q (w 0x82c05081890422 0x3d411f8985044e 0x42436e87b50cba 0x1b9c3ab86e50d66) (w 0x1c9423083070bb2 0xc9442d40a18a5a 0x1f5440087350e06 0x42405081d10e2a)) (q (w 0x1b9c37287570d66 0xc1c39284610bb2 0x18c2eb40a18a5a 0x28629683070142) (w 0x1d543db80a905e5 0x1e5c2458734821f 0x201c08786dc8313 0x302087c307073a))) (q (q (w 0x93a040c081142e 0x1f2417940c1860e 0x2041b382f70432 0x1f4050810f0e4a) (w 0x642040c07f0e1e 0x1d5c1b581090f4e 0x1b9435986e70cba 0x43e183852d0bb2)) (q (w 0x49c18c86230e05 0x1d5c217810906ee 0x176437286b30dce 0x2040878359060e) (w 0x1fc296807d0142 0x260c4b3407d8e1e 0x1fe51d802f0a46 0xec334815b0c19)))) (q (q (q (w 0x18d4108820f006a 0x1a9c32e82270782 0x201c4c286db0dce 0x1fc23087250a6e) (w 0x1c5400482a3013e 0xc1c0df81ff03de 0x62442c40359486 0xbcc05483070a46)) (q (w 0xd417980d70e06 0x1c3c03e872f0732 0x11441cb84be806b 0x17d201dc45d093e) (w 0x14b44b98735109e 0x7bc0f5872f0e2a 0x1e7c18c80df05e6 0xfd41ac884480fb))) (q (q (w 0x19743ab83070546 0x6fc08585f50dce 0x127c522845080ff 0xa8c42d845d028a) (w 0x211c1a987030e2a 0x1f4291807f0e6a 0x37c3cf82f30632 0x1c3c18380350e4e)) (q (w 0x11d400984cc806b 0x17042a887fc8027 0xd343de407d8b7e 0x166c3b8839280ff) (w 0x28622e87048103 0x257a084c4970891 0x115c3f9868301e2 0x2052087c3c1086a)))))) (q (q (q (q (q (w 0x9ec01e82ad04da 0xb7400c86ee824f 0xb844b8894905b6 0x27bc16d89648313) (w 0x160c38f4191815a 0x14341418212835b 0xa0440a41b58a12 0x1cb42ad869083d3)) (q (w 0x7ee3b3832b08f2 0x166c0cf84a102bd 0x83e2cd86508413 0x1bcc4b4828b0fe9) (w 0x58c4e684de842b 0xe541b287ef0136 0x26e0d28461071e 0x14ac2e8843b0db9))) (q (q (w 0x10cc52088cc82c7 0x177434842198b92 0x23c210fc5db0437 0x121432342218036) (w 0x5c00881028447 0x153c2154017874e 0x1d3c3da894e8453 0x10942b285250dba)) (q (w 0x177423986468457 0x8be242886e845b 0x1c6a118c1750c2d 0x13f43bb42338d42) (w 0x8d63c380e5112e 0x85610a835d0b39 0x2a406c86f91069 0x8fe0c6880e8473)))) (q (q (q (w 0xb82127c1930ba9 0x178c52985c703b2 0x129c45741d989d2 0xfc312865484c3) (w 0xc241e08263836a 0x1b9434581dd0392 0x9543e686db0d82 0x13d40e884f104b2)) (q (w 0x174436e87b509c2 0xa0410942558a56 0x84c2d4850a8427 0x96614289148427) (w 0x1a2c31083c1007d 0xfe0c085d10dca 0xfc34183c1029d 0x7742b0857504aa))) (q (q (w 0x1a9c27a84f103a2 0x174436d86dd0f6a 0x115a01fc4e10a56 0x27bc21b82290146) (w 0x1b1c2b087bf0392 0xe6c36e87b5012a 0x1a9c0a7803f0742 0x13841e085090506)) (q (w 0x174436d86c110e6 0x25436389110a56 0xfc1cd86dd0f6a 0x142414186a7029e) (w 0x1b0443984e10782 0xfe29585d10db6 0x1a7a04ac33d0375 0x5441d540a3867a))))) (q (q (q (q (w 0xd0437683ea82a3 0x7d403f840f06ba 0x10a03fc7590586 0x1d041e185a300e2) (w 0x1acc2a089a90206 0x26f423286c10c3a 0x1b6c37386e50016 0x109405b80090246)) (q (w 0x1c0c39780030606 0x17e438d86fb11b6 0x9c1ae82f70416 0x1c4c495821d0106) (w 0xb0c1c5802b02ca 0x46c10b82150dfa 0xc441ae881d05ee 0xac014872e8057))) (q (q (w 0x1ce42e886dd0f6a 0xd7418880950bf2 0x1c9418182308053 0x1c0c38d86fb11b6) (w 0x22fc23784b309fe 0x9441f383e90b06 0x85417b802900fe 0xc441ae80950de6)) (q (w 0x22ea014c11b004e 0xbb4003402b82fe 0x1d543da8761015e 0x15a4200400788fa) (w 0xccc38a40438aae 0x1fe165871480e3 0x1ed442082190879 0x256297839d0eaa)))) (q (q (q (w 0x1c52091c1f50e29 0x6c440d417f83da 0xccc1c841b18ada 0x80c00441bb8596) (w 0x77624f85f28393 0x1bea0f6c32d0609 0x1c8c399871b0e0e 0x82e2c5871483eb)) (q (w 0x1c5210bc8d70e29 0x116c39d42198fae 0x7fe0ff87148453 0xfc0ed831b0311) (w 0x1ed437387830a2a 0xa2118c7a50dba 0x1d6438a4029866e 0x18bc13c889e84a3))) (q (q (w 0x1c5212ac6210082 0xa9c38a426586a6 0x9b62ab85950b6a 0x1c52139c5890bd9) (w 0x1e24004407980f2 0x1a5a13ac66313e2 0x1c5200fc5df003e 0x1ebc38a4247848e)) (q (w 0x64e194819284f3 0x87a10ac3350429 0x238a141c57714a6 0x126c03d4037806e) (w 0xc1c191867a80f7 0x1ed413582e68517 0xa461a2871484d7 0x1c5215fc3510e29))))))) (q (q (q (q (q (q (w 0xd2c38a42c3867e 0xb1e16387148593 0x1c52162c2c50e29 0x7f438a42018402) (w 0x7ae0f5871483fb 0x1c52165c5950e29 0x160438a42d38b1e 0x9be137871485af)) (q (w 0x1c52037c06f0e29 0xd5c38a427184e2 0x926124871485b3 0x1c52036c06d0e29) (w 0x92c38a42e38b0e 0x1d612980748497 0x1c5215bc2b70e29 0x19d438a406980d2))) (q (q (w 0xbae3fc871485cf 0x1c5209fc13f0e29 0x21ac38a42ed913a 0xae615c871485ef) (w 0x1c5217fc6d90e29 0x240c38a430f8daa 0xc4e4c987148623 0x1c52194c86d0e29)) (q (w 0x27c438a41438286 0xce642987148667 0x1c52033c0670e29 0x1f6438a42938526) (w 0xcfe3708714867b 0x1c520ebc1d70e29 0x222438a42bb8576 0xd1645987148683)))) (q (q (q (w 0x1c521a5c8cf0e29 0x1dc38a434d93c2 0x11e023871480ef 0x8121a7c7db0e29) (w 0x23f438a420584a6 0xd4642e871484a7 0x1c521a9c6630e29 0x1db438a43578c06)) (q (w 0xd8e3b2871486bf 0x1c521b2c8370e29 0x27d438a43678ede 0xdb6234871486d3) (w 0x1c520c5c18b0e29 0x1f0438a436f8fee 0xa36146871486e3 0x1c52143c2870e29))) (q (q (w 0xb438a411d823a 0xdd63988714805b 0x1c52026c04d0e29 0x3b438a41cf839e) (w 0xdee50d871481db 0x1c520d0c1a10e29 0xb3c38a40038006 0x15e02b8714859f)) (q (w 0x1c521bfc62b0e29 0x221c38a4381890e 0x7600e87148707 0x1c52130c2610e29) (w 0x9d438a41bb8376 0xe16510871484eb 0x275a1c3c1eb1489 0x2344b643898a76))))) (q (q (q (q (w 0x13841bb875f04fa 0x14542e986e70eae 0x1f603e8392811b 0xc642f284851129) (w 0x9f62fa86dd0ec2 0xb0409080bd0355 0xdb202dc1a500b6 0xc8c02540bd86b2)) (q (w 0x26fc4c8821e8097 0x2b43a387610c86 0x11c41bf41218e8e 0x28320d5c72f0606) (w 0x1c8a10fc45b084e 0x194c1078213011a 0xb5c16386cd0cca 0x1c3c43e860b0c12))) (q (q (w 0x77c0ed80ad0206 0x1e0c30e81d50396 0x1b9c25f85470d82 0xbc1cb83ad0db6) (w 0x13841ef83d70bae 0x109c18185b10a2a 0x23610f872f08b6 0xc0c081802f07bd)) (q (w 0x261c05e42138c3a 0x1c0c104872306f2 0x1e0c3b08213016e 0x175437386dd0eae) (w 0x1cbc22d84270606 0x175205ec08d043e 0xb4c2ab81db03e6 0x2f439a801b0b3e)))) (q (q (q (w 0x116c181808d0922 0x622046c21f0e5e 0x1b740ea87830f6a 0x14fc2eb870f0dce) (w 0x1cbc04683c30a22 0x23621c8303043e 0x6ac3818335020d 0xe415a40bd8b36)) (q (w 0x9ec37b81030512 0x91c03782928073 0x26dc0c6823f07d6 0x1284161885505da) (w 0xe405480b70e06 0x12c4373861d0b62 0x17b20c4c3590606 0x18cc39a85570036))) (q (q (w 0xde40c481db131a 0x1b9c3ab852b0f9e 0x23439283030962 0xcdc2ab81dc8313) (w 0x76c01086330e6a 0x6aa010c52b0606 0x74381418d816e 0x8403f818d0357)) (q (w 0x1e0c0c487230b36 0xc0c27584b10dce 0xb520c4c08d0e4a 0xc0c0c6c7470dba) (w 0x1c4123826e83e7 0x6fc1ae81bb0ee2 0x1c0c05b81f305d2 0xc0c2cd807f003a)))))) (q (q (q (q (q (w 0x1cbc105808d0e4a 0x1b4138407f8312 0x8fc12e82470012 0xb0c250806710aa) (w 0xe405480b70e06 0x1b9c3ab861d06f2 0x1c8c3e785d5052a 0xc0c2d8820b00fe)) (q (w 0x624397808d0e4a 0x5640c882688073 0xc0c2ea86e70f06 0x18741bc8033102a) (w 0xaa414c86e70eae 0xc0c3e782a30baa 0xce01c808d0e4a 0x40c387802f0485))) (q (q (w 0xba40df86450dee 0x164040402f8606 0xba02cc2d10a76 0x10fc38782d1031a) (w 0x1cbc04687250606 0xcc39180390312 0xd7416086b48073 0x67c19a81470232)) (q (w 0x2a405b87030942 0xcc391859b0072 0x6fc11e87808067 0x1c0c245866d08ee) (w 0x1ff42d786b5051e 0x155c2c4857d0e6a 0x1c94213820f0b7e 0xb442cd80bf0606)))) (q (q (q (w 0xcc39380150e46 0xbc0f980398a76 0x1c8c16880bf0072 0xbe0198727002a) (w 0x1c8c16880bf0179 0x1b743d24039802a 0xbc39780390e8e 0xbe01987270606)) (q (w 0x1c0c01cc1cd0039 0x1b743c184e5103e 0xb7c39a85430dce 0x2fc391802f0e1e) (w 0x16c40198727002a 0xe4174402f8606 0x294c14189528067 0xe600e81d90ac6))) (q (q (w 0x255438180330176 0x231a03fc303015a 0x1a74240815d024e 0xab44d8835b0c1e) (w 0x1c8c3e7823b053a 0x18743b086b300fe 0x1b9411687570f06 0xc0c2ea86e70dba)) (q (w 0x1f3c151811c8103 0x7541d2895a811b 0x2dc04684310e5e 0x20439a80230e06) (w 0x20601783030b62 0x204046c0290e1d 0x1e0c30e8088817b 0x1c8c2ea897b0dce))))) (q (q (q (q (w 0x8c38180b7017a 0xc7a05ec02f0606 0x1402081c56314a6 0x14ec08181230416) (w 0x484044872f0176 0x20438787cf0476 0x1b743b0861d0eae 0x1e0c05686e50d66)) (q (w 0x2f439a85d50dce 0xe2040c303005e 0x1d843738783045a 0x1c8c38485d50dba) (w 0x1e0c30e80ad0102 0x25542ea87030dce 0xc0c01780bd0e6a 0xc9c16985ee805f))) (q (q (w 0x8c381801b0632 0xbe017801f0e6a 0x150c36e87550929 0x1c3c2d882df0e6a) (w 0xbc38d8039800a 0x2042d387028103 0x1c9c00a87230b36 0x28ba040c02f0e36)) (q (w 0xf941ba40bd8646 0xc4c22783870372 0x1a8439180bd069a 0x1cd42a186e70eae) (w 0x1c3c250802301ca 0xbc38d8081000a 0x116c220844a8207 0x2a4085872505ee)))) (q (q (q (w 0x143878289024e 0x20541ac86e70c3a 0xc94349830b0f36 0xa742a186e70eae) (w 0xdf404080050e1e 0x1d5c0818703064a 0x1c3c18585430dce 0x1c8c017871b000a)) (q (w 0x34c0f580088207 0x42e178832901ce 0x20408181198522 0x1a7a081c02f0e36) (w 0x40c39a88e704ca 0x40e017871b0102 0x1c6c04088e70145 0x166c3ee4081805e))) (q (q (w 0x1d5c05e80a38e46 0x1cd42a181030dce 0x1c6c002870f0102 0x1e443914081805e) (w 0xf437b86eb0152 0x40e002870f0616 0x14387830b0a31 0x176208ec02f0e36)) (q (w 0x14387852d0616 0x11d425d84ca8243 0x49e00b839f0cfe 0x51e07780ab01f9) (w 0x197401b81270f8d 0x1b7437287b50d66 0x74429681210dce 0x1c3c18580b505be))))))))) (q (q (q (q (q (q (q (q (w 0x16c42b08575000a 0x1cd401187030102 0xbc38d811d0ae6 0x18643718120824f) (w 0xbc38d81270206 0x40e08e85730e6a 0x40c41686e50241 0x17d2081c02f0e36)) (q (w 0x14387882d0dca 0x216a08ec02f0e36 0x1c0c19082a30a46 0xc2c2d880230862) (w 0x1cbc04080050e1e 0x486017871b0206 0x1bdc49380ab0381 0x6fc28341278616))) (q (q (w 0x108c29c83af006e 0x16c429181270e4a 0x474081872f0616 0x1a642ab86e70cba) (w 0xfcc2b184790c0e 0x17a437286b3045e 0x17942e288b70e4e 0x1d542428761065a)) (q (w 0x1438785430dba 0x48439a802f0e36 0x55c09740378102 0xa9414b82570f3a) (w 0x158c2f483f3006e 0xcb4117893f08f2 0x1b9c3258081090a 0x1b9435986dd0ec2)))) (q (q (q (w 0x1c3c09087350a86 0xde017871b000a 0x1c8c01b83470e05 0x150c3738757017a) (w 0x40c39781210e6a 0xbc38d80050e1e 0x1b94359873e806f 0xa1c397852d0bb2)) (q (w 0x8c16f87030e4e 0x14387830b0b62 0xdc040802f0e36 0x1b94359873c817b) (w 0x2f439a854308e6 0xbc38d80050e1e 0x17d438740bd8102 0x51c3a94103800a))) (q (q (w 0x1cbc05a852d11da 0x15ec01182870e06 0x14387830b0e6a 0xf8c36286dd0f6a) (w 0x40c373861d017a 0x16c4017871b006e 0x1f7c47c88fe816b 0xdc417a8723037e)) (q (w 0x1438780ef01e2 0x40401e88ba81df 0x113c1cb80ef0d96 0x1c0c23782bf01ca) (w 0x1c3c2688773099a 0xd640f240ef800a 0x1e3415f83330696 0xc2c19d87df0e06))))) (q (q (q (q (w 0x1c8a080c0050e1e 0x3bc25e81010232 0x1ed432e87570a5a 0x2f439380b50dba) (w 0x1b9c30e86e50d66 0xc2c04080370206 0xbc38d80050e1e 0x34c19c40ef8b62)) (q (w 0x39e07383388203 0x9dc05485391411 0x4040738009069e 0x1874002870f0616) (w 0xbc38d81030dce 0x121438140e7806e 0x39c18c82bf0bd2 0x2d4077872f0af2))) (q (q (w 0x40c05e86dd0ec2 0xbc38d8081006e 0xaa05ac7270b62 0xc2c2968095038a) (w 0x2e4197402b88fa 0xac2bc83a90bd2 0x11f426980af0ea6 0x5416f80310e6a)) (q (w 0xc5c0828671016a 0x1c3c18580bd0d22 0x1b9c32e861d000a 0x1acc36e87610eaa) (w 0x20401b81030dca 0xae2d8802f0e36 0x11f42a683110e5d 0x5416f87230e6a)))) (q (q (q (w 0x1b743b080050e1e 0x1c6c04080370206 0x452018c5b1005e 0x39c2918319057e) (w 0xbc38d80050e1e 0x113a04ac0370102 0xe5c237848510d2 0x14b42af890b0a9a)) (q (w 0x1c3c2ed80950e5e 0x1b743b087b5000a 0xc439380810206 0x17ca04ac02f0e36) (w 0x151c13282d30952 0x2bc04a8734815f 0x1c6c01b80310e4e 0x14b44a34031805e))) (q (q (w 0x10f439380e70e5e 0x17a42f083190b8a 0x120426983f307de 0x1ed43aa80050e1e) (w 0x1b9435986dd0ec2 0xbc38d80810206 0x212204ac0310056 0x14b426984c507de)) (q (w 0x1c9c24180e70e5e 0x8c13282df0e06 0xac1f080950e6a 0x1b943da86b30062) (w 0x20401b81030dba 0xbc38d80050e1e 0x8438d402b8b62 0x204c39787250632)))))) (q (q (q (q (q (w 0xd94139815f0d3e 0x1c443918165093e 0x8c381817502e6 0x5cc0f840218056) (w 0x41c01580230e06 0x1c0c0b9872302ea 0xb7c387802b0046 0x862d880210e4e)) (q (w 0x15c1c481390e1d 0x7c18182e9037e 0x1c0c05b80210e6a 0x12842208725031a) (w 0xdac0758727043e 0xbe18180210e6a 0x540b980cb0e4d 0x249c4fb83ce8063))) (q (q (w 0xed434681bf072e 0x14dc01e857d0616 0x135404e87ee806f 0x24069844d0726) (w 0x7bc27d807500ba 0x1407a81ff0406 0xbca02bc49d0942 0x15c02ec505088e)) (q (w 0x1c9401b857d02ca 0x1a2c2488441043e 0x150c373865d0dca 0xbc38d80050e1e) (w 0xac01887230b36 0x89c0df805c806f 0xf429b8037052a 0x87c22087250afa)))) (q (q (q (w 0x150c373865d0616 0xbc38d80050e1e 0xde01580310e46 0x182c11282110c1d) (w 0x1974002870f11ea 0x1762cd85a680af 0x1d5402e84950e05 0x1438785430dba)) (q (w 0xc4391802f0e36 0x1c9c01087350056 0x174391402f806e 0xd7402c4037802a) (w 0x7c01980598e1e 0xc0c05f818d00eb 0x3d41e180370e36 0x5439180210e6a))) (q (q (w 0xb4403e40378e06 0x150c3a4803280fb 0x7c05f807d0e1e 0x109c29c871b0606) (w 0x1c0c01b872500ba 0x8439a802b02ca 0xde00a87230b36 0x1b742fa807d0e1d)) (q (w 0x109c29c84950eaa 0x1cd401581650e4a 0x54391859b0042 0x14840de405d806e) (w 0x17401c871b0606 0xde0108735006e 0x22c1e580f901b9 0x5f439285210782))))) (q (q (q (q (w 0x1d8436d801f02da 0x1754372868b0dba 0xe5c18480db0e36 0x1cd42d885030073) (w 0xdc393821f0042 0x113a02ec53b0056 0x6fc44180a90072 0x1754373878300ba)) (q (w 0x16c406d871b003e 0x87c01780210e6a 0xac18480370e4e 0x87c1e087248073) (w 0x1c9429b83970796 0x144004405d843e 0x38c07280d10e36 0x17422780518152))) (q (q (w 0x1b9c37287830d16 0xe43878543007a 0xac18481730e06 0x1c9c10f8725005e) (w 0x54c22a402f806e 0x73407b85cd0292 0x7c00e8075111a 0xc2c09283470e36)) (q (w 0x18743c186db0d4e 0x1cd42a186e70cba 0x3d401787230042 0xdc393821f0e4a) (w 0x1f7438d40398056 0x166c14b860f0e5a 0x3fa02ec32d0e46 0x1aa402b40758156)))) (q (q (q (w 0x19743c1807900ba 0x1c0c03a817102ce 0xbc39185370072 0x1b9c30e802b02ca) (w 0xf401087350a86 0x1c9c10f830b0e4a 0xd740dd4057806e 0x15c38d80b70272)) (q (w 0x1b9c3c180390e06 0xac0b2830b0a86 0x16401787230b36 0x1c9c10f802f0e46) (w 0x1e82017c0f5006e 0xb442cd802b02ca 0xb0c1a98452806f 0x1d844c3885500ce))) (q (q (w 0xc0c37386dd0f06 0xe638180150e4e 0x1c8c0b980310baa 0x36c38d8303006e) (w 0x8439a802b02ca 0xe1a01bc02f0e5e 0x534227806f0372 0x1c6c14582bf04ea)) (q (w 0x1c9c381803900a2 0x59400a81730062 0x1b9c3c1830b0e5e 0x1c3c05180318a86) (w 0x8439a802f006e 0x2dc0d540398056 0x7544a482e90ae6 0x1c8c01c871b003e))))))) (q (q (q (q (q (q (w 0x1b743c187b50062 0xc2c29685430dce 0xbc39780370e1e 0xbe01087350056) (w 0xc2c00f822d00fd 0x1b743b086e70f06 0x7439140318a86 0x1c3508726806f)) (q (w 0x1c6c29680370ae6 0x1c8c2a186dd0062 0xac0c081750e06 0x1e0108735005e) (w 0x1e0c3b089870039 0xc0c2ea86e70dba 0x1c38780db0e36 0x60439180210e6a))) (q (q (w 0xac01781750e06 0x60410a8722800f 0xac01781750e06 0xc41a3871a8073) (w 0x1c39780390e1e 0x6040ba87230e06 0xac0108735005e 0x176c47b82e0800f)) (q (w 0x862f288030bd2 0x332015c3230609 0xbf4127402f82b6 0x70c16d88228063) (w 0x26c10286668073 0x1a4202bc5fb01d2 0x145c3f4855b018a 0x14cc0324059943a)))) (q (q (q (w 0x1b9c3ab83f50546 0x74c1e3405d860e 0x16ec47689ed0e96 0x31a032c5330aca) (w 0x89c00682dd01f6 0x7343ff83150482 0x614025860e801b 0x123c1f88a0e8097)) (q (w 0xaac41c4075886a 0x17ec2f640798a36 0x1fe2b4851880fb 0x1bec38d80d70f21) (w 0xc1c18583010e46 0xd43c987228103 0x13bc31d8722812b 0x1d5c254849f0afe))) (q (q (w 0x6c2e986e70b22 0x8c38180950e36 0x1c37d852d043a 0x1c0c11987228137) (w 0x1d840f6802b130e 0x17d437386dd0f06 0xae296809b0e6a 0x26e36e87b51459)) (q (w 0x74381848b04d5 0x26c36e87610aca 0x28e39a85f50a5a 0x1bea055c2eb1431) (w 0x28c3998007059e 0x1cd42fa809b0522 0x265c3e482f08137 0x1c0a057c3310147))))) (q (q (q (q (w 0xbc440480a90bce 0x1c399856d0662 0x1cbc18880af0df6 0x1cd42fa86dd0136) (w 0x2be1aa82348137 0x119a05ac0050069 0x17dc22d849f0432 0x1c1b5826501da)) (q (w 0x89a05ec0b50df6 0x240df809f00ca 0x1c0c19989db0316 0x19743da868904ce) (w 0x1b9c36e86e30eae 0x14b405e87350bea 0x1c3c1578439060e 0x1bec0038733000a))) (q (q (w 0x1c399807f016a 0x1c3c18380b50df6 0x128c1c14065800a 0x2f601a86fa813f) (w 0x1cbc0328727002a 0x42c3934065800a 0xa44002870f0136 0x31614882ce817f)) (q (w 0x8640fe80030011 0x32e39180bf0f2e 0x204066c07f0e65 0x1a84393809b0046) (w 0x32c39180050e1e 0x1f42040c72f00ca 0x2a423f86df0eaa 0x26c1a4879100ae)))) (q (q (q (w 0x1c8c002870f0a5a 0x1c0c39780650196 0x1c9a02bc4390102 0x33202bc0570f3e) (w 0x15c37d830b000e 0x1c8c002870f0692 0x15e39780650196 0x1cd42fa832d109d)) (q (w 0x32c040870300ae 0x1c3c397852d00ca 0x117402d4057800a 0xbc2032c59b00b7) (w 0xdcc2e1806504fa 0x1c37d80df018a 0x1ed402b87250e5e 0x1438785f50dba))) (q (q (w 0x1403f870e80cb 0x1bec18580bf0e66 0x194002870f0e5e 0xc643cf40658e6a) (w 0x14b403280c5060a 0x1cd42fa86dd0e5e 0x1c9a032c0050e1e 0x1438780650136)) (q (w 0x6fc4ed870280cb 0x1ccc39386af04ce 0x15c3928007002a 0x1c3c2fa86e70eae) (w 0x1cd40328723000a 0x140328723017a 0x1bdc0b9870280cb 0x187417a80a901ca)))))) (q (q (q (q (q (w 0x6fc0e886e704ca 0x1ccc39386af0bb2 0x2d437d8007002a 0x1c3c397852d060e) (w 0x19402b8725000a 0x185c237844e8103 0xc2c41d81750152 0x1c0c0728896816b)) (q (w 0x1a2c43f8397016a 0x176437386e50c3a 0x1cbc29680ed0bf6 0x19404087230692) (w 0x15c392803d0616 0x1c39980050e1e 0x744153865a816b 0x1c3c0038733016a))) (q (q (w 0x15c392872f000a 0x2d404a86fa816b 0x25603280050e4e 0x1a9422180a90f21) (w 0x11bc2ab84f90d7a 0xd2429685f10bde 0x1c941ce80810e46 0x744032809500ae)) (q (w 0x2d6002870f0e5e 0x2d446d85350bf5 0x1c8c03280050e1e 0x1c9404a839d0102) (w 0x21fa05ac72f00ae 0x2f62fd85d90c62 0xfac38188510925 0xd8c2f889eb046e)))) (q (q (q (w 0xc2c16f803d017a 0xe7405a80c50df6 0x2043918349012a 0x14b402b872500ca) (w 0x15e002870f0e5e 0x1c9c032c0b910b1 0x11bc11b84a90e06 0x15c1a48813057a)) (q (w 0x1c39985330616 0x210a040c0050e1e 0x256057870302e6 0x20439180150e4e) (w 0x1ccc29980570702 0x1438786fb000e 0x1c9c04a82868103 0x14cc02b8723002a))) (q (q (w 0x1c3c37d80070e66 0x6cc2d24095800a 0x34c418800901e2 0x51c39f88210152) (w 0x16ec09a83eb083e 0x17cc44d859304da 0x1b8c344861d117e 0x1b9c32e82a70d52)) (q (w 0x1b9435981750e82 0x14cc18585fb0bb2 0x1ccc04080050e1e 0x8d438186fb000e) (w 0xebc04a8349050e 0x34c3c840af80ae 0x28440f782030012 0x2541d780af0952))))) (q (q (q (q (w 0x15240a840af80ae 0x1ee443f84750b76 0x1c9401e86170836 0x1aa40ba8741015e) (w 0xa1c11a82a70e06 0xd2402b84eb0e4e 0x1acc34586e70cba 0x176437186890dca)) (q (w 0x14cc18580950bf6 0x1c3c37d80070e66 0x15a01ec081000a 0x2be04a83491012) (w 0x2bc381847f00c9 0x20404a85fb007a 0xc2c00387330a66 0xf6002870f0df6))) (q (q (w 0xf402b83490145 0x19401a872280cb 0x15a01ec03d000a 0x1741a64065868e) (w 0x19439180150e4e 0x15c37d80070e66 0x1c3c01e87350bea 0x1761ec8703000a)) (q (w 0x205c4cb87990391 0x15c04d87270662 0x15e01e80050e1e 0x1bec00382670e65) (w 0x17402b8723006a 0x1cd42fa86e70eae 0x16002870f007a 0x142a01ac48d07fd)))) (q (q (q (w 0x14dc124817f0d36 0x291c3bd87250012 0x1c37d845d043e 0xf42458726807b) (w 0x11bc24280910a96 0x55401a80210d22 0x5a4307824106f2 0x1b6c36080b10e5e)) (q (w 0x1cb434a84790c96 0x1ccc36e87610f06 0x17d437387571492 0x1438d83010656) (w 0x4e42e5803c8043 0x122c094812b0e4e 0x1e0c36d86c108de 0x1c6c18085f50dce))) (q (q (w 0x148c12c4035800a 0xa1401a85e50b86 0xa74339837706fa 0xc04058872f0042) (w 0x1b9c3ab86db0d82 0xcac2fa86dd0ec2 0x8639980050e36 0x73415c80710155)) (q (w 0x1e0c002871b0132 0x17d436e87610dce 0x1c8c39980070df6 0x57c02d40358042) (w 0x122c2cd81a50e4e 0x1c8c01a846f090a 0x1ccc00386fb0042 0x1e0c3b081fb043a)))))))) (q (q (q (q (q (w 0x17d419586e70dba 0x86002871b0602 0x1cbc165807d0e45 0x16ec52682a7055e) (w 0xfec1f883f70e4e 0x1b743da84890906 0x14cc2e986e30d12 0xd6002871b0602)) (q (w 0x155c15381cd00c1 0xf62fd807d070a 0x15e15381cd0add 0x16e42d0824b0aa9) (w 0x10642e986e30d12 0x12f4267405b8596 0xa7c158860f02d6 0xf420c81a100b6))) (q (q (w 0x1e0c39686e50d66 0x1b9c3308057006a 0x1c6c18085330ba6 0xf60108735000a) (w 0xf402bc1310e4d 0xc040108735006a 0x13ca01ac0050e36 0x1ed40ea864d0ab2)) (q (w 0xc0429985d30dba 0x27a420b85b8807b 0xabc1778169050a 0x1c8c2ff89991492) (w 0xf8401e872f006a 0x1a7437186890eae 0x174c37387830e5a 0x1438d83010a66)))) (q (q (q (w 0x1bb404f83ea806b 0xa042a983450fda 0x2664177835902d2 0x1cb432e87570bfe) (w 0x14cc2e986e70f06 0x1cd4002871b0602 0x914379403d8042 0x7342ae825b066e)) (q (w 0x16e002871b054e 0x944393846f0261 0xf4391805b0342 0x174c37386610a8e) (w 0x1438d83010a66 0x230a02dc0210e6a 0xd7c37d405d8186 0x18a40bc801302ea))) (q (q (w 0xe1412885fb08de 0x1cd437286b30c96 0x1cb402d86910042 0x14cc2e986e70f06) (w 0xd4002871b0602 0x174c373865d0fc6 0x1438d83010a66 0x154c3f682f68027)) (q (w 0xf41ac81690502 0x4c391899905de 0x19743ab80210e6a 0x174c37387830e5a) (w 0x1438d83010a66 0xd7c0fb80428027 0x2dc39386fb03ba 0xba43f685570186))))) (q (q (q (q (w 0x1cbc03f81d51292 0x1e0c01087350026 0x174c36e87b50dce 0x1438d83010a66) (w 0xb340ba80168027 0x11941f581e300ba 0x155c2ac85670d0e 0x1b2427984f50c26)) (q (w 0x220417285cb05b6 0x2dc299830103aa 0x1c9a00bc0050e36 0x85c0d0846f10b2) (w 0x2dc00580170e5e 0x1bec17b81430012 0x1c8c1af835d0006 0x4c18c831d064e))) (q (q (w 0x1e0c30e87550f6a 0x14cc2e986e70dba 0x1cd4002871b0602 0x406e40038042) (w 0xf341e484bd0022 0xd8434884150992 0x289c01c83c1029e 0x12a42a387010e4a)) (q (w 0x1a9c00381310e4e 0x1b94359868b0db6 0x1cb4110846f0a46 0x162400d85ef0632) (w 0x1e0c002871b0602 0xc39985f50dce 0x15a000c0210e6a 0x11bc18c8001093e)))) (q (q (w 0xc0411085890bde 0x1ccc002871b0036 0x601087350006 0x1fb4174802b0281) (w 0x1c6c18081d50632 0x17d43738783000a 0x3b2008c0210e6a 0x1c8c51287270056)) (q (w 0x1cbc0ea8011010a 0x17d437387830002 0x1ccc003801b0df6 0xc0401087350006) (w 0x12a2000c0050e36 0x1c5f1057a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,335901),(1,1153060608197435580),(2,181),(3,1974297),(6,29233467464290236182257193640687393653239308369948),(10,5704785945),(12,11363505130768479723525),(14,12953296940),(15,8389107765),(17,16980517021),(18,76169410694408229462908969),(19,12953395353),(20,16980123817),(22,39881485072767203793399480463261737004),(23,3911142141423495249943),(24,4612068860133869264941),(25,762629400663138541107864215572),(27,10536615980),(29,626462040823667172934263701540),(31,454916893577846829),(34,7969952794534355280005),(35,59243600827226212229226540),(36,1085495068914426019),(37,3434484917709230877736764499090424384456982544),(38,64382716246791293414449196),(39,7379458821943351320629),(40,93095147130448906197336105),(44,7708078258234935765306070851297321),(47,51177813418726206557402515830219276313),(49,1697914240902013001),(51,10940031020),(52,86321394720812),(53,76472122102460217629507729),(54,86321126219820),(55,112710479093804),(57,76473007685816483275055252),(58,56831149712629875256541148264530493468),(59,1139536613497610284),(60,4612194971369131671597),(61,1139531114865729684),(63,508962286988533801),(67,4828252908898573475156243050080639426922512408),(68,6491133728861120664053764839383060),(69,14020088504801452064824),(70,16980123688),(71,871541827770210224452214833184),(73,508942496181854240),(75,1783461189855322142),(80,959372833770864736),(82,5792966745419567145029),(83,257513593281428583725477896214),(86,11363464596172608577555),(88,563005482517045277),(96,508942496182009897),(99,25388696716618210033680388),(100,8892375589153815076960),(103,1787984580960362514),(106,89070979195029),(112,51682751332408),(118,1153060607123488812),(132,1139531116745236676),(135,846783026947613637706787659801),(137,1044961018974068872),(139,1638505),(141,1139516821214666848),(143,841831266790481125456115646484),(145,125905424130092),(150,517280375533227853162701345636634838974468),(153,125907571646597),(155,7416352313939464454240),(157,119697676230352541602906172),(158,12101951383608974975046),(159,66497856761725583470239788),(162,1139527813981954144),(176,1044961020785565733),(177,454914145604149284),(187,4169347002364370198557),(193,436884902009708561),(195,37783064370525569775239221),(199,9445723876418527166497),(201,13909408028263425941549),(204,88521223381088),(205,95668317397088),(206,88521223315552),(209,162185079373900),(211,13134969048988400787507),(212,4612235519711112560696),(214,1139539913710674077),(215,348491185207606893697861697012445299015705),(216,309521886228059706292514955300),(218,108209708009452894366793762),(219,3791545928243326630945549418455018546806431762),(222,37782769168561251505381401),(231,344403642764254628686905605973245791305772),(235,1139536610343297068),(236,517280375533232808550152454835685827125266),(240,309519165702315779799353040921),(242,855787294166327428),(243,905316444572688480),(244,34637233766416),(250,8855301945475287752749),(251,1157564205340827701),(252,881506399428720139384459272237),(256,125905155432492),(259,12987070831176427577376),(266,12953395357),(269,1783494180170711116),(272,1139543212245614645),(273,4612235510912268042269),(276,1031445275242733664),(277,4612194980715181867064),(278,563003285842657336),(280,30528955991957792899899437),(283,139103926198429),(284,527420490967862231975321837618),(288,11806208970289970487328),(294,3578961118364319547417),(295,4612068857384821760045),(297,139104060407852),(298,293356263659285838963722365673792960202945048973803524),(304,1139536610342993964),(305,487338849888224318323294210960226886287364),(313,9445872508951535984736),(316,1153060608197230636),(321,6247291680113026431233113192546308),(324,10330460438842279403540),(326,140750441652268),(333,13577312602188096593965),(336,29319845619331284930469913),(345,4169256927623244881937),(347,97318524493868),(349,72846230087330767511265324),(350,1153060608600219836),(352,132504104607902),(353,12684861484),(354,97318121644076),(356,106115556941868),(357,139104127590444),(362,25233530936),(364,139100905775148),(369,139104127639596),(371,10537271340),(373,12617900076),(374,129205368234028),(383,8707655926495816327212),(390,4612172460519162609720),(391,11342733356),(394,11363487112521276825641),(414,1139538264442871852),(415,52594176822995018876870700),(416,139101979516972),(424,76472122102469014192365612),(427,132504104468524),(429,933436109466796060207466356752),(435,1139540462392287276),(436,1139530566787637292),(439,69218862247107579478057004),(445,1062975420436095020),(477,37783101282014371338551321),(520,7221300424120186246954465341382701),(526,4169256927623245045792),(528,1693415589076705305),(532,114912455172192),(538,188022730219590),(556,292768064196550681),(557,119311307448416),(558,119311307055200),(560,119310501748832),(583,32040076413534074370097180),(591,139103053717600),(592,121510330343520),(594,51682550030392),(595,139103053258848),(604,206715769782313),(609,141304157569121),(620,90673421260580225223573545),(627,1612350796187107398),(651,1711436583985127484),(685,1711436585461702716),(693,14020088508101597700156),(710,34156139369251541522776109),(725,292766964349378585),(731,4169419057209830449197),(758,1153060608667197536),(762,3080233),(766,562996686424023069),(768,93091014645394101443600404),(772,216056316706820),(782,3547417),(787,4612100382582213353492),(794,188022797279305),(796,97318457319579),(798,3252503),(800,563012079385419817),(804,111225344855152483302449200),(806,454917992216961065),(814,3547433),(815,3481901),(816,3547437),(820,188022193176598),(825,96717644530285399291330589),(836,3481969),(837,3514697),(839,7647102322350059201193706504093716),(841,11806208974137992618001),(843,138551350501429),(849,3911146645022182850576),(851,3383639),(856,37783064348007571638386741),(857,3514721),(864,3383655),(873,106114684526745),(896,1085497267938042057),(901,145688377933840),(904,141304223498304),(908,25691629174821564790792213),(910,96717644530288698027581469),(911,139104060350621),(917,8892362020624934641717),(923,96718234826099056733233197),(931,3416373),(936,3449141),(938,3416405),(939,3547457),(941,1031441426146467993),(944,3416445),(947,14020088508100255383581),(949,3837337145230307532829),(959,1153027620096778397),(961,3547445),(962,2531384),(965,3449209),(977,25233858616),(978,25233760312),(981,959377231817367688),(982,2398355981899217051668),(986,3416421),(993,12752068771),(998,3837215534296473141280),(999,292766964886405152),(1009,732918838097174094407449026601),(1010,1433769),(1011,140754468700317),(1012,14020088508100792393788),(1014,16980090924),(1016,12617769117),(1032,1044961021926908037),(1034,34637703528464),(1037,93091900048575593386975268),(1039,93090424327065744601022489),(1041,3837193014099111723044),(1043,270246767524986900),(1044,4611978783193049743380),(1050,3837193014099111723028),(1055,1531279404348022804),(1066,990879889489035308),(1069,31435650271097623081779229),(1082,12101573072442572193860),(1100,10201014325),(1103,732894659137843769623208861704),(1108,93090424327065744601137177),(1112,1139531112986681484),(1114,1139531116745236628),(1140,141304223629408),(1141,96718234970215894344990737),(1152,1139536613564973213),(1170,1697253590914048327684),(1188,7221300422609028972433430093930532),(1194,563003283292266521),(1200,6936691930377474965644),(1201,96717644530287598515912729),(1208,7221300421399992323735570958688292),(1214,436895897461628957),(1218,3837174995301750325284),(1219,114859316620744659197927469),(1223,1711436585059000380),(1228,96718234826099057001668649),(1240,119997251354087041779703833),(1243,120409275465885),(1256,990846897965473845),(1281,139103052759068),(1283,990910679572824210),(1299,270246767524814867),(1304,972863841443668104),(1305,8449581680389965291656),(1310,14295474323),(1315,8449599696438547390597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1798905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c39986410039 0x4638180050e36 0x1e0c01980a90141 0x7c18085f50dce) (w 0x1cca009c0050e36 0xc040c9805906ae 0x1e0c002871b003e 0x17d436e87610dce)) (q (w 0x1b4c3f882c0802f 0x6e3818733066a 0x16c432084c30519 0x5c39380130036) (w 0x177c00886fb032e 0x46002871b0e06 0x1b9c32e87e3006d 0x8c39985330ba6))) (q (q (w 0x1c8c18080110e6a 0x438180050e36 0x4e17c807e8023 0x60c4c2816f03d1) (w 0x1f3437380870182 0x73407a82f90972 0xa8c002871b0636 0x1c0c01187330022)) (q (w 0x8c399851f0002 0x1cd200bc0010e06 0x6e002871b0c82 0x155c29b87010e49) (w 0xb6c39785e3001a 0x1c9c18a89870b8e 0x1d5c3c1865d0ec2 0x17d437386dd0326)))) (q (q (q (w 0x5c39a801b0e66 0xbe4000831b0546 0x36002871b0022 0x1438d81870e55) (w 0x258415d40178e66 0x19c51e800900da 0x5c39380d90586 0x1438d869705f2)) (q (w 0x1ccc011873506d6 0x4b4063401b8e06 0x6416d82dd0ae2 0x263c17482e109e6) (w 0x754326852d12e2 0x1ed43b0801b0e5e 0x17d437386dd0f06 0x1ccc01187350d2e))) (q (q (w 0x1c6c17c836b0e06 0x1c2a00cc0f5000a 0x227c3048041041a 0x5bc32e80b304aa) (w 0x24c373868f130a 0xd640fb84b902c6 0xb8c17687270016 0x11bc25384ad0012)) (q (w 0x1ac09f833f07d6 0x35403d8083032a 0x19c17382eb0fe2 0x14a40ea802505b2) (w 0x1c6c17c836b0e06 0x6415780f5000a 0x2e0088001001a 0xd64161806703c9))))) (q (q (q (q (w 0x1b9c3ab87031332 0x1c6c17c80190972 0xd0403b401b800a 0xdac002871b0d2e) (w 0x1cd402c87268043 0x1438d81d7005a 0xae10085b1043a 0xb6413c81f704c1)) (q (w 0x364015801a805b 0xb439a80590e4e 0x1b9c36e87830ec2 0x1c6c17c836b0972) (w 0x1c0c0108019000a 0x4006800b0e5e 0xa84250400b8022 0x1c9c01082f908de))) (q (q (w 0x36002871b002a 0x26c42ad856b0275 0x258c33b87470ec2 0x215200cc2af05f2) (w 0x17d200dc37d02ca 0x6a015c7470dba 0x840038733055e 0x1c6c17c8051001a)) (q (w 0x3600a8727000a 0x3433c878b0be9 0xda2006c7030056 0x1c6c17c805100f6) (w 0x12e200dc2d9000a 0x9400d87470dba 0xdac381800d0e5e 0x1c9c002871b05f2)))) (q (q (q (w 0x360038733002a 0x3400380130e65 0x44000800b0df6 0x1eb2009c0050e36) (w 0x1cc4db80a906b2 0x1c7c1a1859307d6 0x1bec00a8727035a 0x123a00dc0050e36)) (q (w 0x1bc412f85e907fa 0x1d442ee85db0cbe 0x15b440d81b10cd6 0x5b413f804a8043) (w 0x1cdc120869309b2 0x1bd43ab87830cc2 0x6401085c70bc6 0x1cbc00d87350ada))) (q (q (w 0x340e6831b0026 0x1c00a8733055e 0x4417c800b0df6 0x1438d80010e06) (w 0x2e05b87028003 0x1cba006c19b0219 0x30c05887271466 0x15409b81990e06)) (q (w 0x1c8c17e873508c2 0x1c6c000870f004e 0x32008c0a9000a 0xba006c45d0fca) (w 0x5c33487e90a2e 0x22c00687270c6a 0x1a9c054801f0782 0x175436e87610db6)))))) (q (q (q (q (q (w 0xbf439a80110e4a 0x438780270e46 0x1c9a006c0050e36 0x8ac23784a10d62) (w 0x1c0c0cc80a510aa 0x3439780b1130e 0x1b9c36e87830ec2 0x2a400887250baa)) (q (w 0x1c8c17e8735003e 0x1c6c000870f004e 0x10d40d1400d800a 0x45c1e0808b036a) (w 0x1b043b085e307f6 0x171c2e582db0d4e 0x20a431386db0dba 0x1cd400f87250baa))) (q (q (w 0x1c3c013872305fa 0x34002871b0002 0x1c0c5188008801b 0x44c39385fd0266) (w 0xbf439a875b0a7a 0x1438d80270e46 0x1c3c006805508c2 0x66408840118002)) (q (w 0x4439780b10e06 0xbf4006846100aa 0x438780270e46 0x36002871b0e6a) (w 0x1c8c38181db0039 0x7c0f080b10776 0x46002871b0606 0x4e00082150e1d)))) (q (q (q (w 0x5439384a10451 0x4439780130e46 0x1bec00387330786 0xba2009c735001a) (w 0x1d841d785e302c2 0x1b7439385c70f06 0x1e8c0de88350dce 0x4c38180b70a36)) (q (w 0xf0c008872f0a7a 0xc0c39a801f0e1e 0x1c39980050e36 0x46000800d0df6) (w 0x209c31385cd021d 0x1a9c39280b70ece 0x1b743b0855b0db6 0x7c18180110baa))) (q (q (w 0x1ccc39a80050e36 0x4e00686fb000e 0x17342f183fb021d 0x1a9c41386270b8e) (w 0x1b743b0855b0db6 0x1c6c00f83030baa 0x1c3998735000a 0xb9c0ce8854802f)) (q (w 0x1d42f285e90506 0x2b405480bb0782 0x10e4002871b003e 0x14c400b87030942) (w 0x1e0c36d86a70e4a 0x156c372868b0dce 0x442ea86dd0ec2 0x1438d801f0606))))) (q (q (q (q (w 0x1bec00387330e6a 0x207a009c013001a 0x1c9c12788a9036e 0x1d5400084eb0026) (w 0x1b9c3c180ad0dba 0x3437d83030baa 0x1438d8735003e 0x33c1cd821a8027)) (q (w 0x1cbc1dd822b0352 0x1d84056855b0026 0x175437386dd0f06 0xc0c39980110e4a) (w 0x7c00686fb000e 0x36002871b0e6a 0x461b481cf1169 0x5340a582b70c71))) (q (q (w 0x6fc008806f06a2 0x1c6c0ed82d9093e 0x22008c72f000a 0x4407180d100ce) (w 0x1cbc002871b03b6 0x3f413d89248023 0x5cc15984590f9a 0x1c3c05b80290e46)) (q (w 0x40038733001a 0x8e2009c0050e36 0x155c2258109034e 0x4422d836706d2) (w 0x46c39180150e4e 0x4c3818a0305b2 0x1b9c36e861d0f6a 0x3438785250842)))) (q (q (q (w 0x72c00080070e66 0x1c6c39781df03b6 0x1a404e4013800a 0x14c0ce8429058a) (w 0x1c9c38182e70022 0x46c3918015063a 0x1c6c0ed80130632 0x1cbc006870f000a)) (q (w 0x1a445840118002 0x1c0c1738369033a 0x5418e84110e4e 0x1c3c18c811b0e46) (w 0x1b743da8525001a 0x400387330842 0x94a009c0050e36 0x7e43938557093e))) (q (q (w 0x1ed4009881f1292 0x3429284210dba 0x1c39980050e36 0x5e01487228027) (w 0x663818a030fcd 0x23a200dc03b0019 0x1c9c06180190b6e 0x1c8c18d81db0036)) (q (w 0x4387800d0052 0x180405480050e36 0x4c37d80290e46 0x1c3c002871b03b6) (w 0x215200dc00d0002 0x2a406187031406 0x1c9200ec0050e36 0x1d5400e883f03ce))))))) (q (q (q (q (q (q (w 0x1bec0cd85d50dba 0x1c3c0148723002a 0x343f682eb0002 0x514503401d8036) (w 0x4387830f08ba 0x4a010c00d093e 0x1c9a008c72f0022 0x1bec00d801d0042)) (q (w 0x463c2872f0022 0x4400288990e35 0x9c17e87228027 0x1438d80110026) (w 0x208a008c0010e1e 0xb6c13089d1038e 0x30c38c87031406 0x19a4273815b023e))) (q (q (w 0x3427583c1094a 0x1b04353851b01ea 0x1e8c36e87550db6 0x1c6c013872305fa) (w 0x1c3c008842f000a 0x28c438140138002 0xecc19e800902ee 0x15429e811307ba)) (q (w 0x1c6c009872508c2 0x9c391800d000a 0x4e000870f0022 0x163420e8413031d) (w 0x17b44e885570596 0x4c393849f08ba 0xbf400684eb0a36 0x1c3c01387230022)))) (q (q (q (w 0x6e002871b0002 0x11bc39381170ed5 0x9cc29d80c90e06 0x6c39980230442) (w 0x1c6c013872305fa 0x1c3c008800d000a 0x172c131401b8002 0xf2c1748827001e)) (q (w 0x112422583970152 0x291c1e080090366 0x11740a289d10e4a 0x1e0c345849f0eb6) (w 0x1b9c37287270d82 0x146c3d180130db6 0x1c8c17e801b11d2 0x1438d80f5004e))) (q (q (w 0x4427580010e1e 0x9ec40a400f801a 0x2dc22c85ab0512 0x24041f5401385f6) (w 0xd641a181ad136e 0x1c6c17d82610e6e 0x1bec00a8727000a 0x6c00987028037)) (q (w 0x27443ab861d0566 0x1c9c2ec849f0dce 0x1c6c38882fb002a 0x3400884eb000a) (w 0x3c37d80070e66 0x10740b980188027 0x127c2f689d10596 0xc0c27580150e4e))))) (q (q (q (q (w 0x5e00b80050e36 0x1c3c392851d0026 0x1c3998011001a 0x4e000800f0df6) (w 0x4400680170e1d 0x3c37d80070e66 0x127c11440178002 0x5c38880150e4e)) (q (w 0x1bec008800d0026 0x4046400d801e 0xa6c1fc86a2801f 0x21d4273864911d6) (w 0x1ccc18d82ab0836 0x1a2c3448023005a 0x1b8c38186c10eae 0x38436d86e70dca))) (q (q (w 0xbf416a852112fa 0xf0400680050e36 0x1c3c39380290e46 0x2c04440118002) (w 0xc18c82fd035e 0x1b9c30e87830eae 0x1438d85210ba2 0x25c165837a8017)) (q (w 0x3cc3e1863d0012 0x216c38e815906b2 0xbf40088a27014e 0x14842e886e70eae) (w 0x1c3c00680050e36 0x4f422740138002 0x8c25680d90e66 0x1bec02780130e06)))) (q (q (q (w 0xc64372868b0016 0x1c8c0fb80030ba2 0x1c6c29083c1001e 0x34000870f000a) (w 0x3b2001c7250022 0x14ac031400b8fda 0x1438d82fd0f4a 0x4400587268023)) (q (w 0x3c39181f7007e 0x1c9400680050e36 0x8da001c0030e5e 0xb642f885ef05c6) (w 0x8c39985250822 0x3e002871b05fa 0x25f439382310015 0x1e0c0fb800f0e06))) (q (q (w 0x175436e87b50dce 0x9c391800d05fa 0x1438d80010e1e 0xd0c15e8236801f) (w 0x1c9c4be87030fce 0x7dc007872f0eb6 0x1438d80270e46 0xc00680010e1e)) (q (w 0x7d40fb800a8007 0x1c9c00380050e36 0x3437d8723002a 0x438780290006) (w 0xb242b681d88007 0x1e0c3b0877f015a 0x8b437386dd0e06 0x130c18185d512aa)))))) (q (q (q (q (w 0x1ccc002871b003e 0x1c3c01386fb000e 0xc39a800d0002 0x3e17e85d48017) (w 0x2c39180050e36 0x17a008c7470dba 0x9ec3b0835b0ab6 0x175415987cf0dba)) (q (w 0x1c0c0824d0e66 0x1cd4006801f0002 0x2c39182fd0006 0x22003c0050e36) (w 0x3640268013861e 0x2c43b08703130e 0x3c3d5872f0dba 0xc39a80550eb6))) (q (q (w 0x1c6c005872305fa 0x4400386fb000a 0x11a00ac0010e1e 0x1a409f8045088a) (w 0xb0c1738009032a 0xbf44c3830f147a 0x1c3c00786dd0ec2 0x1cd400587230002)) (q (w 0x364002871b0006 0x5e00880070df6 0x22009c36f0025 0x1c3c29d80491022) (w 0x1e400940098002 0x1cbc02780090e66 0x5417e8439002e 0x1c3c00880070df6)))) (q (q (q (w 0x1cd400587230002 0x1e002871b0006 0x176c103827b011d 0x5ec339871d090a) (w 0x1acc00387030446 0x1c9437386e50eae 0x7c17e8015001e 0x2c39180050e36)) (q (w 0x1e0018735001a 0xb9c09182c505fd 0x155c2b287030e5e 0xc344be86b10062) (w 0x1c393847d05fa 0x1cd400f800b0e46 0x4387800d0006 0x50e36))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h63 h64 h75 h89 h91 h92 h93 h122 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u43 := (R (R (R Z4146 u63 63) u107 107) u127 127)
  have u51 := (R (R (R Z4161 u63 63) u115 115) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1798905 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z909,(R u101 Z1932 101),(R (R Z3312 u124 124) u127 127)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1146 7),Z2343,Z3632⟩,⟨(R Z571 u44 44),(R u60 Z1409 60),(R (R Z2589 u113 113) u122 122),Z3978⟩,⟨Z777,Z1635,Z2783,Z777⟩⟩,⟨⟨(R u65 Z65 65),Z992,(R Z2033 u39 39),Z3352⟩,⟨(R u1 Z389 1),Z1191,Z2368,Z3710⟩,⟨(R u93 Z644 93),Z1514,(R u60 (R u51 Z2655 51) 60),Z4077⟩,⟨Z801,Z1728,Z2806,Z801⟩⟩,⟨⟨(R Z163 u3 3),(R Z1021 u92 92),(R (R Z2141 u44 44) u58 58),Z3432⟩,⟨Z457,Z1217,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3784⟩,⟨Z694,(R u93 Z1535 93),(R (R Z2694 u115 115) u124 124),Z694⟩,⟨Z865,(R u51 (R u43 Z1773 43) 51),Z2911,Z865⟩⟩,⟨⟨Z267,Z1103,Z2267,Z3534⟩,⟨Z483,(R Z1310 u58 58),(R u57 (R u51 Z2490 51) 57),Z3861⟩,⟨(R u71 Z739 71),(R u93 Z1582 93),Z2760,(R u71 Z739 71)⟩,⟨Z887,(R u37 Z1875 37),(R (R Z3179 u58 58) u64 64),Z887⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z915,(R u101 Z1937 101),Z3319⟩,⟨(R u7 Z340 7),(R u71 Z1163 71),Z2347,Z3656⟩,⟨(R (R Z593 u75 75) u92 92),(R u60 Z1413 60),(R (R u51 Z2615 51) u59 59),Z3993⟩,⟨Z785,Z1647,Z2790,Z785⟩⟩,⟨⟨(R u65 Z70 65),Z997,Z2055,Z3375⟩,⟨Z440,Z1196,Z2372,Z3746⟩,⟨Z665,Z1518,Z2660,(R (R Z4152 u63 63) u127 127)⟩,⟨Z805,(R Z1735 u33 33),(R (R Z2830 u39 39) u63 63),Z805⟩⟩,⟨⟨Z181,(R u93 Z1054 93),(R (R Z2164 u105 105) u122 122),Z3454⟩,⟨Z467,Z1222,(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨Z702,Z1539,(R u37 Z2703 37),Z702⟩,⟨Z871,(R Z1839 u44 44),(R u57 Z2926 57),Z871⟩⟩,⟨⟨Z287,Z1109,(R u37 Z2291 37),Z3566⟩,⟨Z488,(R Z1314 u58 58),(R u57 (R u51 Z2503 51) 57),Z3866⟩,⟨Z761,(R u93 (R u91 Z1591 91) 93),Z2766,Z761⟩,⟨Z894,(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64),Z894⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u51 Z924 51),Z1957,Z3324⟩,⟨(R u71 Z362 71),(R u71 Z1175 71),Z2356,Z3665⟩,⟨(R (R Z597 u75 75) u92 92),(R (R u93 (R Z1495 u89 89) 93) u125 125),Z2647,Z4011⟩,⟨Z791,Z1656,Z2795,Z791⟩⟩,⟨⟨Z155,Z1003,(R u57 Z2070 57),Z3385⟩,⟨Z446,Z1201,Z2376,Z3760⟩,⟨Z678,(R u93 Z1527 93),(R u60 Z2664 60),Z4163⟩,⟨Z810,Z1753,Z2859,Z810⟩⟩,⟨⟨Z185,(R Z1072 u69 69),(R Z2169 u122 122),Z3496⟩,⟨Z473,Z1226,(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨(R u7 Z713 7),Z1543,(R u101 Z2729 101),(R u7 Z713 7)⟩,⟨Z877,Z1860,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),Z877⟩⟩,⟨⟨(R Z295 u69 69),Z1126,Z2330,Z3604⟩,⟨(R u43 Z500 43),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2562 u58 58),Z3876⟩,⟨Z769,Z1609,Z2770,Z769⟩,⟨Z901,(R u37 Z1907 37),(R (R Z3207 u122 122) u125 125),Z901⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z954 91),Z2025,Z3335⟩,⟨(R u71 Z368 71),Z1184,Z2362,Z3689⟩,⟨(R u93 Z628 93),Z1500,(R u51 Z2651 51),Z4030⟩,⟨Z797,Z1723,Z2799,Z797⟩⟩,⟨⟨Z159,(R Z1017 u92 92),Z2117,Z3412⟩,⟨Z453,Z1210,Z2381,Z3778⟩,⟨Z682,(R u93 Z1531 93),Z2685,Z682⟩,⟨(R u65 Z843 65),Z1758,(R Z2884 u64 64),(R u65 Z843 65)⟩⟩,⟨⟨(R Z189 u67 67),Z1094,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3509⟩,⟨Z479,Z1233,Z2477,Z3854⟩,⟨(R u7 Z722 7),Z1553,Z2754,(R u7 Z722 7)⟩,⟨Z881,(R Z1866 u99 99),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64),Z881⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1135 7),Z2339,Z3616⟩,⟨Z551,Z1405,(R Z2567 u58 58),Z3945⟩,⟨Z773,(R Z1629 u64 64),Z2776,Z773⟩,⟨Z905,(R u37 Z1911 37),Z3305,Z905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z910,(R u101 Z1933 101),(R (R Z3315 u124 124) u127 127)⟩,⟨Z334,(R u7 Z1148 7),Z2344,Z3633⟩,⟨(R Z572 u44 44),(R u60 Z1410 60),(R (R Z2591 u113 113) u122 122),(R (R Z3979 u63 63) u127 127)⟩,⟨Z778,Z1636,Z2784,Z778⟩⟩,⟨⟨(R u65 Z67 65),Z994,(R Z2034 u39 39),Z3353⟩,⟨(R u1 Z401 1),Z1193,Z2369,Z3712⟩,⟨(R Z647 u69 69),Z1515,(R u60 (R u51 Z2656 51) 60),(R (R Z4078 u63 63) u127 127)⟩,⟨Z802,Z1729,(R u51 Z2807 51),Z802⟩⟩,⟨⟨(R Z164 u3 3),(R Z1022 u92 92),(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨Z459,Z1219,Z2435,Z3789⟩,⟨Z697,(R u93 Z1536 93),(R (R Z2695 u115 115) u124 124),Z697⟩,⟨Z866,Z1818,(R u57 Z2923 57),Z866⟩⟩,⟨⟨(R Z269 u5 5),Z1104,(R (R Z2270 u107 107) u124 124),Z3545⟩,⟨Z484,(R Z1311 u58 58),(R u57 Z2493 57),Z3862⟩,⟨(R u71 Z745 71),(R u91 Z1584 91),Z2762,(R u71 Z745 71)⟩,⟨Z888,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3180 u58 58) u64 64),Z888⟩⟩⟩,⟨⟨⟨Z35,Z917,(R u101 Z1938 101),Z3321⟩,⟨(R u7 Z341 7),(R u71 Z1167 71),Z2348,Z3658⟩,⟨(R Z594 u75 75),(R u60 Z1414 60),(R (R u51 Z2616 51) u59 59),Z3995⟩,⟨Z787,(R Z1653 u92 92),Z2792,Z787⟩⟩,⟨⟨(R u65 Z71 65),Z999,Z2056,Z3380⟩,⟨Z441,Z1197,Z2373,Z3752⟩,⟨Z668,Z1519,(R u60 Z2661 60),Z4154⟩,⟨Z807,(R Z1737 u33 33),(R (R (R Z2853 u103 103) u115 115) u127 127),Z807⟩⟩,⟨⟨Z182,(R u93 Z1058 93),(R (R Z2166 u105 105) u122 122),Z3458⟩,⟨Z469,Z1223,(R Z2457 u44 44),Z3824⟩,⟨Z703,Z1540,(R u37 Z2706 37),Z703⟩,⟨Z873,(R Z1842 u44 44),(R u57 Z2927 57),Z873⟩⟩,⟨⟨Z288,Z1115,(R u101 Z2304 101),Z3568⟩,⟨Z491,Z1331,Z2541,Z3868⟩,⟨Z762,Z1606,Z2767,Z762⟩,⟨Z895,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3198,Z895⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z938 u3 3) u27 27),Z2011,Z3327⟩,⟨(R u71 Z365 71),Z1177,Z2358,Z3666⟩,⟨(R Z598 u92 92),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R u51 Z2648 51),Z4013⟩,⟨Z794,(R Z1657 u92 92),Z2796,Z794⟩⟩,⟨⟨Z156,Z1006,(R u57 Z2074 57),Z3386⟩,⟨Z450,Z1202,Z2377,Z3762⟩,⟨Z679,(R u93 Z1528 93),(R u60 Z2665 60),(R (R Z4164 u63 63) u127 127)⟩,⟨Z811,Z1754,Z2862,Z811⟩⟩,⟨⟨Z186,Z1076,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3500⟩,⟨Z476,Z1227,(R (R Z2461 u44 44) u64 64),Z3829⟩,⟨(R u7 Z714 7),Z1544,(R u101 Z2736 101),(R u7 Z714 7)⟩,⟨Z878,Z1862,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),Z878⟩⟩,⟨⟨(R Z296 u69 69),Z1127,Z2332,Z3610⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2563 u58 58),Z3878⟩,⟨Z770,Z1612,Z2771,Z770⟩,⟨Z902,(R u37 Z1908 37),(R (R Z3209 u122 122) u125 125),Z902⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z966 u67 67) u115 115),Z2028,Z3337⟩,⟨(R u71 Z370 71),Z1186,Z2365,Z3690⟩,⟨(R u93 Z631 93),Z1511,(R u60 (R u51 Z2652 51) 60),(R (R Z4033 u63 63) u127 127)⟩,⟨Z798,Z1724,Z2800,Z798⟩⟩,⟨⟨Z160,(R Z1018 u92 92),Z2126,Z3424⟩,⟨Z454,Z1212,(R u43 Z2383 43),Z3780⟩,⟨Z685,(R u93 Z1532 93),Z2686,Z685⟩,⟨(R u65 Z849 65),(R Z1760 u97 97),(R Z2885 u64 64),(R u65 Z849 65)⟩⟩,⟨⟨(R Z190 u67 67),Z1098,Z2260,Z3512⟩,⟨Z480,(R u57 Z1244 57),Z2480,Z3858⟩,⟨(R u7 Z723 7),(R (R (R Z1579 u27 27) u29 29) u63 63),Z2755,(R u7 Z723 7)⟩,⟨Z882,(R Z1867 u99 99),(R u57 Z3110 57),Z882⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1137 7),Z2340,Z3617⟩,⟨Z557,Z1406,Z2583,(R (R Z3959 u63 63) u127 127)⟩,⟨Z774,(R Z1631 u64 64),Z2777,Z774⟩,⟨Z906,(R u37 Z1913 37),Z3306,Z906⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z913,(R u101 Z1934 101),Z3317⟩,⟨(R u7 Z338 7),(R u7 Z1149 7),Z2345,Z3635⟩,⟨Z583,Z1411,(R (R Z2592 u113 113) u122 122),Z3981⟩,⟨Z780,Z1641,Z2786,Z780⟩⟩,⟨⟨(R u65 Z68 65),Z995,Z2051,Z3357⟩,⟨(R u65 Z418 65),Z1194,Z2370,Z3713⟩,⟨Z652,Z1516,(R u60 Z2658 60),(R (R Z4113 u63 63) u127 127)⟩,⟨Z803,Z1732,Z2810,Z803⟩⟩,⟨⟨Z178,Z1023,Z2154,Z3437⟩,⟨Z460,Z1220,Z2437,Z3816⟩,⟨Z699,Z1537,(R (R Z2698 u115 115) u124 124),Z699⟩,⟨Z868,Z1830,(R u57 Z2924 57),Z868⟩⟩,⟨⟨(R Z270 u5 5),Z1105,Z2276,Z3547⟩,⟨Z485,(R Z1312 u58 58),(R u57 Z2497 57),Z3863⟩,⟨Z758,(R u91 Z1585 91),Z2764,Z758⟩,⟨Z891,(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64),Z891⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z918,(R u101 Z1939 101),Z3322⟩,⟨(R u7 Z342 7),(R u71 Z1169 71),Z2349,Z3661⟩,⟨(R (R Z595 u75 75) u92 92),(R u93 Z1487 93),(R (R u51 Z2618 51) u59 59),Z3997⟩,⟨Z788,(R Z1654 u92 92),Z2793,Z788⟩⟩,⟨⟨Z87,Z1000,Z2057,Z3382⟩,⟨Z443,Z1199,Z2374,Z3756⟩,⟨Z675,Z1520,(R u60 Z2662 60),Z4156⟩,⟨Z808,Z1749,(R (R (R Z2857 u103 103) u115 115) u127 127),Z808⟩⟩,⟨⟨Z183,(R u93 Z1064 93),(R (R Z2167 u105 105) u122 122),Z3469⟩,⟨Z470,Z1224,(R (R Z2458 u44 44) u64 64),Z3825⟩,⟨Z704,Z1541,(R u37 Z2712 37),Z704⟩,⟨Z875,(R Z1843 u44 44),(R u57 Z2928 57),Z875⟩⟩,⟨⟨Z290,Z1123,(R u101 Z2311 101),Z3569⟩,⟨Z494,(R (R Z1335 u89 89) u92 92),Z2554,Z3874⟩,⟨Z764,Z1607,Z2768,Z764⟩,⟨Z897,Z1905,(R (R Z3205 u122 122) u125 125),Z897⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u91 Z945 91),Z2022,Z3331⟩,⟨(R u71 Z366 71),Z1182,Z2359,Z3668⟩,⟨Z599,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R u60 (R u51 Z2649 51) 60),(R (R Z4016 u63 63) u127 127)⟩,⟨Z795,(R Z1658 u92 92),Z2797,Z795⟩⟩,⟨⟨Z157,Z1012,(R u57 (R u43 Z2076 43) 57),Z3388⟩,⟨Z451,Z1205,Z2378,Z3763⟩,⟨Z680,(R u93 Z1529 93),Z2666,(R (R Z4167 u63 63) u127 127)⟩,⟨(R u1 Z814 1),Z1755,(R Z2881 u64 64),(R u1 Z814 1)⟩⟩,⟨⟨Z187,Z1089,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3505⟩,⟨Z477,Z1228,Z2472,Z3830⟩,⟨(R u7 Z719 7),Z1545,(R (R Z2748 u113 113) u125 125),(R u7 Z719 7)⟩,⟨Z879,Z1864,(R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64),Z879⟩⟩,⟨⟨(R Z298 u69 69),Z1128,Z2333,Z3613⟩,⟨Z546,(R (R Z1339 u89 89) u122 122),(R Z2565 u58 58),Z3879⟩,⟨Z771,Z1614,Z2772,Z771⟩,⟨Z903,(R u37 Z1909 37),(R Z3210 u122 122),Z903⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z970,Z2029,Z3339⟩,⟨Z386,Z1187,Z2366,Z3691⟩,⟨(R u93 Z635 93),Z1512,(R u51 Z2653 51),Z4073⟩,⟨Z799,Z1726,Z2801,Z799⟩⟩,⟨⟨Z161,Z1019,(R (R Z2138 u44 44) u58 58),Z3425⟩,⟨Z455,Z1213,(R u43 Z2389 43),Z3782⟩,⟨Z691,(R u93 Z1533 93),Z2689,Z691⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1761 u97 97),Z2908,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R Z191 u67 67),Z1100,Z2262,Z3515⟩,⟨Z481,(R u57 Z1245 57),Z2486,Z3859⟩,⟨(R u7 Z725 7),(R u93 (R u91 Z1580 91) 93),Z2757,(R u7 Z725 7)⟩,⟨Z883,(R Z1868 u99 99),(R u57 Z3111 57),Z883⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1139 7),Z2341,Z3619⟩,⟨(R Z569 u44 44),(R u60 Z1407 60),Z2586,Z3961⟩,⟨Z775,(R Z1632 u64 64),Z2780,Z775⟩,⟨Z907,(R u37 Z1914 37),Z3310,Z907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z914,(R u101 Z1936 101),Z3318⟩,⟨(R u7 Z339 7),(R u71 Z1158 71),Z2346,Z3641⟩,⟨Z590,(R u60 Z1412 60),(R Z2593 u122 122),Z3984⟩,⟨Z782,Z1642,Z2788,Z782⟩⟩,⟨⟨(R u65 Z69 65),Z996,Z2054,Z3372⟩,⟨(R (R (R Z436 u75 75) u89 89) u105 105),Z1195,Z2371,Z3716⟩,⟨Z664,Z1517,Z2659,(R (R Z4139 u63 63) u127 127)⟩,⟨Z804,(R Z1734 u33 33),(R u51 Z2813 51),Z804⟩⟩,⟨⟨Z179,(R u93 Z1051 93),Z2161,Z3439⟩,⟨Z462,Z1221,Z2450,Z3820⟩,⟨Z701,Z1538,Z2700,Z701⟩,⟨Z869,Z1831,(R u57 Z2925 57),Z869⟩⟩,⟨⟨Z285,Z1107,(R u37 Z2278 37),Z3564⟩,⟨Z486,(R Z1313 u58 58),(R u57 (R u51 Z2499 51) 57),Z3864⟩,⟨Z759,(R u93 (R u91 Z1590 91) 93),Z2765,Z759⟩,⟨Z892,(R u101 Z1892 101),(R Z3183 u58 58),Z892⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u51 Z921 51),(R u101 Z1940 101),Z3323⟩,⟨(R u7 Z344 7),(R u71 Z1174 71),Z2351,Z3663⟩,⟨(R (R Z596 u75 75) u92 92),(R u93 (R Z1494 u89 89) 93),(R (R u51 Z2619 51) u59 59),(R (R Z3998 u63 63) u127 127)⟩,⟨Z790,(R Z1655 u92 92),Z2794,Z790⟩⟩,⟨⟨Z141,Z1002,(R u57 (R u43 Z2067 43) 57),Z3384⟩,⟨Z444,Z1200,Z2375,Z3759⟩,⟨Z676,(R Z1521 u29 29),Z2663,(R (R Z4157 u63 63) u127 127)⟩,⟨Z809,Z1752,(R (R (R Z2858 u103 103) u115 115) u127 127),Z809⟩⟩,⟨⟨Z184,(R u93 Z1067 93),(R (R Z2168 u105 105) u122 122),Z3488⟩,⟨Z472,Z1225,(R Z2459 u64 64),Z3827⟩,⟨Z705,Z1542,(R u37 Z2714 37),Z705⟩,⟨Z876,(R Z1844 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z876⟩⟩,⟨⟨Z293,Z1124,Z2329,Z3570⟩,⟨(R u43 Z497 43),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2560,Z3875⟩,⟨Z768,Z1608,Z2769,Z768⟩,⟨Z899,(R u37 Z1906 37),(R (R Z3206 u122 122) u125 125),Z899⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z948 91),Z2023,Z3333⟩,⟨(R u71 Z367 71),Z1183,Z2361,Z3670⟩,⟨Z626,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R u51 Z2650 51),Z4028⟩,⟨Z796,Z1712,Z2798,Z796⟩⟩,⟨⟨Z158,Z1015,(R u57 (R u43 Z2080 43) 57),Z3390⟩,⟨Z452,Z1209,Z2380,Z3776⟩,⟨Z681,(R u93 Z1530 93),(R u60 Z2667 60),Z681⟩,⟨(R u65 Z840 65),Z1756,(R Z2883 u64 64),(R u65 Z840 65)⟩⟩,⟨⟨(R Z188 u67 67),Z1092,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3506⟩,⟨Z478,Z1232,Z2473,Z3833⟩,⟨(R u7 Z720 7),Z1546,Z2753,(R u7 Z720 7)⟩,⟨Z880,(R Z1865 u99 99),(R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60),Z880⟩⟩,⟨⟨(R u7 Z305 7),Z1129,Z2335,Z3615⟩,⟨Z547,(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92),(R Z2566 u58 58),Z3881⟩,⟨Z772,(R Z1628 u64 64),Z2773,Z772⟩,⟨Z904,(R u37 Z1910 37),Z3304,Z904⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z982,Z2031,Z3351⟩,⟨Z387,Z1189,Z2367,Z3708⟩,⟨(R u93 Z637 93),Z1513,(R u51 Z2654 51),Z4075⟩,⟨Z800,Z1727,Z2805,Z800⟩⟩,⟨⟨(R Z162 u3 3),(R Z1020 u92 92),(R (R Z2140 u44 44) u58 58),Z3427⟩,⟨Z456,Z1215,(R (R Z2406 u39 39) u63 63),Z3783⟩,⟨Z693,(R u93 Z1534 93),Z2692,Z693⟩,⟨Z864,(R Z1763 u97 97),Z2910,Z864⟩⟩,⟨⟨(R Z192 u67 67),Z1102,Z2264,Z3531⟩,⟨Z482,Z1288,Z2487,Z3860⟩,⟨(R u71 Z733 71),(R u93 Z1581 93),Z2758,(R u71 Z733 71)⟩,⟨Z884,(R Z1869 u99 99),Z3158,Z884⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1143 7),Z2342,Z3620⟩,⟨(R Z570 u44 44),Z1408,(R (R Z2588 u113 113) u122 122),Z3965⟩,⟨Z776,Z1634,Z2781,Z776⟩,⟨Z908,(R u37 Z1915 37),(R (R Z3311 u124 124) u127 127),Z908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
