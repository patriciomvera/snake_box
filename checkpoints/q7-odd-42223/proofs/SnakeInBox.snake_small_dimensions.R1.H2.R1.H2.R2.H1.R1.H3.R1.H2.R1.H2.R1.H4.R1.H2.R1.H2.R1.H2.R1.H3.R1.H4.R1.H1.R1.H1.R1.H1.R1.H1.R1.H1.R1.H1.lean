import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2461410 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15435874383) (lf 286739) (lf 286739)) (lf 59926672416805) (lf 14967087323) (lf 3375413)) (node (lf 1140957193) (lf 12148170915) (lf 16040911015) (lf 3309933)) (node (lf 981886983952621714) (lf 35738356244511) (lf 1085498367919390896) (lf 1597464)) (node (lf 29140078338083) (lf 1477224663142137864) (lf 69826438225983) (lf 13893009460))) (node (node (node (lf 4630814725) (lf 1966176) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 68725987057693) (lf 3178821)) (node (lf 10134659219) (lf 99517749035156) (lf 15906726115) (lf 3506557)) (node (lf 4228128799) (lf 12819325103) (lf 2056419) (lf 10469531676)) (node (lf 125906229436579) (lf 6241787981) (lf 3285391) (lf 16107651130))) (node (node (lf 40134925950981) (lf 1450033) (lf 12986944728738600452128) (lf 3178833)) (node (lf 46732801187861) (lf 11585104751532957843482) (lf 139104127639781) (lf 12483354682)) (node (lf 18144022470681) (lf 106115624304800) (lf 8389615675) (lf 13087604776)) (node (lf 127004935774371) (lf 647239) (lf 3326223) (lf 1597512))) (node (node (lf 647185) (lf 132504104607917) (lf 13134604257418382426148) (lf 3342687)) (node (lf 10330320810210796666888) (lf 139100906021037) (lf 69826438324271) (lf 15301927012)) (node (lf 105563922071696) (lf 46734143692805) (lf 2072701) (lf 11543314476)) (node (lf 11879653543) (lf 1794259) (lf 3391773) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 16912449615) (lf 1335429) (lf 1335429)) (lf 11068532859376786243596) (lf 14967070931) (lf 3506485)) (node (lf 5435957257) (lf 1466515) (lf 1892581) (lf 3482023)) (node (lf 10478164982626875768844) (lf 69823216705583) (lf 958515) (lf 688152)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 14093884496544365527102) (lf 126455917625396))) (node (node (node (lf 11074183301) (lf 16107995236) (lf 11074183301) (lf 11074183301)) (lf 7449468971) (lf 139103053652125) (lf 3342663)) (node (lf 12013756563) (lf 12752142502) (lf 16846250155) (lf 3408255)) (node (lf 4228112407) (lf 17114325151) (lf 137454121795762) (lf 10469670940)) (node (lf 99517413499013) (lf 7315497029) (lf 3449251) (lf 13087801408))) (node (node (lf 40134926082057) (lf 35737416605737) (lf 6913040483) (lf 3227987)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 132507057823917) (lf 1105987)) (node (lf 35736342732825) (lf 565315) (lf 8255266875) (lf 11274977320)) (node (lf 8486285992611741450374) (lf 1695943) (lf 3227927) (lf 1597524))) (node (node (lf 9961593105864873607174) (lf 132504104607889) (lf 15906676963) (lf 3490145)) (node (lf 10330428900450345582600) (lf 139101174472885) (lf 140203907735787) (lf 1966215)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 1711436586065690716) (lf 11543511084)) (node (lf 58826892337187) (lf 12544308438262509879364) (lf 3359011) (lf 786504)))) (node (node (node (node (lf 1335443) (lf 786516) (lf 1335443) (lf 1335443)) (lf 130304812884139) (lf 1810525) (lf 3350935)) (node (lf 11879456909) (lf 11363446580124630417428) (lf 1876137) (lf 3449251)) (node (lf 103914654638229) (lf 106115691405487) (lf 974899) (lf 1966104)) (node (lf 29140078338053) (lf 1794255) (lf 140204511707326) (lf 105565599039546))) (node (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 16040468655) (lf 69825498701855) (lf 3457353)) (node (lf 46730922074131) (lf 104465551376534) (lf 59930565189677) (lf 10469212167)) (node (lf 14966595743) (lf 11806208975238511067168) (lf 7852564565) (lf 16107405340)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 3227913) (lf 12885590080))) (node (node (lf 1155085) (lf 106114751783085) (lf 6913024035) (lf 3473749)) (node (lf 98966516703364) (lf 106115557187765) (lf 139104127590605) (lf 1695751)) (node (lf 35736342700049) (lf 1614019) (lf 16980599003) (lf 16107503656)) (node (lf 26940786647049) (lf 53331750395977) (lf 3424537) (lf 15302418532))) (node (node (lf 1695889) (lf 1466419) (lf 1892455) (lf 3391845)) (node (lf 50031738724379) (lf 103915996946589) (lf 9372026984762366017742) (lf 17046757502)) (node (lf 15235080355) (lf 12027628456416746422278) (lf 139105067180221) (lf 138550008840236)) (node (lf 102815948431523) (lf 102762974726246480931749908) (lf 3424553) (lf 16912449608)))) (node (node (node (node (lf 1089541) (lf 16912449620) (lf 1089541) (lf 1089541)) (lf 8707655931444491223180) (lf 53332555767885) (lf 3473729)) (node (lf 3422724115) (lf 11363716796102272647188) (lf 7315742763) (lf 3391869)) (node (lf 8117414155484147122316) (lf 12953575583) (lf 811091) (lf 94568469331996)) (node (lf 95119098552483) (lf 1925339) (lf 3162371) (lf 12482936890))) (node (node (node (lf 1237127) (lf 139654889193596) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 17114587295) (lf 3244363)) (node (lf 29138736029701) (lf 35737953443865) (lf 68726792233005) (lf 11543085063)) (node (lf 12819095703) (lf 11806208975238511067168) (lf 2056315) (lf 98967321215016)) (node (lf 56627600613411) (lf 15906480269) (lf 3162383) (lf 16107700288))) (node (node (lf 95118293082253) (lf 106114751766697) (lf 15772442787) (lf 3211615)) (node (lf 1237139) (lf 103916399665325) (lf 8855504637150434525356) (lf 1106004)) (node (lf 106113677910173) (lf 1613893) (lf 17114816699) (lf 102266124582956)) (node (lf 10920724715757726105608) (lf 1728595) (lf 3195163) (lf 1966275))) (node (node (lf 1695903) (lf 3959840803) (lf 13208400242012121219110) (lf 3539301)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 16175194349) (lf 12080021528)) (node (lf 1351717) (lf 44535120437257) (lf 1139548160517701820) (lf 12080144436)) (node (lf 1053944579064422562) (lf 1826967) (lf 3309867) (lf 786511))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436734566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926403915789) (lf 14832853203) (lf 3391797)) (node (lf 3288473613) (lf 12148170899) (lf 15503777959) (lf 3162479)) (node (lf 1286173) (lf 69823350956091) (lf 974965) (lf 589848)) (node (lf 55528894275619) (lf 647245) (lf 14093884496544902529118) (lf 12080283700))) (node (node (node (lf 11074084997) (lf 16912449632) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 68725718556701) (lf 3162439)) (node (lf 10403094675) (lf 846776247694688404) (lf 15906726059) (lf 3539325)) (node (lf 2080595991) (lf 12819325087) (lf 2056403) (lf 13087506460)) (node (lf 99517413531813) (lf 7315529805) (lf 3293443) (lf 138550948364346))) (node (node (lf 22541666230281) (lf 26941189365801) (lf 1585320401457348640) (lf 3211601)) (node (lf 46732801122309) (lf 11585104749883086422042) (lf 130307900350637) (lf 12885426183)) (node (lf 35736342749213) (lf 106115624206496) (lf 8523833451) (lf 11274879016)) (node (lf 11745435815) (lf 778319) (lf 3490067) (lf 1695811))) (node (node (lf 253959) (lf 132503030833297) (lf 13134604253569890156580) (lf 3375457)) (node (lf 10330428900450345598996) (lf 139100906021021) (lf 69826438291503) (lf 15435874311)) (node (lf 2885984291) (lf 55530236715013) (lf 14020088513050675347548) (lf 11543371820)) (node (lf 1400875) (lf 1728659) (lf 3440925) (lf 647240)))) (node (node (node (node (lf 1597573) (lf 16913129596) (lf 1597573) (lf 1597573)) (lf 97318390292645) (lf 16846151899) (lf 3522869)) (node (lf 3288604689) (lf 12550824099) (lf 1974503) (lf 3359091)) (node (lf 88521223397525) (lf 69823216705567) (lf 1007735) (lf 786456)) (node (lf 29139809902597) (lf 1695949) (lf 14093884494345342271550) (lf 16107601972))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 121510666272924) (lf 3375433)) (node (lf 7748434236364146507923) (lf 12752142486) (lf 9224444023324234498218) (lf 3441023)) (node (lf 6375858207) (lf 9371810785588751483038) (lf 8389566565) (lf 10469769244)) (node (lf 125906229502117) (lf 5167947789) (lf 3482023) (lf 12885491776))) (node (node (lf 79791760605864921497911300) (lf 35737416605713) (lf 7181475939) (lf 3375445)) (node (lf 85771907383428) (lf 9224227824150619963546) (lf 139104396091597) (lf 1597575)) (node (lf 53328528777241) (lf 581699) (lf 8255135803) (lf 11275075624)) (node (lf 1384489) (lf 1827023) (lf 3277079) (lf 786499))) (node (node (lf 1187975) (lf 7084346957107568115856) (lf 15369789605) (lf 3514795)) (node (lf 1269787) (lf 106115557073053) (lf 140203907735783) (lf 16912449543)) (node (lf 12013838499) (lf 97926681079912863791333380) (lf 14020088513050675347548) (lf 125355869110316)) (node (lf 58827831877675) (lf 12544200348022960848916) (lf 3178789) (lf 15301640264)))) (node (node (node (node (lf 1597587) (lf 15301640276) (lf 1597587) (lf 1597587)) (lf 130304007577765) (lf 53332555817045) (lf 3375425)) (node (lf 11879587985) (lf 11363716797751741530148) (lf 1974441) (lf 3187075)) (node (lf 121508719730837) (lf 106115691405471) (lf 1007715) (lf 16912449560)) (node (lf 55528894341157) (lf 1925327) (lf 140204511576254) (lf 13087752250))) (node (node (node (lf 319495) (lf 139653412798566) (lf 319495) (lf 319495)) (lf 11745452199) (lf 12913153249393756454942) (lf 3490121)) (node (lf 46732801122323) (lf 35737953542185) (lf 68726792478765) (lf 10470088732)) (node (lf 10671579287) (lf 1441187619047669808) (lf 7852564533) (lf 138548935098396)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 3326217) (lf 12885688384))) (node (node (lf 9887797112474236461060) (lf 132503030849709) (lf 15504023779) (lf 3490133)) (node (lf 1237015) (lf 106115557187757) (lf 139104127590573) (lf 1105999)) (node (lf 53328528744465) (lf 1630403) (lf 16980598971) (lf 138549740404776)) (node (lf 89462576903014139050622984) (lf 53331750363153) (lf 3473689) (lf 15435874371))) (node (node (lf 1302663) (lf 3959857203) (lf 61029808136231) (lf 3424613)) (node (lf 10404368998033204142098) (lf 139100905971885) (lf 8855513644349823500462) (lf 10469212184)) (node (lf 12013887651) (lf 12027736546106338197510) (lf 139105000063196) (lf 139649520484396)) (node (lf 129205167038635) (lf 12544308438262509764628) (lf 3457321) (lf 17046683720)))) (node (node (node (node (lf 872488965) (lf 17046683732) (lf 872488965) (lf 872488965)) (lf 8707709976289488486540) (lf 68725987057749) (lf 3506497)) (node (lf 1812127763) (lf 11363716797751741415444) (lf 7449960491) (lf 3416479)) (node (lf 8117414157133615890572) (lf 17114341567) (lf 811059) (lf 98966515908636)) (node (lf 99517145063587) (lf 1053962173398220994) (lf 3195139) (lf 12483035194))) (node (node (lf 1368199) (lf 16040452263) (lf 1144036915530023070) (lf 3260747)) (node (lf 46730922074117) (lf 1531963) (lf 13429720636300764741676) (lf 11543830572)) (node (lf 14966579351) (lf 1441187618644951072) (lf 8523849851) (lf 102265856147496)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 3211535) (lf 138551351017536))) (node (node (lf 112710479126669) (lf 97318390276241) (lf 8634112179769926238370) (lf 3244383)) (node (lf 1302679) (lf 103916399665309) (lf 9298226494919463764140) (lf 786439)) (node (lf 106113677893777) (lf 46734412161093) (lf 16846250171) (lf 105564659515436)) (node (lf 10920724719606218145800) (lf 6107603027) (lf 3244315) (lf 16912449603))) (node (node (lf 1695919) (lf 3959840787) (lf 13208400238163494748198) (lf 3359079)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 16175194321) (lf 12482723864)) (node (lf 24741763391523) (lf 1477224663142154308) (lf 139104060407996) (lf 13087703092)) (node (lf 1417261) (lf 122059885166742) (lf 3440941) (lf 1695840))))) (node (node (node (node (node (lf 1106053) (lf 1966159) (lf 1106053) (lf 1106053)) (lf 11068532859376786292772) (lf 16846135515) (lf 3424565)) (node (lf 5435957261) (lf 1532083) (lf 1071983720075411622) (lf 3211631)) (node (lf 10477894764999764770828) (lf 69823350956079) (lf 1007733) (lf 647192)) (node (lf 29140078370853) (lf 745551) (lf 14093884496544902529086) (lf 12080382004))) (node (node (node (lf 10000375941) (lf 17046683744) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 14161191059) (lf 103366241058964) (lf 16846282987) (lf 3359103)) (node (lf 4228112411) (lf 17114325179) (lf 2056371) (lf 10469572636)) (node (lf 99517145063557) (lf 5436448781) (lf 3326211) (lf 139650460008506))) (node (node (lf 40133852274697) (lf 35737416622125) (lf 1585320401457250336) (lf 3260753)) (node (lf 83417800140907063963435012) (lf 7010609527555859234970) (lf 139104127639725) (lf 12886007872)) (node (lf 35736342749209) (lf 106115489988768) (lf 8523833435) (lf 11274936360)) (node (lf 15503532199) (lf 909391) (lf 3277077) (lf 1695939))) (node (node (lf 647199) (lf 106114751733905) (lf 107598678076771388835266596) (lf 3408225)) (node (lf 10330428896601853558792) (lf 106115557138605) (lf 13503516619794991923246) (lf 15436144742)) (node (lf 87650737709102135901454371) (lf 55531042086981) (lf 1711436586065756268) (lf 13892943916)) (node (lf 32438747504683) (lf 46734814781461) (lf 3490077) (lf 1695816)))) (node (node (node (node (lf 1204359) (lf 17046683727) (lf 1204359) (lf 1204359)) (lf 103915460059301) (lf 14967070875) (lf 3359035)) (node (lf 5436219409) (lf 12550824083) (lf 1892521) (lf 3539315)) (node (lf 121506840682651) (lf 11732696719070832476190) (lf 974947) (lf 15301640216)) (node (lf 55528894308389) (lf 1679555) (lf 140203773386943) (lf 138550545711156))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 1826911) (lf 3408201)) (node (lf 1220629) (lf 11946737814) (lf 1941613) (lf 196615)) (node (lf 10805829783) (lf 1581121) (lf 8389566549) (lf 125354795368476)) (node (lf 125905692565637) (lf 7315628109) (lf 3514795) (lf 12885549120))) (node (node (lf 92918464454789) (lf 35737416572945) (lf 6778806307) (lf 3391829)) (node (lf 98966516703378) (lf 9224218816401005428890) (lf 139104396091565) (lf 589831)) (node (lf 35736342732817) (lf 680003) (lf 17114833147) (lf 125355600674856)) (node (lf 31338833174565) (lf 1958095) (lf 3326231) (lf 1597536))) (node (node (lf 1302673) (lf 8855234388183685070992) (lf 15906676901) (lf 3539297)) (node (lf 32437673631771) (lf 139101174472877) (lf 132507192058031) (lf 16912539772)) (node (lf 15235063971) (lf 125907840311429) (lf 1711436585663037532) (lf 126455380754476)) (node (lf 10994736874783114616866) (lf 12544308438262509879316) (lf 3326247) (lf 15435874376)))) (node (node (node (node (lf 1597603) (lf 15435874388) (lf 1597603) (lf 1597603)) (lf 6936768500368374268044) (lf 68725987057755) (lf 3408193)) (node (lf 7674638256168252833928) (lf 11363716797751741530132) (lf 131956832239784) (lf 3219847)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 1007699) (lf 17046683672)) (node (lf 55528894275589) (lf 1794243) (lf 140203706269886) (lf 12482838586))) (node (node (node (lf 581639) (lf 16913399932) (lf 581639) (lf 581639)) (lf 12819226795) (lf 12913288357382577569822) (lf 3539273)) (node (lf 29139004497941) (lf 35737953542169) (lf 68726792429645) (lf 11274616839)) (node (lf 12819095707) (lf 1441187619047669792) (lf 7852433461) (lf 139648446742556)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 3178765) (lf 125357211287616))) (node (node (lf 9887797121270329483268) (lf 106114751783081) (lf 15772475619) (lf 3539285)) (node (lf 17044108140563) (lf 106115557187741) (lf 130307497500845) (lf 1695879)) (node (lf 53330676293657) (lf 1728707) (lf 17114816747) (lf 139649252048936)) (node (lf 10920724719606218145828) (lf 12396576851988690042896) (lf 3490073) (lf 15436636262))) (node (node (lf 1433735) (lf 3557187619) (lf 65427854647335) (lf 3457381)) (node (lf 10404369013426501148690) (lf 139100905971869) (lf 9372026984762097385646) (lf 11274616856)) (node (lf 15235113123) (lf 1035941177349128326) (lf 139105000063164) (lf 102266661453876)) (node (lf 1053937981860438178) (lf 1827027) (lf 3506473) (lf 688207)))) (node (node (node (node (lf 4630618117) (lf 15301640288) (lf 4630618117) (lf 4630618117)) (lf 8707709974640019669132) (lf 53332555767837) (lf 3522881)) (node (lf 5570256915) (lf 103366241173668) (lf 109412288176133265261609002) (lf 3441021)) (node (lf 1302559) (lf 140200686117039) (lf 679987) (lf 102265050841116)) (node (lf 99517413499043) (lf 1679437) (lf 3227907) (lf 125356808634426))) (node (node (lf 1630343) (lf 16040583343) (lf 53332555735073) (lf 3293515)) (node (lf 46732801155093) (lf 11585104751532957909034) (lf 139104396091627) (lf 12080021511)) (node (lf 14966841503) (lf 869299194305052832) (lf 8389615723) (lf 105564391079976)) (node (lf 10847144907794660253702) (lf 1695823) (lf 3244303) (lf 139650862661696))) (node (node (lf 112711552868493) (lf 132503030833321) (lf 1876069) (lf 3277151)) (node (lf 31337759285257) (lf 139100906021045) (lf 1957999) (lf 1106016)) (node (lf 88521290514576) (lf 55530505183301) (lf 16846119099) (lf 11543273516)) (node (lf 10920724719606218129416) (lf 5704933395) (lf 3277083) (lf 16913031292))) (node (node (lf 927837191354318982) (lf 1482931) (lf 16040911075) (lf 3408231)) (node (lf 120409073868947) (lf 1564735) (lf 16175194289) (lf 12885426200)) (node (lf 29139809902627) (lf 1477220814650114056) (lf 2089087) (lf 12080185396)) (node (lf 59926672416811) (lf 6241869851) (lf 3457325) (lf 15301640271))))) (node (node (node (node (node (lf 1204357) (lf 1966287) (lf 1204357) (lf 1204357)) (lf 11068532857727317475340) (lf 14832853147) (lf 3473717)) (node (lf 3288473609) (lf 1466531) (lf 16175128805) (lf 3285391)) (node (lf 10478164982626875818004) (lf 69823350956063) (lf 958547) (lf 1695768)) (node (lf 24741763391493) (lf 876623) (lf 14093884496544902398014) (lf 125356405981236))) (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 4228243499) (lf 139103053766813) (lf 3260743)) (node (lf 10403111059) (lf 104465551376534) (lf 16040943787) (lf 3383707)) (node (lf 6375596059) (lf 17114325167) (lf 1728691) (lf 10469629980)) (node (lf 125906229469349) (lf 6241755205) (lf 3350935) (lf 12885450816))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 1585320401323032608) (lf 3342673)) (node (lf 99516339626131) (lf 9224227824150620029098) (lf 139104396091621) (lf 1597447)) (node (lf 53330676293663) (lf 1597507) (lf 8523833403) (lf 13892911144)) (node (lf 15503515811) (lf 1712335) (lf 3211543) (lf 688195))) (node (node (lf 647215) (lf 132504104607913) (lf 13134604257418382180388) (lf 3440993)) (node (lf 10330428900450345598984) (lf 106115557138589) (lf 13503584176538449985582) (lf 1966087)) (node (lf 11208532131) (lf 55531042021381) (lf 1711436586065756252) (lf 11543412780)) (node (lf 32438613270563) (lf 51132995510293) (lf 3522845) (lf 688200)))) (node (node (node (node (lf 1335431) (lf 17047347326) (lf 1335431) (lf 1335431)) (lf 130303739125925) (lf 9224371956933029675162) (lf 3277119)) (node (lf 10805715085) (lf 1482805) (lf 1974501) (lf 3252619)) (node (lf 121506572230805) (lf 12953575611) (lf 974931) (lf 15435874328)) (node (lf 55528088969221) (lf 1925325) (lf 140204511707358) (lf 139650057355316))) (node (node (node (lf 73735) (lf 16108011622) (lf 73735) (lf 73735)) (lf 12819243183) (lf 69825498701915) (lf 3424585)) (node (lf 29138736029715) (lf 12752044182) (lf 68726792478821) (lf 1105944)) (node (lf 12819112095) (lf 35738356228129) (lf 8389566517) (lf 126454307012636)) (node (lf 125906229436549) (lf 7315496973) (lf 3547567) (lf 13893107776))) (node (node (lf 92368171745412) (lf 97318524526761) (lf 7181492323) (lf 3424597)) (node (lf 98966046916740) (lf 9224227823600260169882) (lf 132507057627309) (lf 1105992)) (node (lf 53330676293661) (lf 811075) (lf 16980599019) (lf 126455112319016)) (node (lf 26940786663433) (lf 1712209) (lf 3408153) (lf 15301640259))) (node (node (lf 1433745) (lf 8855301943827497287824) (lf 1062975421309026468) (lf 3375461)) (node (lf 32437539397651) (lf 139101174472861) (lf 140203907735727) (lf 17046683655)) (node (lf 11476983971) (lf 112163408068740) (lf 139105067180253) (lf 16107536428)) (node (lf 102816082665643) (lf 12544308434414017740820) (lf 3408169) (lf 1966152)))) (node (node (node (node (lf 873787397950718084) (lf 1966164) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486564) (lf 68725718605909) (lf 3440961)) (node (lf 1812111379) (lf 93091568007182266614972436) (lf 7449976939) (lf 3375485)) (node (lf 8117414157133615939724) (lf 12953575599) (lf 1007667) (lf 92369446043676)) (node (lf 88255274378863047984037892) (lf 1925315) (lf 1148555359906676926) (lf 13893058618))) (node (node (node (lf 1122439) (lf 17047617662) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 17114587355) (lf 3195211)) (node (lf 46731190542357) (lf 31339638497305) (lf 68726792429613) (lf 11275395112)) (node (lf 14966579355) (lf 1441187619047604256) (lf 8523800679) (lf 94569274638376)) (node (lf 1368103) (lf 14832738445) (lf 3195149) (lf 126456722931776))) (node (node (lf 95117487743109) (lf 132504104607919) (lf 15504007331) (lf 3277149)) (node (lf 1252017190627065862) (lf 139101174472891) (lf 139104127393965) (lf 688135)) (node (lf 53330676293649) (lf 1859779) (lf 17114816731) (lf 98967589650476)) (node (lf 10920688686960707141640) (lf 132505178579089) (lf 3522841) (lf 1966147))) (node (node (lf 1433759) (lf 3557187603) (lf 13208400242012121219142) (lf 3506533)) (node (lf 102815008792731) (lf 139100905906333) (lf 9372022478413690945710) (lf 11543085080)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 139104999932092) (lf 105565196386356)) (node (lf 1053944579064430763) (lf 1728663) (lf 3522857) (lf 1695828)))) (node (node (node (node (lf 2483200005) (lf 15435874400) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 68725987057741) (lf 3547567)) (node (lf 82814444134824463330082835) (lf 103366241173652) (lf 16040960235) (lf 3473789)) (node (lf 2214846487) (lf 140200686117023) (lf 111830139851395718072385586) (lf 105563585773596)) (node (lf 125905692565667) (lf 5436448837) (lf 3252619) (lf 126456320278586))) (node (node (lf 22541666164741) (lf 8781505959783715651750) (lf 1585320401457348688) (lf 3342667)) (node (lf 46731190509573) (lf 11585104751532957909018) (lf 132507057873069) (lf 12080701492)) (node (lf 1318945) (lf 106115624304816) (lf 8389615707) (lf 11274838056)) (node (lf 11342766243) (lf 663631) (lf 3260687) (lf 589891))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 13134604257418382426180) (lf 3318163)) (node (lf 84626873552489231146975240) (lf 103916399599773) (lf 69826438324327) (lf 15301640199)) (node (lf 105563922088092) (lf 55531042054213) (lf 9372081034554964132026) (lf 13087637548)) (node (lf 11342766245) (lf 12470404363979179180050) (lf 3326235) (lf 17046683715))) (node (node (lf 1187857) (lf 12550840499) (lf 15504007335) (lf 3457387)) (node (lf 981871590655615122) (lf 35738356244527) (lf 16175177905) (lf 548888)) (node (lf 55528088969251) (lf 1477224663142154248) (lf 69826975096895) (lf 12080242740)) (node (lf 26941055082509) (lf 6107586587) (lf 3522861) (lf 15302516836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ee21384290735 0xfae1f5850707e5 0x180a1cbc397002d 0x15042b243f38d36) (w 0x20fe2d48604907b 0xe242ce868f0c71 0x2b415148418006 0x211634d864c9087)) (q (w 0x19d230ec5af0c39 0x212630388478d12 0x167c2ce484b88c2 0x16ea2cfc0030b3b) (w 0xc034859b0d2a 0x213e3488616909b 0x6ca428c16d08b5 0xab2429c0070022))) (q (q (w 0x284156485581b2 0x19ea42bc0170392 0x1a6c34c48598d4e 0x159c42ec61510b7) (w 0x1852430c33510bf 0x217419a48638d36 0x21860aa886090cb 0x87c10d816903f1)) (q (w 0x21a6139829490cf 0x1a72435c5ad0ca5 0x2b414f486d907e 0x21c60c9829290df) (w 0x110a439c1850525 0x169c2e048758842 0x170631485a780d2 0x147a314c059043d)))) (q (q (q (w 0x108c2b3468b8d16 0x21e6435860890ef 0x180c43dc69b0b9d 0x182e2d7860a8c07) (w 0x11e243ec23b0551 0x154c294467b8cf6 0x220613e82aa90ff 0x1a92441c2b90671)) (q (w 0x123c3f746a58d4e 0x221e34d8664910b 0x222622186998d32 0xcea334c66b0cd1) (w 0x15342ba488b90ba 0x223e34a8636911b 0x224603483890b76 0xa72449c13701fd))) (q (q (w 0x1a94331489584fa 0x14c444287ea912f 0x1b0400b48858fce 0x1a4433947938f26) (w 0x1f22fdc5fb0ce7 0x5a44cc6d90fee 0x218c2f047c98f92 0x226e1f9861490c7)) (q (w 0x134c2ba489d8522 0x1d6c133876e913f 0x96412e87b884cf 0x221c326425d84ce) (w 0xba414f4267888e 0x171c34a85d8910f 0x2286211856a8bb3 0xa72451c4cd0ae9))))) (q (q (q (q (w 0xc5416448a58502 0x22a60cd829c914f 0x1f2338c69b0ce1 0x1a242fe48ab84aa) (w 0x179e2d785e68bfb 0x1f2456c5ab0c0d 0x22c611788af825e 0xaba459c66b0d41)) (q (w 0x194245ac1c3062e 0x1f245bc6750d12 0x212423148b98626 0x22f618d85909177) (w 0x22fe0df82870559 0x159a460c6890d3d 0x23161f888c38a2a 0x1592463c5410acd))) (q (q (w 0xb3a464c53b096e 0x1a1c31348cb8ab2 0x14cc29a88128c4f 0x233e2758590919b) (w 0xa72468c54d0ae5 0xca415548d385e6 0xcec44d829a91ab 0x178634d85e091af)) (q (w 0xcea34dc19d11a5 0x8d403e48d99136 0x1e0c298878691b7 0x14bc40c48dd919a) (w 0x14bc46b48df8a6a 0x238e43c83ee91c3 0xaaa472c4491175 0xc7c03e48e7861e)))) (q (q (q (w 0x15441cd431f863a 0xbf419b48e98a9e 0x23b619282aa91d7 0x1f2477c2e30aed) (w 0x4bc46d424f849e 0x22e246dc2c9059a 0x7c416643118622 0xcec284889c9173)) (q (w 0x16b42f2489d91ae 0x235e19082c68bcb 0xe22478c2d90591 0x12b410448f38c6e) (w 0x235e0f788d68413 0x1f407b83230591 0x145c2b348d791ae 0x1a7432988c491eb))) (q (q (w 0x181430485a90b5a 0x193e348864e918b 0x159c1f888f78d3a 0x231414c85170a3a) (w 0x212414948c58a5e 0x145c47cc4631093 0x151c15e48fb8a26 0x162c285858891fb)) (q (w 0x57c03681608b13 0x58629d856482bf 0xa4a2c5c6950b35 0x8c403e48ff84e6) (w 0x95c03e42318126 0x1534467490184d2 0x240e1748576919f 0x183a482c2e91119)))))) (q (q (q (q (q (w 0x1a418685bf0d0e 0x183e13f829c861b 0x101c07f490785a2 0xb22485c0a31213) (w 0xa6a486c285061e 0x1592487c535017a 0x2322488c1551116 0x144c2b248c98a56)) (q (w 0x9cc439491388c2 0x15ac2898460922b 0x16a42d5869d0cea 0x17422d4c6050c0e) (w 0x245e1988605909e 0x34c17e891981c6 0x175248dc2ad0552 0x4cc080491d8cd6))) (q (q (w 0x248602f821e923f 0x16861c485a10c75 0xfba31dc1bf0551 0xbb42bd4923817a) (w 0x249e02480e8924b 0x249a494c48f106d 0x1534494492b8296 0x24be1af83ea925b)) (q (w 0x24ce3f98931883a 0x209249ac35f0fe5 0x194c496882d1266 0x9cc14a86090b5a) (w 0x154c3d2878f0a6a 0x14641f749338a9a 0x19d449a893788c6 0x16b432986070b56)))) (q (q (q (w 0x14d413982950c12 0x15ec17b87730326 0x20b449987351076 0x1f84407878f125a) (w 0x15342a785530f4a 0x20dc24588328b5b 0x64c499c4630892 0x1fcc1af89358ee6)) (q (w 0xa4c30385ab0cea 0x15ec17b87730326 0x16b406087351076 0x24b4416853504e6) (w 0x1e943f0880f0f1e 0x16b62a6854f0aa6 0x247a41dc0c11261 0x554071491f814e))) (q (q (w 0x24ee26588369273 0x1f8440788e90b5a 0xedc10f45ad8a9a 0xbb412c8179124a) (w 0x112449a846309ae 0x12344198491105a 0x1dcc26b89249067 0xa6449781930822)) (q (w 0x19d42d586070ca2 0x1244416835f1066 0xad405e87550f7a 0x16b43f98715056e) (w 0x1e943c782730a6a 0x1f8440788e90aa6 0x14c449945ad8a9a 0x117a419c54d06be))))) (q (q (q (q (w 0x124c41b49338892 0x62449ec755126b 0x20cc0bc88d30ee6 0x20ce2d6854d0a4a) (w 0x15ec20e82f50e69 0x24fe1f58411104a 0xbd439a80b70e29 0x194449f80ad053e)) (q (w 0x149441986750b56 0x24ec1af85ad0a9a 0x15343f0880f11d2 0x20ce33885ee8b5b) (w 0x174a326c87b0c99 0xcd243dc5f30d12 0x18e41c448e98292 0x213e42785f08c73))) (q (q (w 0x24a4416493b8672 0x16b62a685ad1253 0x17c249fc0b71255 0x213c0ee45f18d22) (w 0x2506292829c909f 0xaaa4a1c2fd0681 0x28442b82ad0472 0x1fca42bc5250022)) (q (w 0x17ca2d6c54d0b5a 0x180c07445ab8b56 0x251e06982aa928b 0x1ef22ddc5bb00d1) (w 0x16b440d4949856a 0x16bc2eb494b8a9a 0x174634885d08b5f 0xa722eac8b30ba9)))) (q (q (q (w 0x230433a45d785ca 0x111a460c5630ceb 0x94403e494d8296 0x23dc1f6494f84be) (w 0x17ce45685f292a3 0xa5c456c51d07d9 0x24ce1af893292a7 0xfb24aac2b50535)) (q (w 0x106c1f649578a2a 0x19d423049598a5a 0x145c28d856b12b7 0xb9c152495d8a56) (w 0x2586333844692bf 0x159a486c55b1219 0x8e445748f791ee 0x248a457c2ad0556))) (q (q (w 0x180c14a49238a6a 0x181419d496381d2 0xb64151496581ce 0x2f44b1496784fe) (w 0x23d628488f492d3 0x258a31fc63f0711 0x10842b3496b816a 0xfb24b7c54112db)) (q (w 0x25ce14a897190f2 0xcfa4b4c53512d1 0x1a3c2d8497584b2 0x1a4c2cc80028b63) (w 0x25de29d85868b33 0xa624bcc69d0ac5 0x7c40bb497b84e6 0x6640f8821492fb))))))) (q (q (q (q (q (q (w 0x260625381f492ff 0x25ca360c6c100f9 0x20a24c1c5110a1e 0x14541f44985896e) (w 0x22cc2b649878ace 0xca403e46538ca6 0x71427948b3864e 0xf3429284a50552)) (q (w 0x1d32252c5950b26 0x1f24c4c193030a 0x118a4c5c319062e 0x7521f2c51907ca) (w 0x19ea4c6c2970be6 0x133c280467b8d4e 0x101420382c8931f 0x264e0c6876a9323))) (q (q (w 0xb1616585250589 0x159a165c6870b7d 0xf941f445bf8a76 0x265e0c68828932b) (w 0xec61d883b50a01 0x266637a818d0e19 0xb7c2ad81f3058d 0x1e5c360499b850a)) (q (w 0xe401d82a68d83 0x25464a88566854f 0x26761da83b70435 0x164a456c8ad0529) (w 0x164a4cfc4050802 0x36c15549a18a4a 0x18dc34a86849347 0x176a272c38909ca)))) (q (q (q (w 0x167607980030b3a 0xb1a2edc55b058d 0x94c03e463783e2 0x1a9c345425384c6) (w 0x269606c82aa8d17 0x1832458c0931161 0x166c001460d8d4e 0xe2444786588b37)) (q (w 0x165e2ac85968cb3 0x162e001858b0b8d 0x159a165c2cb00d1 0xc6c1a1488f92ae) (w 0x43e087890a934f 0x13a485c2371301 0xd4c1ba4037806e 0xd4e1e684f6809f))) (q (q (w 0x21421bac35708b5 0xf3427a445b86ae 0x13c61e684f089eb 0x13ca21dc3cb0875) (w 0xec0e444f3879a 0xd461a8836e8393 0x8c21b7c2810d35 0xc942cb4231879a)) (q (w 0x35e01880d689ef 0xdca1b8c03506e1 0xbc0254373806a 0xda61a483688097) (w 0x10d2219c3c30865 0xd241b544358786 0xf561df83d486d7 0xf7a273c3c509cd))))) (q (q (q (q (w 0xcc0de43df869a 0x6f629788c68067 0xaaa2cbc52b10e1 0x141c1f2469b850a) (w 0x141e28288fa87cb 0x260a2d4c52b0b51 0xf1427248518a06 0x235e14288d689cb)) (q (w 0x215a47dc531126d 0x169400148578026 0xe2d180028b4b 0x1a22d1c5bd00d1) (w 0x170c04f40698b72 0x5962f48164813f 0xf7a1c4c63d0711 0x19fc24e43df8c92))) (q (q (w 0x147e346851e893b 0x18c20b2c6a702c9 0x1a2424e45b98d12 0x16f63358632893b) (w 0x18ba04fc66b013d 0x187c2ff45c38d22 0x17de30f85f68bd3 0x1a0a2ffc6930c45)) (q (w 0x1a4c034461f8d26 0x16de34a85b680d3 0x23ca2cdc6950b35 0x1a3c31246238d2a) (w 0x172634785c88c4b 0x19121efc68f07bd 0x197c001462f8d0e 0xe2632f83888007)))) (q (q (q (w 0x17322d9c6110b65 0x18442ef45cd8c22 0x17b630885ec8bbf 0x5a2d2c6110b49) (w 0xe3400b435786ae 0xd561aa8016871b 0x5a1a3c347002d 0x1b1c00b4395872a)) (q (w 0x18c63e280168c23 0x5a319c7c1002d 0x1d0400b463d8ebe 0x19263f080168c8b) (w 0x5a32fc7d1002d 0x1f5400b466b8e46 0x1a0e3bd80168cff 0x5a343c7a9002d))) (q (q (w 0x1f7400b46898e02 0x1a3e3e680168d1b 0xe6a00bc7d9002d 0x2c1cd40138026) (w 0x5600a839a8017 0xdc21cdc6cb0735 0xd2c1b943718696 0xdc61e0837086e7)) (q (w 0x18c21b9c3c106e5 0xf2402746318daa 0xd1e3648346809f 0xe6a016c02d0c21) (w 0x1b3c319439b8daa 0x18ce35d863c8c23 0x192231ec6b70c89 0x1b8432f46458de2)))))) (q (q (q (q (q (w 0x197e359866a8c93 0x1f22335c6e50cfd 0x1afc341467f8db2 0x1a1e36286868d07) (w 0x1a32344c6af0d11 0x1b74347468d8dda 0x5e37480168d1f 0x215a348c2df11ad)) (q (w 0x4c3434693801a 0x5400581b48d2b 0x86c10a84bf0992 0x18e425a81968d4f) (w 0x65e2cc859f0bd6 0x2c2ccc0130cfd 0x17ae3fb81f103e6 0xb32359c0fd0729))) (q (q (w 0x15741ca86b3051a 0x1c5c0c6872c8d77 0x1b1e14582cc8d8b 0x101e203855d0d76) (w 0xc4403e80f70589 0xb4c128825f0d77 0x1b262ac88a684a3 0xb1a026c04d0129)) (q (w 0xa1419286cb8ab2 0x3dc19182c48d9f 0x157435982c8858b 0x9d413b859e8647) (w 0xa3414583948d67 0xa1419288ca8dab 0x7c42ed80148db3 0x18a616f86288e03)))) (q (q (q (w 0x1c8e16f80590429 0x1d063a2873f1099 0x1d7e210814f020d 0x9b23bdc18903b9) (w 0x17041b9406d80da 0x17444b0426d8782 0x1ea61b083ea8b83 0x16623e0c1e51099)) (q (w 0x154426b8599802a 0x1f162bb857b0a9e 0x1f2600a80130f25 0x15ec2a7855109ae) (w 0x4c34447cd8aee 0x154426b87d1802a 0x1f562bb857b0a9e 0x210a3ecc2490665))) (q (q (w 0x20cc0ee47dd82f2 0x20ce3ec876e8fc3 0x210e00980150c65 0x153c2a884d70015) (w 0x7b242bc5770af6 0xa7a001c0030bf2 0x1a3c0f6c283018e 0xdbc0f680168bf3)) (q (w 0x1f52453c2f70f16 0x215c3e647d590ae 0x2a4140868c8f9b 0xa72054c115053e) (w 0xa52465c281033a 0x21ca46bc535017a 0x1f32479c61507e6 0xbb43ea47cd8f2e))))) (q (q (q (q (w 0x4c06747d58e0e 0x45408b80250772 0x153c2a882bf01d6 0xbbc2bd85770a72) (w 0x215c00a8694804b 0x15ec26b84c50f5e 0x234a34ac5770aa2 0x149434a83450426)) (q (w 0x1a56179857b0aee 0x154400a80130d05 0x15dc42b84c509ae 0x1ddc3c082ed124a) (w 0x4c0058686926f 0x2c3414961802a 0x1544341c0150026 0x15ec2bb84bd0996))) (q (q (w 0xf741f649818f02 0x26a600986489307 0x1dbc265800b1085 0x215c3e248438eca) (w 0x26ae3fb82ed0f8b 0x26b6021815301d1 0x26be21784311121 0xbb44d8c4cd0af5)) (q (w 0x1f2600587c89367 0x2a408d802712bd 0x2b405b873305ce 0x2a61af88fa804f) (w 0x5e40c488d30ded 0xf740a780c4936b 0x106449783e9088e 0x10416589af0b8a)))) (q (q (q (w 0xd7c2988381008e 0xf444d740418862 0x137c020804787a6 0x14dc2c3858509c6) (w 0x23aa020c5470606 0x1bcc2c88249029e 0xbcc17a84f90dee 0x1c542d685770ae6)) (q (w 0x1c1435686ff0082 0x13fc1a240418df2 0x10437e82e90af6 0x18742de886b0cd2) (w 0x19bc33c86770d4a 0xd7c22489b508c6 0x123c387870d0a62 0x1c2c38187110916))) (q (q (w 0x10637d86f904fa 0x31620984190c7d 0x2cc06183e90b4a 0x23ec28c844b089a) (w 0x1c2c381835f08c6 0x14d438286ad0dfe 0x23ae1af84628b8b 0x181c43588470b89)) (q (w 0x1c344cc88ff0c12 0x14d41598711091e 0x26d624787108b8b 0x1bcc17789430049) (w 0x183430582990182 0x1124231866f0cf2 0xd7c388848b0e1e 0x61438189b50e1a)))))))) (q (q (q (q (q (q (q (w 0x171437e87d50dee 0x14d4139828f0e0e 0x1d82012c6fb0082 0x1fac13e818911a6) (w 0x32a020c1790efa 0x7222e2c0110012 0x10741f647d58472 0x31c3434943816e)) (q (w 0x8e40b381c8936f 0x229c39849b9855a 0x247430d88e91066 0xa7c0568029124e) (w 0x1e2c13e82b9112a 0x24fa419c82102aa 0xcd439886170ba2 0xae43c5883305ea))) (q (q (w 0x246a419c82102aa 0x1fba453c1d5036e 0x1ee441b83031066 0x5540a4872a9067) (w 0xcec0aa87849377 0x52405b88a6937b 0x10615c87250082 0xab405680d301c9)) (q (w 0x76c0bc81b70542 0x11820edc27d03ba 0x171415049bf8312 0x1a0e3c086829383) (w 0x45a4e1c1550675 0x59c06582ad123e 0x13640d983b90022 0x153c2a8846d0052)))) (q (q (q (w 0x15ec2bb8895053e 0x16bc0ed491f84fa 0x5543fd49c58bee 0x9240b380151236) (w 0x133426588430366 0x20ce15c832d1066 0x1e5c3d084cb0f91 0x11b405680291066)) (q (w 0xa7c2a6854f0aa2 0x9f42bd8577112a 0x1fbc24780409067 0x17442f881db0092) (w 0x9f415c833b0c2e 0x173c422892e8083 0x2dc20e876b1237 0x1d8438c848f127e))) (q (q (w 0x10412487690ede 0x20cc17982f51376 0x52020c0250572 0xa41a281b30f5e) (w 0x12f4265855108da 0x225414f891f09fe 0x9f434a857b0aee 0x194442384629067)) (q (w 0x1074497891f86be 0x271e29887b30f56 0x271a4e4c6710c59 0x1ed43db84490312) (w 0x1c7c247848b016e 0xba417a87b90eb6 0x9402086951066 0x107448d893e8083))))) (q (q (q (q (w 0x213c4de4695816e 0x246e15c82490312 0xbdc38d86950f09 0x1e1c024891b0eae) (w 0xae44c0848f0efa 0x26f622484609237 0x1e1248dc91b0f15 0x19dc43583eb083a)) (q (w 0x1e241af844908c6 0x62424580b70efa 0x1d5c46e87870e36 0x1ddc49b848f05de) (w 0x1043c589811236 0xc1c2d14041804a 0x61444e491b860a 0x272e44d8334926f))) (q (q (w 0x77246cc8d910d1 0x63444e49cd8be6 0x39246cc8d90f3a 0x1cc24e7c031005e) (w 0x7724e8c2f7099a 0x1fa40c289d38092 0x264a4eac2b70ed2 0x5400b4993830a)) (q (w 0x201c2a888570026 0x133426284d70aee 0x249c3ca49d793a2 0x6344878609123a) (w 0x52439849d98f3a 0x9cc02482f712c6 0x134c3d087ef0af6 0x2f429a82b7091e)))) (q (q (q (w 0x21ac42388fa92c7 0x182430389db86be 0x1cb4362890f0e4a 0x5244eb857b05ee) (w 0x249c3f746c5817a 0x1e844348609123a 0x2f429a82b7099a 0x21a418189ca93af)) (q (w 0x243c30189269397 0x252c4e589d88c07 0x258c36289d70ae6 0x1b1605e8535056e) (w 0x9240c280491399 0x1e843b787ef10d2 0x27524b1c2b7091e 0x264c48786070b56))) (q (q (w 0x258c46c8155056e 0x236615b8535017a 0x9243b580a90ec1 0x181c435884711b2) (w 0x258c4c9890f0c12 0x2f429a82b70d8a 0x236624288028d8b 0x21ac42380a90f55)) (q (w 0x25824b1c6090c0e 0x35404f49618f5e 0x167c2d383dd01de 0x7940f586390c7e) (w 0x27e05e827303ce 0x123c26989250f71 0xd0418c894e81ab 0x1ba440389d5868a)))))) (q (q (q (q (q (w 0xa5a4ebc9b305da 0x1ed4139818d12c6 0xadc06a89d70f22 0x1ed206ac0bd0a6a) (w 0x182430387ab13b6 0x1ee448a8185091e 0x14d415b87910eb6 0x3bc2cd4963817a)) (q (w 0x275e2a38019057e 0xa1c3988837002e 0xbbc17e831b0512 0xd141a182ad0b76) (w 0x6dc0dc80d3023e 0x39404582410486 0x12449381dd03b2 0x1b9c3b787ef105e))) (q (q (w 0x123c24487d7100a 0x90e13980bd056e 0x147c15e83db013d 0x1c94154853705fa) (w 0xbbc29285391296 0xd94256857b0ae6 0x1fb4224846308c2 0x1fac3f187bf0916)) (q (w 0x10c0db87ef0ec2 0x2634017803f0092 0x182405e853503ba 0x16ac300860d0c16) (w 0x9cc46b8607108e 0x7f447e409f856e 0x112417e87f308c2 0x122c3f68343134e)))) (q (q (q (w 0x9cc3f787610fd6 0x275c396451f8482 0xbbc41681b90c92 0x209c144828705fa) (w 0xabc2dd8345134e 0x34c08f848b055a 0x20a43e781b70442 0x39404586df0ffa)) (q (w 0x12449380a903b2 0x14d404f82410a3e 0x90c423886b017a 0x182448e86070b56) (w 0x9cc46b86010c1a 0x1474491408b856e 0x19dc305886b052e 0x112404fc4630cf2))) (q (q (w 0x1e543ce879f06be 0x22c3d0848f0916 0x22e05e8535056e 0x264c121c48f0edd) (w 0x3544b1808b030a 0x9601280410d8a 0x1063fb82f30f89 0x252c045c2f50aed)) (q (w 0xccc0a483030e52 0x7742d586190676 0x1043b382b90492 0x147e174883281ab) (w 0x1240c480d50f62 0x205c24787e71026 0x1c243cc80410ece 0x35618188e88083))))) (q (q (q (q (w 0xbdc2b987291296 0x18663fb87c5099a 0x20422ccc00b0b31 0x1d9c124833b02aa) (w 0x226c14946198c32 0x204c46e8619031a 0x1c2415b8817091e 0x18663cc878304e6)) (q (w 0x15cc17e85390579 0x90425681fd0686 0x16ac42381dd08c2 0x112430086070c1a) (w 0x1f9c40a82930092 0x123c245881311ba 0x26ac3b38185102e 0xadc13986190f62))) (q (q (w 0x1e6438480410f06 0x1744334025804a 0x17618585868083 0x18661ed841307d9) (w 0x1fc2362c0a90fe1 0xadc46b46df8092 0xb943b847c584e6 0x1f3e0bc8189112a)) (q (w 0x59c01480c70d19 0x6343624833853e 0x181c415886b108e 0x2f43e2848f0c12) (w 0x2f40c680a88d8b 0x23a60aa88228f8b 0x2402362c6c51069 0x22041a289638632)))) (q (q (q (w 0x38439980d305ce 0xfac411843d083a 0x16bc2de886b0702 0x112423186790cee) (w 0x14c43e7835f0092 0x122c41587f11062 0x1bb44058027091e 0x91c180884c804f)) (q (w 0xf740bf818f07a6 0x2a41c0833b066a 0x19c42dc861b07de 0x173c2e9891d108a) (w 0x14c402482b901d2 0x271221ec15506be 0x118c3b886790492 0xa8414f817905e2))) (q (q (w 0x1a54399843d015a 0x9f440487db0dd6 0xd7c29880490572 0x20ac41884491046) (w 0x1eec3f8848f0916 0x20d4362878d004e 0x9440c87130f46 0x9e17689d4804b)) (q (w 0x1d3c1af88e50531 0x122c3a689890e86 0x9c39b8751091e 0x2f429a87470d6e) (w 0x4c31e402784e6 0x10dc21ec00b002a 0x15cc2c984bd0996 0xcd43aa85ad05fa))))))) (q (q (q (q (q (q (w 0x18543a381551396 0x2f429a886907e6 0x1d2c37a82b50e92 0x1bd4013873d0ea2) (w 0xbd438b40278e92 0x1b1605680b7053e 0x234a28fc51f0e79 0x1d2a472c73702f2)) (q (w 0x804472498982aa 0x211c19b845f08c6 0x239632a86510c3a 0x154401480150365) (w 0xa7c26684bd0996 0x9f42bd88950aee 0x10743a5498d891e 0x12b42b9499387d6))) (q (q (w 0x211c181845f0b5a 0x1c5c4c9865111ca 0x11244c4898d05ea 0x1d343a7853106be) (w 0x147c247848b0e86 0x1ce413e86c50ea2 0x1d2437a873b004e 0x2f44e540278e8e)) (q (w 0x6a4152451f8a6a 0x1d1c21e46c58192 0x940138752887b 0x11341f2868a804b) (w 0x10c402e402782fe 0xe9c1b5405d8a8e 0x166c1ee83ed07de 0xdae03485bb0c42)))) (q (q (q (w 0xf742c5c58b01ad 0x91c17f833291cb 0xd341a483ee9313 0x26ae06380169327) (w 0x275e2d086570849 0xe9e1f683a707dd 0x27661df83c30889 0xd5e1aa83570a51)) (q (w 0x276e17982f50e31 0x27761d0839f07d5 0x1c7a4efc27d053d 0x39a4f0c2e905ea) (w 0x110a4f1c031005e 0xc0c3ec49e58826 0x31c064868893cf 0x275e1d389d693d3))) (q (q (w 0x1f424f5c14f0669 0x1f46383854f0aa2 0x27b6021815101d1 0x31c4f7c0c90f25) (w 0x27ce0bf846093e3 0x1a0a4fac27311ad 0x26a24fbc54f0aa2 0x1ffc26580150016)) (q (w 0x4c00b49a99052 0x27e640380150016 0x27e24fdc4c709a2 0x1ee24fec4cd09ae) (w 0x26a24ffc9610996 0x131c2b949a993f6 0x1c1c00587d09403 0x16623e8c5510a9e))))) (q (q (q (q (w 0x55419a45998fee 0x281621685869407 0x5400580130d19 0xc6c1544a079016) (w 0x63c0ee4a0984fa 0xdc423d4a0b807e 0xd144b1834088f7 0x28360b382a892c7)) (q (w 0x132c25e85510879 0x283e17489030af6 0x1d8c35c875d1121 0x27ce22689f29423) (w 0x284e1a6834907d1 0x10fe1df83c3087d 0x1cac06380c90d1d 0xb9c1728718942b))) (q (q (w 0x286618d82aa942f 0x286e39582f10ed1 0x287639882f10edd 0x287e12681510675) (w 0x288636d87cb1121 0x288e37387d71121 0x1a02270c4e10b09 0x23ea1c4c4bb0712)) (q (w 0x19c44228367031e 0x175e0d585d68977 0xa94141828113dd 0xc141994681853a) (w 0x11342cf48fb848e 0x15542c7444d8c72 0x31c33f49ef89d2 0x97c18f4a258192)))) (q (q (q (w 0x26fa18fc341068a 0x31c3354a278896 0x9244884a298e5e 0x28863fc8a209223) (w 0x28ae34e864f07d1 0x159a516c85b0acd 0x106c430488b9116 0x6744d548618a5a)) (q (w 0x9f444a829f0352 0x28be4c583409357 0x26da518c31b0681 0x225414f8029033a) (w 0x50408349b784fa 0xbc44db414181da 0x28ce2dc8650936f 0x184251ac27d0541))) (q (q (w 0x3245144a378192 0x7b43194a298e5e 0x1a4c2944a398e32 0x277c0d7846b0196) (w 0x11ae13e8489112a 0x28ee38d82eb0ead 0x159a18fc2e5063d 0x14b41ed84171456)) (q (w 0x2dc0a48926947b 0x67450a4a3f8572 0x1da444a829f1483 0xfa2521c27d1436) (w 0xd7c522c45f0a32 0x2926173829e948f 0xd124dfc4b7137d 0x1692525c26105ca)))))) (q (q (q (q (q (w 0xf9431f8027031e 0x12bc28e850f07ba 0x291c51e83e9096a 0x193c34b835f125e) (w 0x14b42b3869d0ce6 0xd6c44840278836 0x22521f2c3eb0c32 0x5e40e94a4785e2)) (q (w 0x2b41568a35036e 0x9f407380e901a6 0x211c34f8564949b 0x29464df84b7149f) (w 0xa7c44a819d1449 0x27c2529c27d05e2 0x9f444a829f033a 0x98c1eb898e94ab))) (q (q (w 0x12c62588a2684c7 0x118a4c7c9270fe1 0x211c3c687bb0f9e 0x1a5432882b70572) (w 0x1124497835f0a62 0x1d4c41887f11056 0x2dc249848b091e 0xc5c0e447cf883a)) (q (w 0x28d444082ad02ce 0x26e44404a2784fa 0x208c3e788349373 0x14c40c6809e8f9f) (w 0x1542db85ba813f 0x16de0838109024a 0x146c28c88e3052d 0x14c415b818d013e)))) (q (q (q (w 0x238e14288e6813f 0x2252473c0290195 0xb6414e4a578346 0x7d252cc1a304fe) (w 0x3e41644a5b82de 0xa2c31b4a5d851a 0x296e1198a5a8c6f 0xd7c49788b708cd)) (q (w 0xacc21e4a5f8a62 0x8ec2c84a618d06 0x27d2532c23914c7 0x299e15a83351136) (w 0x29a60aa82b512d1 0x1e4a535c1470669 0x252c5004a6d835e 0x213e427833a94df))) (q (q (w 0x1e5c26084d10f91 0x29ce24787a094e3 0x1240ee887b01cd 0x29de0bc8a3494eb) (w 0xa923eac7d51101 0xba4141828114da 0x29cc3ce4a6d910e 0x29e60a580e294e7)) (q (w 0x1e8253dc54d0a51 0x123c3ce4a7d8926 0x1f2253fc7990a62 0x29fc3d04a818a9e) (w 0xfb432680e294ff 0x2f404f4a838292 0x22de45b83e8950b 0x10a400584bd0f41))))) (q (q (q (q (w 0x240c2ba8793084e 0x1c7429282830502 0x1e5c05680b7053e 0x297c3ce479385d2) (w 0x153c2ba84ad08da 0x104421384290f92 0x29ca543c1790f2e 0x27c2539c79b0d2a)) (q (w 0xbbc44a8a6d0342 0x1f242a7857493e3 0x1e5c213842914e2 0x15ec2a88a7094db) (w 0x1e82536ca6d0aee 0x2254543898d931a 0x1e741af809f0eea 0x29cc38e82ef14da))) (q (q (w 0x1dd204fc1cb0f2e 0x27c3c9c0bd0f26 0x277a04fc7950f32 0x9941a24a6d85d2) (w 0x22ac19f4a7382b6 0x29cc517898b02b2 0x33400380d09157 0x109c2148a80819b)) (q (w 0x3463cb857b0aea 0x27e04f8a7d0e75 0xadc294827d0ee9 0x11a439d855107c2) (w 0x2632517c49114e2 0x22540bc8a5f0822 0xadc3ba879305d2 0x1e4e53e87970e76)))) (q (q (q (w 0x1e543cc8a2f0f3a 0x148c2ba498d813e 0x1dd417489f108d6 0x1e74248873b056e) (w 0x1e543cc898d0f26 0x122c3d04793813e 0x34401480cb0d26 0xba444a89df0aea)) (q (w 0x29f439d82b70eea 0x1bec04f8793095a 0x1e4e0aa8882813f 0x1d62441c84507d9) (w 0x226c14a47cd8f9a 0x68c1798894931b 0x28be0c689bc93e3 0x180a538c0b51255))) (q (q (w 0x14642324603817a 0xae4249873a88cb 0x1e7434a879494e7 0x124c0d58a7d8e76) (w 0x344292871d053a 0x29cc3cd82f30aea 0x1e6404f87910df6 0x29f2540c7a1099a)) (q (w 0x118253ec493091e 0x12b40bc82490fc2 0x2a0406886810eb2 0x124542877505ea) (w 0x1e543cf835f0892 0x122c39d871d0f3a 0x29fc2498a7d091e 0x27c3c887a114e6))))))))) (q (q (q (q (q (q (q (q (w 0x27e3cd86fb0f32 0x2242068c4550a51 0x5e444a44558a8a 0x15160ab833a88c3) (w 0x18aa1b1c3630d65 0x1a061bd847710b2 0x14a22ac54308a9 0x234a029c0690b6a)) (q (w 0x263450147e18346 0x29ce4a7833e931b 0x22524d0c9a10555 0x19d42b64a7d85ca) (w 0x29561788a549503 0xe02441c8830cc9 0x2c406b4a339466 0xfaa543c0e901ce))) (q (q (w 0x1d6206ec37901ba 0x159a52ac71d14aa 0x181407346998d32 0x1a944bb4a89866a) (w 0x222644485669517 0x1c74524c27d1491 0x2b405e80b70eea 0x119c2838a4e951b)) (q (w 0x247a547c2b3031a 0x1f143ca491f8892 0x1824303886b108e 0xaaa3e2c18d121e) (w 0x2a4e2c98a9187f2 0x1cec3ce82b70f89 0x2a123e2c493091e 0x106c3cd4a9586be)))) (q (q (q (w 0x2a5e04f87a307d6 0x159c46b851512e1 0x22b24b8c0bd11ea 0x1a8c34e860b0c9e) (w 0x1bea4b8c0bd12e2 0x3a23e2c7a10f8a 0x106c4b845c18b82 0x5644c58a7292e3)) (q (w 0x4c44d04a7382b6 0x1f143cc49a1825a 0x149409d88d48f8b 0x240427e88bd0b2a) (w 0x2e435948d58636 0x2a664aa82930173 0x2d40a4894512a9 0x92452a4a9b856a))) (q (q (w 0x1242d789c5147e 0x124c39d82b90f2a 0x29563e287750f42 0x2a5c23180ad14ed) (w 0x29fc52a86550cf2 0xd7c245879f0892 0x1e84247879d0f2a 0x295637d87c50eea)) (q (w 0x1e6253bc0d30559 0x5e453e4a5594aa 0x211c4df84630eb2 0x2a3420d892f0ca2) (w 0x1e8c53f879906be 0x1e54249873b013e 0x1e74245879f0892 0x1f143ba87a1091e))))) (q (q (q (q (w 0x1bec3cd8a550f22 0x15161268544813f 0x6341af8507004d 0xeb420a86388a0f) (w 0xdea3acc5670aca 0x166a1bdc45f1392 0x21023cac0b10176 0x110a3cec4af02fe)) (q (w 0x110a3d0c587112e 0x225e0aa87c58836 0x211420d88c312b1 0x19d40b048c390b6) (w 0x295632e84349393 0x12cc2b24a7f8b42 0x26841184a8d8a7a 0x8c618d8341067e))) (q (q (w 0x2a5e0ad815900f9 0x2a7621484cb0af1 0x2a7e149851b08c5 0x886112822108f1) (w 0x110c046812b0b45 0x1132550c223088e 0x12bc2b2444d8896 0x2bc14b4aa38a7a)) (q (w 0xcfa552c18d04ee 0x14d44b94aa78636 0x22960d088a492e7 0x2aa611a823902ed) (w 0x2152478c27f11e1 0xad419a48558512 0x25b629d896c9557 0x1c22556c4211111)))) (q (q (q (w 0x6d2557c0c1016a 0x1df20dac0070022 0xadc37e4ab1947e 0xad437a4ab38566) (w 0x159a55acab30e7a 0x71c1564ab78836 0xae44934ab9850e 0x152415f4abb82aa)) (q (w 0xb2c2ee889101e6 0xd341a483f0957b 0x2afe0ae834287e3 0x163a560c5d501c1) (w 0x1e3a561c3cd0796 0xad43c549499292 0x220c2214ac58f72 0x2a0620d8a809107))) (q (q (w 0x2b1e18e84ef0b21 0x1ec2564c30f067d 0x8d40fa4acb856a 0xcf411f8a96959b) (w 0xb5454b833c847f 0x25462968950867b 0xa92567c32f1111 0xb741644ad1834a)) (q (w 0x1cb2569c55304fe 0x254256ac649018e 0xfb256bc0b70846 0x14b405b84230ca6) (w 0x2b6616d829e8ca7 0x2b4256dc3990855 0xa044544ad18192 0x53c20e88829153)))))) (q (q (q (q (q (w 0xc1427185849107 0x24340fa44e38a6e 0x99403e86bb0266 0x70c0df833d04b2) (w 0xc3c16a82ab0552 0x2b2c3c1433d850a 0x15b428285688d77 0x15b6143863a8ad3)) (q (w 0xa8231dca811265 0x24bc23180ad02f2 0x11241af864f0ce6 0x70c19382a8921b) (w 0xa0c06382a09503 0xe401d82ac9597 0x211442d898695bb 0x18ee295863a930f))) (q (q (w 0x24ca56fc2ed0ded 0x20ec38449338a62 0x2b8e249871095c3 0x2912572c1930531) (w 0x15ac34e864f0ce6 0x291610c82fa8ad7 0xabc2b9828503be 0xfe421588810556)) (q (w 0xe3c1cc849f094e 0x129424688bd09e6 0x2a42573c31b067e 0x1f40478ae70a4a) (w 0xc6c25283431342 0x1f409d82ae9523 0x2a4409dc26503c2 0x2afa132c31b094a)))) (q (q (q (w 0x956037807704aa 0x95425283cb04c9 0xfe42c942558636 0x22d4540852504cb) (w 0x4ec1a14a818636 0x12941e58255152e 0xaba09dc31b1502 0x129601c82558076)) (q (w 0x2b6a09dc31b0276 0xbdc3ad4a81871e 0x1ddc38f82990326 0xbd421585729523) (w 0xdd444a838f0942 0xab429481bf03be 0x12441fc843707ea 0x6fe13e854d091a))) (q (q (w 0x15cc2ba82f50855 0x13cc1c78399093e 0x15342c9858f047a 0x16420dfc1bf047b) (w 0x2b5255fc559064a 0x20a256ac72d0192 0x124c09d4ae78926 0x205c486869c95d3)) (q (w 0x27c50e896f0842 0x1dbc0d18a59112a 0x205a50ec27d0a56 0x20bc50e84b70c76) (w 0x20843f78ac5091a 0x12445748ae70926 0x6fc5624a1d95c6 0x287441a848d15c6))))) (q (q (q (q (w 0xaa209dc4930276 0x118a09cc2ad0272 0x1d620dfc35f0a62 0x46250ec52b1546) (w 0x111a562c2df01f2 0xfea574c3d302ae 0x1aa2575c3e301b2 0x4d41954aed945a)) (q (w 0x2bc605b893095df 0x99e0a5841d04ce 0x22aa4bac2ed12e9 0xadc3be4af385de) (w 0x10a42bd4af58e86 0x28cc1f44af785de 0x70c19082a89467 0x268c03e41c3850a))) (q (q (w 0x34c07043219316 0x2bee208892e95f3 0x9418782d70681 0xa141544afd8ac2) (w 0x2b341664aff861e 0x4400383990646 0xa6a07ec0fd051a 0x2be2148c2910a12)) (q (w 0xba414f82ad015a 0x43407f429b84fa 0x83c16480950776 0xac011820d0416) (w 0x25c2011c057000e 0x4c322402b8a6a 0x191202bc80f002a 0x123c416410d833a)))) (q (q (q (w 0xc8e2628574841b 0xa4a1ccc1f30599 0x108c54143bb8be6 0x39c43d81d28be7) (w 0x21ee0b781c883a7 0x15e407800b00ad 0x1f22027c03d009d 0x13044fd47c98f2e)) (q (w 0x27f626289fc92e3 0x210a50bca171475 0xd4136484393fa 0x9b62958aa2806b) (w 0x1a4a07ec55d01f9 0xae44f64007800e 0x27b615c8a1e8d27 0x26fa50fc53f1479))) (q (q (w 0xbc44d549bf8a56 0xca619489a09357 0x22ba4d0c2b71549 0xa2c38048af95ba) (w 0x1d0635a87408e03 0x147a51dc1cb0049 0x2014511451f856a 0x239601888e49447)) (q (w 0x180a461c52d1185 0x14b44c34603856e 0x26be1e189ae930f 0x29ca51ec52b14a1) (w 0xf0c0234a5185d6 0x254e29a8952808f 0x2a3a4c6c2b51319 0x27645504a738a5e))))))) (q (q (q (q (q (q (w 0x2a3e4f08a909507 0x17ca2b5c52d0ad5 0x124423545f38a5a 0x2436298890c88d7) (w 0xdaa1f2c3f107c9 0x3407e436b9326 0xfc615a89f481fb 0x28ba4d0c5331341)) (q (w 0xd344724a2f8a66 0x17ce05b85f291cb 0x281e26784bf140d 0x19e41f787dd08c5) (w 0x25f23eec5310caa 0x25f614584570332 0x1a32548c7cf0e65 0x2a860f688a915a2))) (q (q (w 0x5f60c5817d0b3d 0xd5c1cb83950abd 0xa4c05c8a1c872b 0x14ac1f9885b12aa) (w 0x12d420a88908173 0x14ec13681610ace 0x8e1eb80228abf 0x17ac33f84cf1242)) (q (w 0x297416380fb03e2 0xa9c16f82c90d22 0x9c43948559023a 0xa4c5578799061a) (w 0x1fd436b895511fe 0x63417e82b90fee 0x8c33f4a1d9036 0x3ec31481f10bd6)))) (q (q (q (w 0xb243488a5d058e 0xa142ac82df054e 0x224408e83010f32 0x12d421084150e52) (w 0x9b42b28567095a 0x1d9c50e883f0d3a 0x9041238249102e 0x2e430a89c313da)) (q (w 0x1f1c3fb87f50dae 0x63429782fd0572 0x8c2cc426d9036 0x8e0f7889903e6) (w 0x7be2108aaf020d 0x7c40da80230cfd 0x8c26789208047 0xb1c16480fb0b32))) (q (q (w 0x7bc39482df1336 0xbf408e8125050a 0x107c2b44023851e 0x1d9c0118891096a) (w 0x9041238249102e 0x185c34e89c313da 0x1e64304883f0bca 0x150429e853f0526)) (q (w 0x1fd436b85170a72 0xae40e581550f8e 0x8e0c6845d0a5e 0x157c351860b1531) (w 0xc1418389ed0b46 0x8c05c826d0c2a 0x1f1c3fa86d7031a 0x2a62011c52f0572))))) (q (q (q (q (w 0x2a2c309411d8a5e 0x172c06b41b59406 0x12f42ba41ef8596 0x9b625185da83e7) (w 0x1b1a251c2fd0579 0x21144a9455f8ab6 0x12dc1af856a8bb7 0x54c02180e68bd7)) (q (w 0x18a620d83ea82a7 0xfea0a9c0d702a5 0xf641f646c7809e 0xc5436543d98a52) (w 0x226605889828d97 0x22e225dc0bb0975 0xb7c07d855d0daa 0x22e613f829e8dab))) (q (q (w 0x24862ba83b50aed 0x135400a49838a9a 0x86c26786a69337 0x135c26280148d4f) (w 0x2aa409a807c943b 0x17c00a84590abe 0xa2c0cc897f0e46 0x3c00486d505be)) (q (w 0x156c348472383e2 0x1b5402f8059002a 0x266a02cc00f0012 0x1c8c35346918986) (w 0x3c00486d504a6 0xb1c166813500b2 0x1c8e14581f105be 0x1a460cf86910439)))) (q (q (q (w 0x265e3a889970f15 0x3c4bf825b049d 0x7060e0897c849f 0x20dc29d885f0665) (w 0x1c8c0ce821c84b7 0x20ac414855313fa 0x1b540f880590d22 0x1c8e16f800f0012)) (q (w 0x1fa242fca1d140d 0x2a543f9497d952a 0x1c4454a87ee92ff 0x205c3c587511337) (w 0x8740cc819d0e46 0x6660f8805905be 0x1bf4391ca950f55 0x13d636784f49517))) (q (q (w 0x1b540cc8a1d1069 0x94a0ccc009001e 0x217c10d8a99858a 0x2436a82df0332) (w 0x66602c81f1001e 0x7c400782df1531 0x205c4cd878a90bf 0x1640ce821b10be)) (q (w 0x46a42fc2df03e2 0x1640088a99819e 0x115c0e38177033a 0xb7c00481f10516) (w 0x1d0c1af88c49547 0x205a462c74d0e92 0x2314552c8291336 0x1a9c0cc841102f2)))))) (q (q (q (q (q (w 0x115c0e38177033a 0x1643488aa30516 0x3c00486d503e2 0x1e2a462c1c105be) (w 0x115c0e38177033a 0x2a94551c1f10516 0x5dc0ce81c10d4e 0x1a441458457038e)) (q (w 0x3c00486d503e2 0x1bd2552c05905be 0x23145528749017a 0x5dc0ce86a71546) (w 0x1640e081c708ae 0x3c00486d503e2 0x1faa462c28b05be 0x1d444cd870d0c06))) (q (q (w 0x71c0bb81791546 0x7040f8828b08ae 0x1a9c462813f102e 0x2436a80590d22) (w 0x67416f81c1001e 0x7c422b81c702ee 0x217c41446a78516 0x16434881c10ea2)) (q (w 0x5dc10980090daa 0x94c1458457038e 0x7c4162800f0d4e 0x1a7448941c185be) (w 0x71e303883f108e 0x8540bb822d04dd 0x9be4d5878a82ef 0x1a740b044578566)))) (q (q (q (w 0x28bc3678673106e 0x26ac3c581c1105e 0x1a44414852b095a 0x3dc12787510332) (w 0xb7c02c81f10abe 0x2436a8015097e 0x70427a44bf801e 0x86c2558253045e)) (q (w 0x157c2ad80f7097e 0x16400a870108b2 0x3c00486d503e2 0x59c11f40f785be) (w 0x1640078251042a 0x8be18781f105be 0x20dc3c589c9145d 0x8fe3a88829105e))) (q (q (w 0xa4c14880c30d65 0x18e4199861507e6 0x1e2c12d84af082e 0x1b9c3eb8829102e) (w 0x1ee446e8457100a 0x8fc256821b0482 0xb7c46e89970ea2 0x1a44278822f1196)) (q (w 0x66400780090daa 0x1b3c07b839d071e 0x1640f882c5049e 0x133c10d423f85be) (w 0xac410425184a6 0x94e40b878b0e22 0xbf41458a0d0429 0x3dc1628251047e))))) (q (q (q (q (w 0xb7c00781f100b2 0x204c05e870c842b 0x118c1f3881684b7 0xa4c2b3851b04b6) (w 0x18541f9867110b6 0x1ee43c588e10676 0x4fc08d425b91ba 0x2400880cf04b6)) (q (w 0x9043a887b908ae 0xed40498a98819f 0x440bc821d02ee 0xbf431b85210516) (w 0xe3c278822f047e 0x93c07b8251042a 0x2402c86cf058a 0x46e00781f105be))) (q (q (w 0x33c1da8a0d0439 0x1a44127828b0236 0x18dc29c80090daa 0x8bc10a823f05fa) (w 0xb14128838f09e2 0x1b3c007805901ee 0x1660cc82df03e2 0x33e296852b1025)) (q (w 0x16207bc12901c5 0x1660e082df1196 0x46e199885d1191 0x5de29483f50b1d) (w 0x70621484270029 0x8561e483cd0909 0x87651788950f01 0x8be0c68849145d)))) (q (q (q (w 0x19bc30684a30551 0x12b42498747145e 0x202c13987ff0a82 0x8fc14e8780847f) (w 0x5d410888d90992 0x7dc0b9816902de 0xe4c1e6879703f2 0x5ce0f183c900f6)) (q (w 0x8fe403848b1005 0x22543c08a4f145d 0x1ffc29584930e8e 0xf3427b880f0a76) (w 0x5cc11f84ad0796 0x201c2648211041e 0x61410241739016 0x123c26d42118492))) (q (q (w 0x201c1c9838b02e6 0x28bc2fd821082e7 0xb5c16e87af0f02 0x62412482048423) (w 0x2bfc3d742058bd2 0x84410e8679040a 0x1d1c25682151006 0x296c0b481750926)) (q (w 0x210c4d481f703ea 0xe4c0f1817313fa 0x5ce403839100f6 0x2b0a0bac10f053d) (w 0x124c40341e38a9a 0x7de125889083eb 0x16520fac1f50e8d 0x13dc40742058636)))))))) (q (q (q (q (q (q (q (w 0xf342a0853b0f92 0xe441c983cb0716 0x1fec31d87f68423 0x12b424588030fca) (w 0x18c210ac391140e 0x6a40ce829f000e 0x24ca10ec525112a 0x27f410a423f9182)) (q (w 0x1c1a10ac8070722 0xac2127c915056e 0x3fc05380110392 0x1e416382cf05c6) (w 0xa142a9839100f6 0x924530833284a3 0x94417e830f0f5e 0x1874305824f013e))) (q (q (w 0x1e042998a2f0cf2 0x72c1c883930716 0x5d4166424f9006 0x5d62a982dd0aee) (w 0x1fdc2e786711265 0x1c1c09f80490536 0x59c154832b068a 0x225414f80290366)) (q (w 0x11740e5807b00f2 0xfdc294425184fa 0x220415481c902e2 0x94417485710656) (w 0x78c127827d02ea 0x13fc24588030fca 0x117410a876509b6 0x1ec03c83930716)))) (q (q (q (w 0x72c0b984ad100e 0x123c3ff407983ea 0x277a03cc80700f2 0xba40b9c89511ce) (w 0xf2c1e6820482eb 0x7d616e829e83c7 0x1c1a10ac48f100d 0x201c24987470572)) (q (w 0xbcc10e8574849f 0xf1c1e6850104d6 0x1e4403807b00e2 0x1240aa884e80e3) (w 0x1fec01387f680f7 0x1b441de82110fca 0x1d1c10a87ff0f86 0x1404120807a8423))) (q (q (w 0xf341e380790fca 0x201c10a87ff031a 0x1c43c087fb0e0e 0x1d1c108880b0916) (w 0x124c127832d100e 0x151c2c24071900e 0x203c154879705fa 0x11cc0f1827d15fe)) (q (w 0x75c1be81b708ea 0x19dc35285f70b7a 0x118c3c0866f0cf2 0x1fdc298835f152a) (w 0x1f9412087070092 0x62424588030892 0x1ffc28082610eca 0x1ebc2498747042a))))) (q (q (q (q (w 0xf341e3807900e2 0xadc0154071900e 0x1acc059829480f3 0x25c426407b82fa) (w 0xc3c0f0833e812f 0x15d20bec2d715fe 0x124c41741d785ae 0x78e1af892283c3)) (q (w 0x34c108c2850559 0x8761818334842b 0x93e22183a10889 0x144428183bb03b9) (w 0x96e54a881684a3 0x9ae32a860b11ad 0x35a145c14912d5 0xb1604d80f30bb2))) (q (q (w 0x96e414825b0fdd 0x1fb21c5c4890916 0x20bc2478827152a 0xe2e29b838b102a) (w 0xe4605e841b10a1 0x2bf21c9c7230f69 0x102c29443a1827e 0xef613581e28777)) (q (w 0xe2c1e3c48b0ea1 0x106c4a843c9891a 0xe2c0f0874e8797 0x24e21c5c5370792) (w 0xa4a1e4c0bd056a 0x1c403e43cd9096 0xc46038831080fb 0x2402205c07111b5)))) (q (q (q (w 0x1c4457444580e2 0x116603888b288af 0x262a239c0711161 0x1c400a447580e2) (w 0x1216038894e802b 0x4a251c07110ad 0x1c4005401380e2 0x12ae03889628017)) (q (w 0x275218fc071063d 0x1c454b44bf80e2 0x136e03888d4899f 0x22aa278c07114a1) (w 0x1c419044f580e2 0xcf6038833c8643 0x66227bc07115e5 0x1c450e419980e2))) (q (q (w 0x166038805889ff 0x20da038c0710381 0x94c41a41c18716 0x1444281828a8abf) (w 0x1d340f187428517 0x61412482508b7b 0x176625688d084a3 0x122c244825b0ea1)) (q (w 0x1244b445f7891a 0x123c3a888170fde 0x17ee0aa82b50a22 0x1d54416897f1035) (w 0x163a348c38b0c63 0x13e425e88430802 0x1762353c5750aee 0x25cc11785d98822)))))) (q (q (q (q (q (w 0x1fac3f687f1017a 0x144428187430fce 0xbdc35346cf8a1e 0x20643b387290a9a) (w 0x1244b4828b04a2 0x9460aa82b50a22 0x9443a683bd0e91 0xad428785110d9e)) (q (w 0x2e430a4251892a 0x204c011818d066a 0x1d243fa87c70dae 0x17ec34882510056) (w 0x17dc0aa82b50a16 0x2e424981c08173 0x131421385988383 0x15d44c182518aee))) (q (q (w 0x64c394876705ee 0xa541498813016a 0x1534288850311ae 0x20a40f188168517) (w 0x143c145860910d6 0x1fbc0e08491056a 0x124c2af80b90926 0x2e615a828f0172)) (q (w 0x70640e8933103d 0xef640881e31039 0x2e42afc48f1041 0x204413583bc8bf7) (w 0x78a135c50f0a22 0x17ec13543bd90f2 0x2e615a80b90fd2 0x952278c4f1097d)))) (q (q (q (w 0x22f42c9823107f2 0x8b419042558636 0x9542928add0552 0xc6c518833f0126) (w 0x25a420883a08bf7 0x1d5415b804910a2 0xe2c40d80bd0a22 0x2e43de87f3126a)) (q (w 0xb8c51d43a18716 0x25a42bb871f027e 0x21440248411083a 0x1cf43d887ab017a) (w 0x158405c8511156a 0x1c92348c38b1296 0x214420e85fb05de 0x722367c7e7017a))) (q (q (w 0xaac157828714ca 0x1b4618d859307f2 0xe841c5894b0bee 0x1b3c3d546918d22) (w 0xe84348813b0172 0x1ec41de828a8d9f 0x124405c850f0f6a 0x1b3c1d086910276)) (q (w 0xe2c4a582548517 0x127c21588d084ab 0x10dc45a84f3071e 0xc6c45e859307f2) (w 0x124c145825505de 0xe2c4a583a10d22 0xe443f342558bee 0xe4440d428b8fe2))))) (q (q (q (q (w 0x1ec21d0c38b1072 0x29121c8c7bb0722 0x13e44d3815b011e 0x13cc43d826902ce) (w 0x165411d83210392 0x2b7415582a907f2 0x1b4429285590aaa 0x21ac0f143218636)) (q (w 0x235c20d86091056 0x124440b80bd10a2 0xe442fd83210926 0x143c288828b0742) (w 0x9542fb80b9051e 0xa2c15b893c8517 0xc842fd43918716 0xadc1c8813b0e7a))) (q (q (w 0xa3c2fb82550516 0x153419042558172 0x4ec135428b8da2 0x1ecc2fd828b0922) (w 0x9542fb88250fd2 0x2e61c5828f0172 0x1fba118c2311179 0x1f20f1c82903c6)) (q (w 0x164c2c8843909de 0x12f44ff425588b2 0x54308426b8f72 0xe2e06980e68643) (w 0x23b20e3c1c70525 0x2c3354391850a 0x6c21d0c013002a 0x5434741b18016)))) (q (q (q (w 0x103a1dec0130016 0x109c2bb43e187c2 0xc9414282b0881f 0xcf401d8afe8bef) (w 0x1a4609182c4867b 0x4ac18646cf857e 0x8c62a682308dab 0x1c0638a85370e1d)) (q (w 0x16fa383c0b90e21 0x122c38347239456 0x1d1e05c87010e0f 0x23aa3b2c14f1395) (w 0xfa23c0c50d0a06 0x1e5e287850306be 0x1434288850311f1 0x1f0e05c89b48f5f))) (q (q (w 0x1f26381835f0e11 0x1f0c38689990f5e 0xf2a3e1c0b9156a 0x23dc3cb43cb815a) (w 0x1f9628585030836 0x211c1f485d908bd 0x140c304860710d6 0x1a222ecc50f0a1a)) (q (w 0x131427f80130016 0x15dc4c18575084e 0x2abc37b86f305ee 0x17643d782950326) (w 0x1c2c3f287130a9a 0x1c34384870306be 0x2e428885030276 0x14463a387c30922))))))) (q (q (q (q (q (q (w 0x25e22ecc54d0b21 0x140c55b47478836 0xb842ba47af8a16 0x4c00a86488f87) (w 0x4c34447e58016 0x20e429b88308fef 0x1ffe24587108ff7 0xa3c2fd8ae30515)) (q (w 0x144405c87070e02 0xa2e2ac8a5c8173 0x1652288c95b0ac9 0x543fb47078872) (w 0xbb444f47f78016 0x201e0c987689007 0x2222068c54f01a1 0x140c20d88610afe))) (q (q (w 0x279a405c1550a16 0x203e15988ff1136 0x16ec48d843112ed 0x9d4061859b0b3e) (w 0x1a9414982910132 0x159c351860b0d2e 0x203a04cc53b0836 0x92449b40c3830a)) (q (w 0x71e29781c6901f 0x119a424c89b11fd 0x51c22144678cea 0x21144ca892e828f) (w 0xce233ac35f0ce2 0x212e2d1891b048e 0x188a426c30714d5 0x93e221824f0826)))) (q (q (q (w 0x1a3a221c14f1559 0x8cc0e448518352 0xb1a42bc2b1058e 0x215e42b82b102de) (w 0x21ea42fc42900ad 0x211445642338466 0x1f0a43cc53507e6 0x109c1de47c38aa6)) (q (w 0x15ec21483bc90f7 0x228c266854f0aa2 0x22dc231489f85ee 0x26ba455c44906be) (w 0x138e2c284e309be 0xa82456ca0507f5 0x69434748af815a 0x212410e48b18336))) (q (q (w 0x22ce21789e49093 0x1e4242bc28510ad 0xb7414e48b590d2 0x22f622489be916f) (w 0x6143ec889b0521 0x2b741ab48c58566 0x236629988fe91ab 0xf3246dc2e10ead)) (q (w 0xf3629985170a26 0xcaa1a8c00b06a1 0x1cc03a84a50422 0xa42108c0390076) (w 0xf6c21a432b8326 0xd7c3b048e192e6 0x134c3e148eb8ed6 0x109c25e843c91db))))) (q (q (q (q (w 0x23de2bb89210aea 0x15d243fc27f10fd 0x6bc34748f988da 0x244e21489f69203) (w 0x7d2479c8f30fb1 0x92408d493584fe 0x219643285be926f 0x2b449a494f8a5a)) (q (w 0x220e2a38883013e 0xa8a4adc089088d 0xf744b949638352 0x25ae13f8ad892d3) (w 0x2b3c29d8aed12ed 0x1ec04c497f8a76 0x187447d860b0b46 0x14b420d85670d46))) (q (q (w 0xe64009407b8a76 0x1a0a07cc28d01f2 0x15dc2ba8427097a 0xbdc3ab428d953a) (w 0x244c4c0439985ea 0x1d5c3c588a31227 0x12f42cc49818732 0x15dc4908575084e)) (q (w 0x4d609a80fe9307 0x1e8428285151105 0x2192441c41d029e 0x1c6a432c14f0842) (w 0x4d4166498b93d6 0x21441524135858e 0xb363958a1503da 0x16261e283c30b11)))) (q (q (q (w 0x55c19c808d088d 0x2ce059896882af 0xfa20a3c431028d 0x1196339864f08ca) (w 0x4c421d48518d3a 0x165c43688c892d3 0x21b60f988208b2f 0x15dc436892110f5)) (q (w 0xf24356486d85c6 0xf2243dc0310dae 0x182c2d789a101ae 0x182448e83c8932b) (w 0x195444c895301ae 0x51c42585c9132a 0x1bfa425c0bd02aa 0xd341a487c71246))) (q (q (w 0x3142e680d692a7 0x2ce13b80b28b9b 0x2a0c2e4899581ae 0x176e1f985da9337) (w 0x268621484d70af1 0x15d421384bd0fed 0x1c444d5ca9d0aee 0x21e430a49af8aa6)) (q (w 0x1bcc557841d13d6 0x2b8c55a49bf935e 0x1bd24dfc9bf1393 0x2abc46289cb95c6) (w 0x14d406189ca918b 0x1bdc4df80c38df6 0x26fc17180c2937f 0x30e37b88c50de6)))))) (q (q (q (q (q (w 0x154c462c8a30e21 0x109c3fb49bf8186 0x2abc3b247f78852 0x15ec21487d08ecb) (w 0x1bcc38888a3099a 0x14d44df86fb0eca 0x1d9437d49bf8186 0x26fc17b82e10de6)) (q (w 0x30e4e480c30a6a 0x1d9618189af013d 0x2abc0a7880f1395 0x1bdc3b289af8de6) (w 0xc0c04f8553118a 0xb8c4d786f68ecb 0xc0c04f876505c2 0xfaa061c0c31392))) (q (q (w 0x842c5436586ca 0x254c43d89390862 0x17442c38923121e 0x9dc35283f3108a) (w 0x185c28b851d04ea 0x2aac4c686130c2a 0x55405e82b50a6a 0x10aa13ac0c30043)) (q (w 0x10744ca42779322 0x1d9620885768a2f 0xcec43d899b1271 0x21e430a85cf0cca) (w 0x154c05e82b50eca 0x30c0aa851f013e 0x1cb2462c275060e 0x1cc438c8a010326)))) (q (q (q (w 0x21e44878411083a 0x1c5a4c8c0bd07e6 0x1cc438c880f0926 0x21c48d85c90a2e) (w 0x21ec49c80e913b2 0x18542e786650676 0x231417082e31322 0x27c2a98275060e)) (q (w 0xad405e81550a3e 0x251c07140c38186 0x145e2a9886c84eb 0xe9e1d383fd0849) (w 0x124c1fec97d0e95 0x1096410870b103a 0x9da436c4930e95 0x109213bc5771242))) (q (q (w 0x3ca061c0c30abe 0x2552079c3db07ba 0x9240c283311136 0x249c3f44425856a) (w 0x154c171898290f7 0x25562498748918b 0x228c407c767101e 0x1ca405a855302aa)) (q (w 0xb84407497d918a 0x231439480b512fa 0xa407c81102aa 0x60c0ca80af0326) (w 0x2334409886911fe 0x126c24787c70dae 0xfcc47e85850452 0x184c30a860d0d4a))))) (q (q (q (w 0x151c1818273043a 0x55440b880f013e 0x30c38488110d76 0x62c03d4003851e) (w 0x1a742df407b8132 0x23ec0ab807a8133 0x1bfc38286f5156a 0x19a4351861d0d5a)) (q (w 0x1a944bb84310d42 0x124c20d85bf0d2e 0x151403d40c38e22 0x1bfc38286f5156a) (w 0x16fc351861d0d5a 0xc1c18284930836 0x1c2c38987110186 0x3a4326892280f7))) (q (q (w 0x1474359803f06ce 0x406b40c3817a 0xf74345400186d6 0x87601f80e88317) (w 0x1154225818b01ad 0x44258419018a 0x2aec074803f0003 0x247443586690792)) (w 0xad414b86010c12 0x3162d38155017a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1894658334834096360975550651591534362011779179320368872871754425212260774746742279206312272548141615605137412),(1,9334917262252395995189),(3,1130529961582698643),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(16,314472436869216413391299977241),(17,2535551293663944921236690677604377),(18,990894183878492284),(19,20771662138204163540983990606809604102),(21,4612122914324245553177),(22,89070240825351),(25,1324114368627277863),(26,459406197741830160),(27,11275411588),(32,4787228084364564846807963481251985),(35,2576128492272047016320048250077190),(37,9740205152083120300036),(38,62870636635070970534658181),(39,1884359),(41,1582216129874555527191914881269764),(43,1144042962843959422),(44,102815948365981),(46,14093884494344469569567),(52,14351918195407746891782),(54,8855234388183685071007),(56,1139539363417579677),(60,4612122914324044128281),(61,5111642627483055259690430720548888),(62,95668115996806),(69,1139548159443640477),(75,12961311711837531361708062153480650756),(76,1891581670873530460),(79,1523770),(84,107606942186582415551791124),(89,414377898720796691),(92,974901),(97,540385181898065305865229002580331793162246),(98,8835172234289301122786371791736298512027770291340189354808476421144576006),(102,12080873621),(103,15301845109),(104,1139539913844867250),(106,96718751334931471333040153),(107,152834129715218),(110,841827035144221047638863323145),(121,10404346509172259651611),(123,84627131914996503032307732),(124,619035913626977496358974627987),(126,986391685037916307),(134,76773468046097090494890110),(135,121506639339669),(141,314474552636884617939814580269),(142,65969186582489334403039671526820618246),(154,619035913036677177452637946002),(156,11946737823),(157,17114144825),(160,85837127659277656353087508),(163,12987079838376688885791),(169,5679763013002827735793166304034833),(171,871606505301559601066620157969),(175,12886220956),(176,1711437685778710636),(178,124825206662251983023669283),(185,103366240993426),(186,1139516820744798354),(187,1148555359906709682),(190,139101174456489),(203,11419197076555677939049360733958707010131013451780),(204,842268249014116476),(216,579421832369809290518511001762),(218,2576175540340474259265989263163417),(222,1711436584052023349),(223,13134536697925339783204),(224,107602884474855998054113353),(225,12550791337),(227,37782916814571435219894308),(228,1035923583082487970),(233,1135933792441156705994167803887624),(235,1139548160517480635),(237,732945134742291729435532140552),(240,15436423270),(241,102767550131266310222815257),(246,103366241001619),(247,23575750718060684598444038),(249,1139548160853369020),(250,1139513522210095252),(251,144294678971646624732516993322805295824902),(258,140203706269889),(260,11069113823728717037580),(262,139654150996068),(264,17047224455),(266,12550717463),(270,84626873593025476285333509),(272,13208400238163494576175),(279,287234733911821992300728696873),(280,1148557006153941126),(281,126455314186407),(286,9408979020254428250293),(287,2535603292888878165250942257766473),(289,15369338924),(295,7971858516062876695847870973624352),(296,626473226486803862050391171156),(297,131953475952696),(298,1148555360107364486),(301,1080989258451591193),(302,97318120980524),(305,1085498365838729361),(306,140204511314071),(307,30528955996469640005132313),(309,1139541012483932224),(310,8744815141316982169778),(311,131953006452788),(314,84631817937443574004260884),(315,76473782318449445920194716),(325,9408695264887715373203),(326,76473782548133026446155828),(328,1387139475112755220),(333,693322893679162034484863508488),(339,12752142471),(354,405340461017030679),(357,14794640053176776130566),(358,6936791018365973692444),(390,311984466277949301900057903110),(392,869299743993495686),(399,9408708771837367287942),(400,8634058123374821933128),(401,1139548160450330797),(404,17114079391),(405,11363649243757330931732),(414,106115422822557),(419,89070240825411),(424,128657491853509),(425,1144045712696983726),(426,950348591616016516),(427,9224173766658688598148),(433,982954919263072627079889969158),(434,12544240884268099280916),(436,11953868503918762827780),(439,139100369035427),(440,21878079559),(441,21878325319),(442,1053968771944571042),(445,287234733838021518402490253380),(452,269902968788186869195566759980),(453,10330856755609555116040),(454,923326993851793540),(456,17114292374),(457,68915855650599323681759257),(458,628949709146599426510627586180),(459,1058434982672908420),(460,1139514620110077996),(461,128657491853447),(464,1053968771273293926),(467,473729549459073222025188354138179373326356),(472,1085498366912733360),(477,1017936126030790834),(478,128657491853408),(483,15503523880),(484,84628386424216047893815318),(485,5497692750995587244114),(486,4538385486421401444388),(490,1513254010118275088),(492,841874792916514527083062009876),(495,1787978535727161362),(496,1126021967399051418),(498,31058203380799044118089469299689727936318880743430),(501,1531274456545656852),(504,11363577191111498047513),(505,3416373),(510,6198560925111036583961),(515,66801232054392092378579076),(517,619026846056096037842839535750),(519,1139548159376588957),(530,2352920464969006630196708823474196),(537,1576312652513886238),(538,1576329145188302878),(541,139652943790238),(542,1053962173263708200),(543,193520556802127),(545,37783433390982036237852701),(546,1085473624947933318),(550,2048768509300306193827614299308036),(555,97867340628112),(556,140200551514246),(557,1053968771944571045),(560,12617949221),(562,1042380575912010649777996333092),(563,14056941461103859761188),(565,1031439776006709404),(569,105015240040582),(570,106115691053190),(573,108210888664126757219663910),(578,869292046472691846),(590,128452869835063674763231274),(593,1139531664621674629),(594,1556615),(597,1085473625686147206),(600,13134604256868626178089),(605,15385039467768126316549),(607,869298093786660998),(615,869290396399935622),(621,1148550409084084358),(624,115457101795695841316945967),(625,34894767854672817126366638836999545505940800405510),(626,33551602663466231138893870),(627,1648386740300103726),(632,869298093786636422),(633,1080995317913796782),(634,869298093518200966),(635,1139516819939500166),(639,1139541012483776675),(643,170157966931520221232220264438032161382406),(648,37783433390988084021837860),(651,139100771557472),(655,38386531012023421849829401),(674,11806353092075854307345),(687,1876064),(692,208915598770268),(693,37783433354955438108090436),(694,12752068771),(708,210015244378174),(709,19948530537359028045004804),(715,38388006913677255932002349),(716,128657491853396),(717,14499438098204019703812),(718,1825580282690812405835944039596036),(719,14647012050793696116740),(720,14794766178158820032578),(721,14610172612439680614406),(722,15089733908562725355524),(723,15089787958356128956422),(724,11400650846886330859556),(725,3481897),(726,139105066270805),(727,3547417),(728,3252489),(729,3350793),(731,25942680003083386629978382538154258800297690316804),(732,3481929),(733,14462598659850004201478),(734,841868141684265480612632395801),(735,1711437685778710620),(736,240188175866946180767973277704),(737,3449161),(738,10940022933),(740,3252503),(742,2150175606465360032561454834180114),(744,3449113),(746,3121433),(747,1031430429688086701),(748,140204713033918),(749,126033911278571412229750804),(751,3350811),(752,3416349),(754,3514653),(755,3547421),(756,3547437),(757,37783433323425292444311597),(758,3350823),(760,3449129),(761,309510702520570672447161049110),(763,140200283259030),(764,6936791012318324490336),(765,17114341564),(766,3481901),(767,3187015),(769,25692367130158954212229145),(770,2629913),(773,3547445),(774,3383611),(775,103366643851428),(776,89070240825416),(780,12544308441011691626516),(782,3547457),(783,3187055),(785,14499618272979467206722),(786,3252551),(787,3285319),(788,12544348973407935168532),(791,3285329),(792,9371972902526925578265),(793,774708206148550700),(795,9224227824150619988131),(796,14610298737421724516418),(797,37782916823603376439337033),(798,756693807639068712),(799,15053020595190753755202),(802,1144003375592931454),(804,1026909785281298532),(807,3449173),(809,4612172453921891262489),(812,12950091770787864870978),(815,729668911339962396),(820,3514721),(821,1035916984536039526),(824,3416421),(825,3449189),(826,126034796794364337683243044),(829,15237542090120171896870),(831,89070240825428),(832,292187098531859823111512309828),(833,1053962173263806516),(835,864780198695960640),(836,89070240825368),(837,124826092412252981700476978),(838,1134996176338190460),(839,89070240825440),(840,49479902519319),(841,10330469437794794242065),(842,250093207523047756379608817689),(844,1589839396126752860),(845,12752216214),(850,3383679),(851,9408979025752724308012),(857,14647012061241271173124),(861,864790090139246617),(864,837765198806908986),(866,846776247359086725),(867,126458737082518),(868,9408708775686597656730),(869,9408708775686597656746),(871,777463220229410247710043504663),(872,1148555359369568424),(874,311989604766107510881617313798),(876,140200283291802),(879,1134975278569955337),(896,139653412741144),(899,140203706007711),(913,38388006981251043699605572),(928,415961757322706005379592093700),(931,126941823295057424194216021),(940,8032775075259351767879019085283394),(943,85838345315541998721253396),(946,139104999669853),(957,89464237146013418689732616),(960,13134617764367899893796),(969,96717644530288697490612249),(970,118780098020886115820675078),(971,12544321954009664102473),(974,1393944954803470532306562123364968728857985028),(976,314473646569853338256736239648),(980,12544200348022356475909),(983,1711436585864274005),(992,106179065807071620372715647736749119029252),(993,139104060137645),(994,12987070831177568526368),(996,6778560536),(998,9335043396581630361644),(999,1134975281522778137),(1000,139105066909720),(1002,8486317517809133043862),(1004,11806208975238511042601),(1006,8762466468942753759498229521203268),(1008,1139510223473844393),(1010,1053967671761666148),(1019,1139539363417530392),(1021,1144052859253260407),(1023,1892376),(1025,1139548160047718573),(1027,774674667687813157),(1029,314474553301111532426422059033),(1049,623978605991876633357194600572),(1053,102762421346442267177951261),(1054,1711436585663037499),(1055,3449141),(1056,2150158270771006118228631549427716),(1057,1139541013557887020),(1058,3416405),(1059,3481957),(1060,314471831225597886820583243808),(1062,11806488217657465569311),(1063,19647110820269304077090824),(1064,943345372769180227786066395172),(1065,1026915284316102803),(1066,1360019),(1067,75566350083975525657018518),(1068,3383655),(1069,3416445),(1070,3121473),(1071,76776124651994073097543806),(1072,309521885637894506920878211097),(1073,2629917),(1074,314474553190431056988847144989),(1075,584378427639960483573290868876),(1077,3514709),(1078,16174022696),(1079,103366241173525),(1080,93091568209845899315527725),(1081,93091568007182266615046185),(1082,12987070831177568092189),(1083,14020088513050675159069),(1084,15384998935372486844436),(1085,84628349400110315732148244),(1086,131404391661743),(1087,1139534964633067701),(1088,12752167062),(1089,42040506797308662302186589517112655901),(1090,958536),(1091,1139516820744978580),(1092,37783433390982036238073888),(1093,309521886338902306918830047264),(1094,140204713017532),(1095,114860497212373625362620436),(1096,2150158270771006118235229424582662),(1097,1004422574141300882),(1098,12617949348),(1099,106390084249006641368277017),(1100,12544308438262509412371),(1101,2629941),(1102,19647110842791150504640532),(1103,1139543208487002208),(1104,114852565098911132447055901),(1105,1139548160852983981),(1106,125906699329699),(1107,49185046273900469134422462840629829652),(1108,103366241099939),(1109,287233222680719981267640721444),(1110,945849665925146561014867607614),(1111,99517749035029),(1112,815244452360765536),(1113,12987079838376621940768),(1114,762629099501846999703105216532),(1115,1139513522210095268),(1116,103366643851412),(1117,11400610310641192304676),(1118,13134644787066249257001),(1119,11342733462),(1120,13171538285660035973212),(1121,1878069770600488980),(1122,1139543209426526292),(1123,1711436585662906427),(1124,1711437685778587693),(1125,103366241132707),(1127,1148557009375518910),(1128,140204713017564),(1129,1139510223473844388),(1130,1125997774250328196),(1131,11363577186163293044761),(1132,11363649245406799765540),(1133,9334903784443023360044),(1134,15302295669),(1135,16912392245),(1136,58156280634436545444287088192949305364),(1137,12953542806),(1138,3136320309993406652420),(1139,90720179495058),(1140,1134975280180633625),(1141,1026915278745280556),(1142,139103590375597),(1143,1139548159443689629),(1144,9224227823600461521050),(1145,287221736446425457360216891433),(1146,208915598639155),(1147,76473782548133025640849448),(1148,1139548160047677605),(1149,11806488200064675471401),(1150,11585127269531094761514),(1151,11363716799401210322980),(1152,8449424028012110823520),(1153,1139548159443738805),(1154,1148557009039663285),(1155,106115422920868),(1156,995382389537726610),(1157,131403183644834),(1158,1042400223539132569968949502025),(1159,11363577186163292930073),(1160,20771662175345689708212640710629072921),(1161,76473819441621173865259060),(1162,93091568020694714965925929),(1163,10367362937489166041120),(1164,160950945523554989120541605908),(1165,119688341966159519812812806),(1166,3514649),(1167,103065206230698530420891684),(1168,139104999809212),(1169,12544168821175362166809),(1170,1139540462862344365),(1171,84627500849882925092773908),(1172,17046683748),(1173,693275741144415467583658205204),(1174,139105067114622),(1175,12544240884268099248148),(1176,102762421346442267177754644),(1177,13134568225872584286281),(1178,139100771754132),(1179,314474552636884617939814555689),(1180,84628386334139105665007636),(1181,10957658747847871692832),(1182,17046683688),(1183,693275741587213894793495289881),(1184,138001327235236),(1185,102762974748764479068282905),(1186,11400340056725499576328),(1187,12752142359),(1188,9371810779537410039833),(1189,16980598910),(1190,12986944727638283100185),(1191,314474552304933298255260221472),(1192,4612235508165166907412),(1193,22817562677),(1194,16173924392),(1195,12544339976654510792724),(1196,12544348973407935283220),(1197,12986944727635061776393),(1198,4612172462718655553572),(1199,869294244891959444),(1200,1053962173263904832),(1201,6936791021115491385477),(1202,19647110820264355536486408),(1203,842272647731773588),(1204,139652943790241),(1205,102816485187732),(1206,14020097521899197440029),(1207,14020088509750864994333),(1208,139104127590618),(1209,27808430166954960969154580),(1210,1139516821348917417),(1211,14093884498194169839678),(1212,15495828038947439476828),(1213,11363716799401008857108),(1215,2576175540341175249067534040178745),(1216,1139509672307753004),(1218,1080989263283986477),(1219,1878069770264944708),(1220,11806208973589243617321),(1221,792336032560347070147825434676),(1222,287231407963689860433635909652),(1223,693322588901493429982753660948),(1225,1531287650685181972),(1227,1080989266975457317),(1228,1026913077574279192),(1230,8154384221869138354346),(1231,140202565394622),(1232,9335178513916435472541),(1233,12752142495),(1234,12752142483),(1235,140200685994144),(1236,1139541013557887076),(1237,9335178533707644641304),(1238,84628386293598462681448465),(1240,1139543211641372845),(1241,1139543211641413805),(1242,1875992),(1243,864790645868568640),(1244,8486317523306758316182),(1245,85766269313049),(1246,13134604257418516668452),(1248,815249400096120988),(1249,11806353092075854364697),(1250,130872897946866261183111176),(1251,475399504078475974550111887380),(1253,327704),(1254,11400340065522666471432),(1255,1261038683667202055),(1256,1139541010537619484),(1257,89463204128345290686365721),(1259,31058292597392628380064281093910410247800344510484),(1260,193520556695584),(1261,1139514621720625180),(1262,1531270607986597908),(1263,12617949332),(1264,1139514621720789020),(1265,1261038684137005063),(1268,815240603533221912),(1269,11806353092076257083421),(1270,1441187617638129681),(1271,140203907703006),(1272,139100369035433),(1273,13134604257418381959203),(1274,11363577187812761837593),(1276,131957100593356),(1277,1139541013557977306),(1278,139104127500461),(1281,11806353092076257083417),(1284,140200686035110),(1285,89464237146013418421166085),(1287,76473450412166856345714728),(1288,425883413369146834369548369936),(1289,1531287651155091523),(1290,815240602995916828),(1291,869298635421351964),(1292,140200686010518),(1293,851279841818148892),(1295,68725584339012),(1296,32040076400015576356077584),(1297,72539460291987127899766800),(1298,815240603533221972),(1299,8486371568151554080916),(1300,8486317514509389709340),(1301,14056941452306693111876),(1302,1878069772278464604),(1303,13134568225872584024105),(1305,287229897544375191933047832584),(1306,12148048020),(1307,6678451024144154902600),(1308,56826192017950459277180956),(1309,990894183341326377),(1310,4612235513113841344553),(1311,84627943648315082530856985),(1312,6678500568138102079516),(1313,99512245125148),(1315,99517413490845),(1316,106115020071060),(1317,1085473625216491680),(1318,6004286543808853847535879765303304),(1321,99517413433428),(1322,1801509126556827678),(1323,103366241132713),(1324,102816485318825),(1325,128654404575399),(1326,9224227824150619857043),(1327,32644723786275776908001300),(1329,1148555356685066407),(1331,25692072022796068251238425),(1332,29319587364910404303265800),(1333,11806353092076257083423),(1334,139101174407316),(1335,1139543212245614718),(1336,693275741144415474181533311001),(1337,37782916814578033094991913),(1338,180756172468212223397914157078),(1339,11946737687),(1340,84628386293591865611698196),(1341,1148557008368713906),(1342,106115020202148),(1343,311992929939422357805041467422),(1344,15772393628),(1346,3726625146244608368665),(1347,693330445480474882375107682312),(1348,19647332217222037070069768),(1349,7084004634600371822633),(1350,1711436585663029293),(1351,51180409762775086090076171115845353492),(1352,1134992876326527001),(1353,140204511314098),(1354,3726625148993387438105),(1357,35061247084264401714487304),(1359,881506399539400608224763093028),(1360,9298005789396704665724),(1363,140200686092464),(1365,11806208975238309609497),(1367,3557007381),(1368,693300826797934867352828223513),(1369,105556941905961),(1370,105564391022645),(1372,15503483030),(1373,84628386370172851560062996),(1374,234970917046957106232311787439121556788302328103043078),(1375,17114710203),(1376,14056563113100126093320),(1378,66497819940297229112336524),(1379,1148555360107765935),(1380,106115490078896),(1381,99516809453715),(1384,846776247090651269),(1385,1139515171880214682),(1386,8412530538214551486492),(1387,4612235504316674449433),(1389,129207448993948),(1390,1458311),(1391,1139516821280751640),(1392,102762421346435668765810712),(1393,1384472),(1394,93091568209844249846718484),(1395,15302205540),(1396,12986944727637813633041),(1397,14899789971),(1399,9371810785588751483035),(1400,102762421346442267177754649),(1402,810740296735727641),(1403,1139540461855711389),(1404,10330856742414945779720),(1405,12544781321171186032660),(1407,12953542822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461410,get4 s2461410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c0c5c48f1055 0x30e41a86eb0fb6 0x30c14b889b0189 0x1f6c05e891b0b92) (w 0xc1c0aa88090dd6 0x31615a802b060a 0x10c2e985ab03b9 0x2f446f80c5135a)) (q (w 0x6340c54043856a 0xad401588350086 0x185c00083c88087 0x20fc48e886b0cd2) (w 0x1240e886010c12 0x30c5348295007e 0x93448d85a70b92 0x1bac3ed88df0086))) (q (q (w 0x55418283071012 0x615a802b017a 0x401fc4930ea5 0xad401588350042) (w 0x600188df00f6 0xeb424b84170c45 0x5842df81450b76 0x161455588fb13da)) (q (w 0x20fc35286170d3a 0x8629d82b50c02 0x26ec021c423129d 0x123c40e40c38e56) (w 0x8448780c5831a 0xad436d87cb0ff2 0x160a010c82110da 0x288433084970866)))) (q (q (q (w 0x14ec36d87f90b4e 0x18043528305060e 0x16fc20b8161075a 0x37a0eec83f0d3a) (w 0x54444e8087128e 0x243c304891d03ba 0xa1417e80bd056a 0x21b206fc303013e)) (q (w 0x208401080df018a 0x237c03d80011046 0x6141c440018006 0x2bc4c64021831a) (w 0x6540cb807b8d66 0x8431c83890306 0x64403d85a48043 0x18e408e80210302))) (q (q (w 0x16fc24b83ad0c7e 0xfcc42d858502c2 0x184c30a842f0d4a 0x1f1c36b8a03036a) (w 0x7da010c53b0fea 0x123c409407b951a 0x205c4aa88190046 0x204435d88190042)) (q (w 0xc46f80010e12 0x123c1c94001851e 0x862a988ee8007 0xc011c4930e79) (w 0x437e87b10f72 0xe24787b48003 0x2840b380290d11 0xaa416e81f5053a))))) (q (q (q (q (w 0xc0c04f827d1102 0xbd44ef40af85fa 0x66c0d28688818b 0x476265857a81bf) (w 0x6064d587d10852 0x64624584e30e1d 0x32a0cbc4930de9 0x64438841b590aa)) (q (w 0x111c3818ae907a2 0x186c44186a50cd2 0x107412483370c26 0xbcc37986f7029e) (w 0x1ab437f89df05ea 0x27c2a380af0e16 0x1c420c8c9cb126a 0x120c0e441818302))) (q (q (w 0x2204156823907f6 0x4405080a5085a 0x60437980cb1106 0x2bc385829d0052) (w 0x1be413e81cb0322 0x26d438641818002 0x2114381893103bb 0x53c12483370c2a)) (q (w 0xbd417986f30dee 0x2b4057870b0302 0x2be00086f90322 0x60605087d510a9) (w 0x1df2057c0af1395 0x244c14641918092 0x40fbc78b03eb 0x1e1c34a877c851b)))) (q (q (q (w 0x1c6c3c582b9091e 0x2bc0008785051a 0x17c44e9877c851b 0x92418187d90c2e) (w 0xae41718399013e 0xeac12485b686d7 0xcd447d89ed003a 0x185c08483eb0676)) (q (w 0x173c2e885e1108a 0x2ac41c4c0b70572 0x1af41b5871b083a 0x1e1414681550efe) (w 0xd4a146c0af0002 0x124c3c54353846e 0xa341c9c73906d7 0x9243bd428d8002))) (q (q (w 0x1a42a184e0875b 0xf5432186410c46 0xe7c1d184648867 0xe8e2828956873f) (w 0x1f32219c3790865 0x41a225c5770aa6 0x14a22ac33b10c6 0x2b44ef40538036)) (q (w 0x27741a4843288cb 0x278c2c480e907d6 0x111c45984650693 0x22423280e88867) (w 0x19a40a384470866 0x186c35288450ba2 0xce430986150c2e 0x17441a4443382aa)))))) (q (q (q (q (q (w 0x185430b86a5108a 0x120e22388b30c26 0x125e23281551406 0x1386336861d1405) (w 0x21141d14497892e 0x51c3d086650a87 0x21c2e045838862 0x11942c18497011a)) (q (w 0x18ca219c1550866 0xa7c0d281a30506 0x1cc224bc8a9054a 0xa451c45a5818e) (w 0x125c454889513e2 0x1706064802c892f 0x15442a784290879 0x1d4445184cd0af6))) (q (q (w 0x3a22e9c7170e6e 0x186c2e8866912b6 0x32431e46438c2e 0x1c5c39b8059018e) (w 0x1ace06480168c9b 0xd1a225c4110895 0xd1e39080c70192 0x1db235dc9df0519)) (q (w 0x1d743b784e30916 0xf844fe47218b0e 0x27f42bd43e18af2 0x10b439083e10aa2) (w 0x1a942e889e30b0e 0x42c50186130c2e 0x5542b0802502be 0x1aec24b85470576)))) (q (q (q (w 0x106420e84110896 0x42e057828d0866 0x5544d6824d122d 0x112e06386b287c3) (w 0x1f8424bc4930edd 0xf842e987650a4a 0x107408589df015a 0x42e057828d0866)) (q (w 0x844014816906ad 0x277c0518433912a 0x1ace1638ad30ba7 0xc0c04f827f0aa6) (w 0xa3408586bb85fa 0x1d4447b87168217 0x5542c184828e43 0x4a241c61b0cd2))) (q (q (w 0xd5c26084d101fa 0x84401481670366 0x9fc2a98895055a 0x1044071857901a6) (w 0xce430b84830ba2 0x7ec0aa87210492 0x5a07ec0ad0aa6 0x6ce45484930b4a)) (q (w 0x6cc39083e101f9 0x2b42a988950052 0x17341f640fd93be 0x147413d81eb068e) (w 0xafc16081670a12 0x38c06982c5055a 0x9f44ef8895015a 0x19a42c4805d1166))))) (q (q (q (q (w 0x183435288450ba2 0x184c30a86170c36 0x3f404f8547066a 0x190c24140fd82aa) (w 0x2dc20e827b93d6 0x42c35d815501fa 0x5207ec0af051a 0x153c31e8071023a)) (q (w 0x1c843a880c70aa2 0x225401481b30e2e 0x2baa085c2b913be 0x72208ec48d009e) (w 0x10b4008811d078e 0xab417e82391106 0x40c06580a11102 0x277c44a80290216))) (q (q (w 0xa3407e82b904fa 0x55413d40fd815e 0x47620e80b70217 0x6ce055823915dd) (w 0x92452680490e49 0x9ee4ed82f50e2e 0x9ec162c4930e61 0x185c2f885d105ea)) (q (w 0xb7404f8303066a 0xb1438b427b82aa 0xbd413d82b9058b 0x2dc181810a868f) (w 0x125c39b410b883a 0x14c448f8930878f 0x1d3c3a1874d0983 0x2dc3a8848b091e)))) (q (q (q (w 0x6940cd801689a3 0x124426088288a13 0x124c24687ef105e 0x2dc08582b909a2) (w 0x3f416e809f068e 0xb3207ec28d015e 0x275c1d142cd86de 0x22a450a829e8983)) (q (w 0xb343b444d184fa 0xf62166c72b05ea 0x9420880710a9e 0x21142b08919027e) (w 0x92428b87d90c2a 0x14c406980ad0e96 0x5b40d082ad103a 0x277c44a8a1502ce))) (q (q (w 0x9639582f504fa 0xb32038c0490fd1 0x3f414680af004a 0x297421982c6804b) (w 0x27c13e89df0aa6 0xb3617a82fd0606 0xf664548ad10bf1 0xf643a582b90049)) (q (w 0x2bc39582f5059a 0x2082012c0fd051a 0xab411c81c90916 0xa406580a11102) (w 0xbcc469836f13be 0x21ea166c27d0ed2 0x92419886170ba2 0x2dc0a48103059a))))))) (q (q (q (q (q (q (w 0x8dc43342cd8e96 0x8de4ce83b70762 0x9f42a982dd0d65 0x10ce17e8303013e) (w 0xb3428bc4931041 0x15e628b874a859b 0x9421982cd0572 0x96057828d01fa)) (q (w 0x25e2057c53b10c1 0x3f629684b5073e 0xa361af88510ac5 0x3f444883d5095e) (w 0x106c29d88b3088e 0x3f62d386470a5a 0x39a166c0c90d19 0x218437c41918322))) (q (q (w 0x1e1a1cfc78d0a76 0x16bc0c84563891e 0x106c0aa85bf0d46 0x34c39c878d0a5a) (w 0x27c14282fd0556 0xe7c1b586f90606 0xe7e15c83928323 0x1c320c8c6f90322)) (q (w 0x6740d086f7126e 0x9f414e89df13d2 0x216c30a87d88b07 0x1c4c17885bf0dee) (w 0x21942c186f28b13 0x219437985890a5a 0x14b420d80010322 0x27a22c1c0250e26)))) (q (q (q (w 0xb6c4ef889502ce 0x1bdc16c81728b13 0x1bcc0a7833b0492 0x1a8c06c861d0b12) (w 0x9f444082a90b7e 0x160c17e8303013e 0x1c4c37a841b0a5a 0x5ce00080250322)) (q (w 0x1a940aa83e10691 0x174430a88450c26 0x2ec10e43498c2e 0x160e2988674843b) (w 0x137c06f88af07c9 0x1234027870f15d6 0x2134216822504fa 0x25dc2c281570666))) (q (q (w 0x187432786690e06 0x1a8c34e86a10d4a 0x5cc38285670d2e 0x940c880af0d5a) (w 0x14b42be832d0002 0x270a06fc41b0a76 0x16fa0abc56710ba 0x106c296866510b6)) (q (w 0xb407e86488667 0xc1417e82ab0142 0xa40aa89d9060e 0xa740ce81ab053e) (w 0xc0c04f827f05b2 0xb41a68950805b 0x14ec16c829f015a 0xc0c04f827f0836))))) (q (q (q (q (w 0x39c51685ce805b 0xaac06987610092 0x106c29d852d005a 0xc0c04f827f05fa) (w 0x36431e402d82aa 0xa7c014819d0556 0x9fc16c8a59053a 0xbf401683c707cb)) (q (w 0x81a016c303013e 0x11c02984b303d2 0x2ec3ca804b07a2 0x35c49c80e7016e) (w 0x246c2dd85b10b92 0x278c50988990492 0x16bc2f4864f1386 0x159c351869d0c3a))) (q (q (w 0xc1429d852d005a 0x55422389d9060e 0x55a016c8970836 0xccc223802d011a) (w 0x4012819102aa 0x37c20d853b0a5a 0x5ca016c57d065a 0x15f4196802d15c6)) (q (w 0x1d0c24987ee805b 0x37e16d82c4808f 0x38405680b7053e 0x111c0abc04701ba) (w 0x1a842d7864f0cd2 0x159c06986a30d3a 0xbf418182ab013e 0x55420d853b0a5a)))) (q (q (q (w 0x7ba0b9c2b904fa 0x9e455e41e98062 0x20a20f7c6b50e82 0x124c0d386e701fa) (w 0x2ec04f82a103de 0x3840ab80ad016e 0x11c06e83d103d2 0x22642238225011a)) (q (w 0x19a42c283371426 0x1a9430e85af0c9e 0x1a8c34e86a10c1a 0x10bc0b985670d2e) (w 0x25fc13e83c30862 0x940c882b902aa 0x14b42be832d0002 0xb6016841b0a76))) (q (q (w 0x3f616c81ab0539 0x21541f181b31101 0x6bc0d0839501b2 0x55e13e8add0542) (w 0x1bfc356802703b9 0x272c29d87030e0a 0x124c41a402d805a 0x1c4c15c81a78ea6)) (q (w 0x1dc407e882a8367 0x74c2e782490b06 0x5543f8804901ce 0xaa40db82ab01a6) (w 0xc0c3d1827f05fa 0xb6c419829c83a7 0x10740e941ef84fe 0x9fc15481ef0e66)))))) (q (q (q (q (q (w 0x74e17e83030f46 0x160c05685cf124d 0x3f416c882b053e 0x21bc1a443c784fe) (w 0x924399879305b6 0x1fc41e38771023a 0x5544598147088e 0xb438981b303a6)) (q (w 0x4012819104fe 0x74c270857d065a 0x64401687130366 0x15f41968001004a) (w 0x92410a89188693 0x2b434681990ee2 0x7b414e829f0052 0x107439982db03de))) (q (q (w 0x74c0aa827f0692 0x64401687130366 0x15f419680250002 0xa40ce83948333) (w 0xbc414e829f03da 0x17442f88a4c842b 0xd263ec82490c2e 0x1b14346439582aa)) (q (w 0xbc410a81ed0502 0x1fc402483950ee2 0x42c39981d30dda 0x6440d98199013e) (w 0x9401687130002 0x1a320ccc57d065a 0xa7c0f68029033a 0x29320e9c2f1053a)))) (q (q (q (w 0x185c2e885f10dbe 0x1f4026868c842b 0x3640288241079e 0x42419d84471346) (w 0x17442f086170cce 0x1ccc05b89390b9e 0x15b406981ef02be 0xbf40e182ab0552)) (q (w 0x6cc38981550dda 0x6643a980010322 0xb42be832d004a 0x70e16d8aa0809b) (w 0x1ccc08e841d0099 0x6440d987130386 0xb40cc87530002 0x1362be832d004a))) (q (q (w 0xf44271848d1061 0x1f6c375844715d2 0x55430d86690b0e 0x151c50186130d4a) (w 0x172c543411d8606 0x137c27185a1008a 0x1f6c375848d1062 0x16142c381551012)) (q (w 0x22cc3f8811d0832 0x1a942e8866900ba 0x280c30986170c36 0x13404f85470606) (w 0x1d4c0d9871302aa 0xcb4012802d0332 0x40c8827d0afa 0xb62be832d004a))))) (q (q (q (q (w 0x7fc1658305066d 0x1d7c07a81090bba 0x1bdc37983dd029e 0x2b416c82db12b2) (w 0xaec13f82a1053a 0x187438286ad02f2 0x1a7432786a30bce 0x16fc3508669028e)) (q (w 0x1392022c41b0a5a 0x23f427182290936 0x25641f5851d06b6 0x2ba434e864f0c1a) (w 0x161421786a10cd2 0x1a5c352853b0606 0x13620d852d0b7e 0xafc1148163012d))) (q (q (w 0x7c150827111fa 0xc0c2c2804d015a 0x51c2178045013e 0x19a43818ae912fe) (w 0x1a5c350860d0d4a 0x1ab437f87050b7e 0x14ec296802d02f2 0x374070401f8836)) (q (w 0x89404681e9008e 0x193c19b84470b0a 0x173c33286a907ba 0x230c4a8869d0c2a) (w 0x5cc51a80ad0b7e 0xae44bf83c30862 0xb40bc801f02aa 0x7e20d853b0a5a)))) (q (q (q (w 0x27c181804d12ed 0x28d40568619008a 0x193c334870315d2 0x1a5c34e86a10d4a) (w 0x5e435686ff0b7e 0x11620d852d005a 0x270c49c808d03d1 0x254430a85cf07ba)) (q (w 0x276422380ad1186 0x27c13f83330542 0x14ec1818305060e 0x11443081550836) (w 0x14ec0168179003e 0x7440f480e6803f 0x193c4f689c31132 0x1a8c34e861d0b5e))) (q (q (w 0x55420d852d0b7e 0x1360a985ba808b 0x11204bc39f0df1 0x11618383050efe) (w 0x222434b85810cf5 0x106c29d852d0b7e 0x55424887870892 0x1ce40e28789036e)) (q (w 0xb437c8097008a 0x1dd414282fd0552 0xcb4000801f0606 0x11404b80ae808b) (w 0x7c19680010df2 0xb6c5488712803f 0x9fc0bc829d05ba 0x2be181809f008b)))))))) (q (q (q (q (q (q (q (w 0xb206ec27f116d 0xb2057c01f015e 0x772022c01f008a 0x9f446986f70312) (w 0x5e415c8713023b 0x4720a3c01f005a 0x7c389802d02f2 0x28ec088815e823b)) (q (w 0x280c1f084830822 0xcb444a8a35015a 0x2bc00f802d02f2 0x54e1668732829f) (w 0x1140a3814f0239 0x138a0a3c9cb023b 0x99c35583d307a2 0x1d0c3a6814f921a))) (q (q (w 0x1d44245848f0e9e 0x9f404f85470e7e 0x58e1a38883083a 0x20bc248814f1051) (w 0x124c24687ef0fae 0x151c20e827d02c6 0x22541a38883013e 0x1ad424986e6829f)) (q (w 0x5e40a381b3029e 0x114057801f005a 0x174449c4147823a 0x280c45f861701a6) (w 0x2b2c51a80ad02a6 0x53e08587530e66 0x272c0a7810b04f5 0x11404f811d028e)))) (q (q (q (w 0xb40bc801f015e 0x1160168179112a 0x1d5c057c8a30f15 0x42e18187750aa6) (w 0x1e1c08ec48f0f15 0x7a2085c10b0312 0x26b4071809b8136 0x10741c4824908aa)) (q (w 0xb8438d8757016e 0x1dfc35e810b05c6 0x1dd4183830502aa 0x25c37c83930606) (w 0x262c1f084828217 0x51e08180b7083a 0x42c0a381f70e35 0x1e3437c8097005a))) (q (q (w 0x1141968001003e 0xb04114804c829f 0x2c43ca859d0b8e 0x134493877c809b) (w 0x19a42c2805d1166 0x151c30686a50ba2 0x27c30986170c36 0xb8c0c3817b1406)) (q (w 0x51c38d814f0732 0x5543bf87790d7a 0x1e3408580970df2 0x40168045003e) (w 0x40228393065a 0x59c347401f865a 0x277c15480290142 0x222a016c8951102))))) (q (q (q (q (w 0xb2022c2490846 0xc0c3cd827f05fa 0xcb4000801f0f0a 0x14b429d8044809b) (w 0x208c3b4872b1376 0x13416e82d905b6 0x43c283030f36 0xcb400f870b0572)) (q (w 0x13650a89de808b 0x46c02ec55f1039 0x232c3c2410b8492 0x7c3b4832d0002) (w 0x40c0008785009a 0x1c2c15c80450186 0x15f419680251046 0x94411810b003e))) (q (q (w 0x7c022870b0572 0x1e14230857d065a 0x9600f832d0002 0xbcc17880c31045) (w 0x1340858768809b 0x1c2c15c8045004a 0xcb4000801f0f0a 0x174451f87e88187)) (q (w 0x1cac4dd83310c2e 0x924061882305ea 0x114012804d0ed2 0x1c2c00087850572) (w 0x7c2bc801f065a 0x6a40ce863c803f 0x69431940258e6e 0x9601281a30336)))) (q (q (q (w 0x11637d82d90ded 0x30e1ff83dd01e9 0x42e39d82db0e2d 0x24d4052802906a9) (w 0x159a08dc87f01ba 0xdc423b4147882e 0x6840d78016829f 0x5ce296887682c7)) (q (w 0xd7c0bdc4231456 0x61e29688290e62 0x119a0bdc52d02f5 0x64646484b70312) (w 0x21020bdc53b02f5 0x21740b9419981de 0x69601480168337 0x225445289df03da))) (q (q (w 0x10e0a480428367 0x4a0e1c5d501c5 0x259a07cc0f90ab6 0x28fa0e2c7370c9a) (w 0x7760a484230712 0x76e2e885f103b5 0x54e39980c702a5 0x52405b81c302e5)) (q (w 0x76e0ed86168387 0x28fc06ac60501a9 0x7de13e88a683df 0x7fe009800b0641) (w 0x1f0a112c4a106e9 0x112c51a4267899a 0xa8628a84c084f7 0xb060a480b701c5)))))) (q (q (q (q (q (w 0x1f20a6c14d0675 0x236a166c03901b6 0x154c0eb430585ba 0xc8615a802a83af) (w 0x3e2199c54d0aed 0xbdc4d040f985be 0xb613e802c866f 0x1132117c533045d)) (q (w 0xacc4794347869e 0x14e0408052869f 0x93a1aac5311155 0x9f42e9424f93b2) (w 0xa8628282a086b7 0x14a07ec27f01f9 0x15343534053805e 0x1ee122807a86e3))) (q (q (w 0x91617182e10e31 0xe26005801506ad 0xe4e2be832d0865 0xe5615c82b50e71) (w 0x26a1cccab10e71 0x122c380409b8246 0x1c2400f857d0e22 0xf1e3ff870e873f)) (q (w 0x5321f0c2f31145 0x7c40b414d849a 0x27c06a80e887c7 0x225451a82d9015a) (w 0x1dba06ac39f0292 0x143c51e818704de 0x20d43f7850b0a1a 0x205c00f88290ea2)))) (q (q (q (w 0x220406c867e830f 0x35417e81a9033a 0x124529872910ca 0xae440988190a56) (w 0x3561cf87e70e92 0xae429584b71221 0x9bc06a876684df 0x1d24408853b01ab)) (q (w 0x7c3c188191026 0x1d8c01343ff873e 0x6443b4875d0d72 0x646285850306be) (w 0x6443b0826f0fd1 0x286c4ef41918a16 0xfbc1f480ad0836 0x132137c50f0a06))) (q (q (w 0x189418388950eb2 0xdcc01a8179095e 0x1e0422f834b0782 0x1a74123824d06fa) (w 0x193c4e285b9108e 0x5ec13786550ca2 0x142c281804906be 0xae429b850f0a1a)) (q (w 0x202c3f4403583f6 0xd615c8191006a 0xae401a880b1039 0xd7c20d8722806b) (w 0xd43a687430e96 0xd61cf850f0a06 0x14dc01a848b1061 0x1d2406a8810806b))))) (q (q (q (q (w 0xe7c01a88191026 0x2c43ce40358a16 0x8743c0845f1166 0x16bc42386671576) (w 0x1954328864f07a2 0x106c0aa87971466 0x1ce43c2804906be 0x1dfc3c3878d0efa)) (q (w 0xe543c186bd0ef2 0x140c286850f006a 0xd61cf818707fe 0x13601a849307c5) (w 0x106c391835f008d 0x143c28181cb0a2e 0x122c41a404795ce 0x11e29b80471062))) (q (q (w 0x14dc023848d1029 0x29ca01ac035009a 0x2023c35d096a 0xd601a80b9065a) (w 0x280a026c249109d 0x106c44440d58c2a 0x14b415c832f0e96 0x61e16d872a82f7)) (q (w 0x1e143a581dd005a 0x202c36d87f90fd2 0x15fc0bd82fd003e 0x25920bdc53b003e) (w 0x3f406987670492 0x12444081550572 0x1f9c3c188110e92 0x11920bdc2fd02f6)))) (q (q (q (w 0x106c56b89510216 0x64615c83950e96 0x7b444a88a51201 0x21843c2872b05b6) (w 0xaec29d81910086 0x1d9a021c01f0a1e 0x55415c80fd0692 0x1e0c40887490092)) (q (w 0x10e0bd80430fce 0xe540ab83cb0e95 0x157a07ec32d0572 0x14ec2be80fd10c2) (w 0x55a07ec01f0a1e 0x185c2e88abb015a 0x1d240aa82b9066a 0x3f43f387831022))) (q (q (w 0xcb4021809f0606 0x124401a839f0afa 0x2e40004043806a 0x10e196804301fb) (w 0x15f43fd801f1031 0xd602180350912 0x18fa021c1890099 0x25a0bdc4b90966)) (q (w 0x10a04bc2b50726 0x64639c87870092 0xa420eec78502aa 0xc14057421d928a) (w 0x3f42a981dd0eae 0xe4c04b80af865a 0x2e400f87e6812f 0xe4c04b81dd8efa))))))) (q (q (q (q (q (q (w 0x9362498816812f 0xe4c19680fd06d5 0x43c14097812e 0xc1600f832d04df) (w 0x14dc3c484870f15 0xe4c182c3050172 0xd4181809f012e 0x2d410e4097873e)) (q (w 0x92449d877a8607 0xcbe17989b0860f 0xce21a4c2490ed9 0x21220edc2b903b6) (w 0x20a44cb81550a66 0xce61ca878b1042 0x23621a5c9810e35 0x6344e6836b831a))) (q (q (w 0x6460c8834a86e7 0x249a1bec25b0f15 0x277c3ee80ad0b5e 0x7c1af850d0a1e) (w 0x208440b81550572 0x9fc1c9c7ef1052 0xe4a1bec37d05ba 0x7bc13e873105ea)) (q (w 0xce415c87ef102e 0xe7c01a837d013e 0xdf6245881e8673 0x76e245834903b5) (w 0x228c29b837d02aa 0xd26024855305ba 0x20443b38155060d 0xe4e02482b91026)))) (q (q (q (w 0x228c1c98349003d 0x1fb21a4c55305ba 0x1f9c00f85370916 0xdbc51489de8727) (w 0x122c39781db05ea 0x7bc29b837d02aa 0x76e02482b9003e 0x10e17980430ecd)) (q (w 0x185c2e884651575 0x1664214872913d6 0xcbc45184050a9e 0x55402183070ece) (w 0xae40ed88131022 0xd2404f83930092 0x25c01a839f0726 0x2a543c240438672))) (q (q (w 0x2ba04bc81d1022 0x642057c1dd0572 0x64615c81ef0a3e 0x6443c180b904dd) (w 0x25c0aa80af013e 0xd41cf832d03ba 0x122c3a740438086 0x1d2400f87510a6e)) (q (w 0x46a021c043015f 0x20bc452821108a6 0x15f4196801f0a6e 0x6ca08dc81705ba) (w 0xae40f7873105ea 0x1fbc08d809f102e 0x123c1cf80350086 0x2bc02183050086))))) (q (q (q (q (w 0x14dc246882e806b 0xd42498817003e 0xd60248306803f 0x10e16d82d90e31) (w 0x1a22057c0110301 0xa4208dc00d000a 0x153c3f241818182 0x2b1402f80f88323)) (q (w 0x3e62a8801280bf 0x6ce13c81e711f9 0x51a0edc34708c5 0x7120a3c52d0a7e) (w 0x1c5c3aa828b004a 0xea42d040258086 0x15a44c38a130a7a 0x51c422852d0ace))) (q (q (w 0x10c4ef41c590b6 0x21020f7c0ad03bb 0x5960a388f502ca 0x846349860513d9) (w 0x22a451c8ad10e31 0x1702137c04314b2 0x1ae43588059018e 0xaec10889df061a)) (q (w 0x9bc01281ef0086 0x1f12108c01f05fa 0x225213cc8c30cca 0x77402187691482) (w 0x7bc108812b04f2 0xa40b3861083df 0x220444a82a90142 0x940ee80ad124e)))) (q (q (q (w 0xcec30b85d104de 0xbf400f81ef0446 0x920eec04304fe 0x7c0ee82b904de) (w 0x14542f9402585fa 0xebc2db41c38386 0x3a408480870036 0xe8c32a85af0bce)) (q (w 0x108c05b81730ad2 0x16da0eec1c30062 0xfac043801b0756 0x179c32780e90212) (w 0x774351869d0b5e 0x70c0188423016e 0x216c1d181728037 0x77619d8615108a))) (q (q (w 0x6e21180b70036 0x3ac29c88f10ed1 0x178442d810702e6 0x6c01240eb8846) (w 0x2dc46180ea8037 0x6c111833a81d7 0xbf401280eb0c2a 0x1dcc09d87368037)) (q (w 0x6c15c83e5004b 0x1cd200dc2fd003e 0x1cfa075c55912d6 0x124c35a41738926) (w 0x2a34511817300f6 0x209203dc2490496 0x12e42b441738ab2 0x1ee296814700f6)))))) (q (q (q (q (q (w 0x37c17e841b0059 0x37c17e802c83df 0x278c36a87c48423 0x1a8c35085af0cd2) (w 0x7f4019816484df 0x12c273837708ee 0x188c2d985ed0d0a 0x261c0738a1302f6)) (q (w 0x2ec42c85af108a 0x198c33686650162 0x4a4095889704f2 0x144c25c820100c6) (w 0x1ebc2b3856900f6 0x8441378147151a 0xaec296801f03de 0x6c12482230496))) (q (q (w 0x12e06f802c8067 0x1f140e2812b14a9 0x7c02580638836 0x51c30d866905fa) (w 0xcc19d861510b6 0x2b40bc81f68097 0x17c40c389df112a 0x12c019833b0c2e)) (q (w 0x186c334801f00c6 0xcec30a885b028e 0x49418640338066 0x2dc35185e7020e) (w 0x70a025c2230846 0x1b6c025807b0252 0xcc21182bb003e 0x77400d82230496)))) (q (q (q (w 0x12e0198423016e 0xcec12582230619 0x70c30a812b0062 0x7c02588c304f2) (w 0xcc05b801b0576 0x15b4064838c8067 0x1bc439a8057018e 0x156c2ae80eb0eaa)) (q (w 0x4ec39a404b8ab2 0x18e15d82db0216 0x296c1cb80291129 0x22e415480a302de) (w 0x12c03182c9058e 0x296a025c27f054e 0x10342c94063894e 0xb3c09980a701fe))) (q (q (w 0xe44154859100c6 0x177203dc27f104a 0xbf403d40a78c5e 0x12c0b9810303f6) (w 0x6c0fd80330572 0x196203dc01f05fa 0x193c24e843513ba 0x14541a6851907b6)) (q (w 0x15a4329869d0d3e 0x5ea06fc423016e 0x18644c980c30bbe 0x179c327875f12b2) (w 0x30e29686a30d3a 0x12cc061814714fd 0x2dc00f80df0972 0x230c332844704f2))))) (q (q (q (q (w 0x1f7a061c423016e 0x89c061873f0276 0xbc044830d0456 0x111c15580d301c2) (w 0x9e42e786650256 0x2dc211807b1186 0x7ec01982b90096 0xaec17e801f0036)) (q (w 0x18c2c8401b84fe 0xb24163835b0552 0x7ec13f82fd030e 0xa40b38644805f) (w 0xb6c0f68895053e 0x9fc2ac87350552 0x7c19682fd005e 0xbe00d81550292))) (q (q (w 0xbf401780430059 0x6e00d81550292 0x258a017c0370129 0x103444940338192) (w 0x12e0658a348087 0x1ff40b481af06ad 0x15a405684b70546 0x106c36983c304f2)) (q (w 0x5544ec866510b6 0x18dc019835680f7 0x2974163807b1422 0x194030827f05b6) (w 0xe1c1c2838300ce 0x7c40685590da6 0x2dc13c40618ff2 0x1fe40aa80610e4e)))) (q (q (q (w 0x6e17e801b0786 0x70a030c2651101 0x1963a887310276 0x20b2033c2fd00c1) (w 0x287c056835f02ae 0x169c33084350c32 0x158419687f315d2 0x106c40686ef0a5a)) (q (w 0x1a843278669104a 0x106c2b388890d3a 0x1ee296882502aa 0x19c00f809f0a82) (w 0x6c04f82ff0602 0x16e02d80948187 0x124c032850904f5 0x34c2b680d90396))) (q (q (w 0x30c17e85250556 0x1d3c486874280cb 0x159c245874d0d3a 0x1d2c3a8841b091e) (w 0x44402d40958a5a 0xdc44a8a350196 0x59c00a83d709fa 0x72416684f30012)) (q (w 0xfe42ca823b0902 0xaa401bc88101b2 0x15542ab852505fa 0x1ea02dc0650186) (w 0x1e9417f8301003e 0x6c061853900b6 0x4ec1ca401b803e 0x19609080f680b7))))))))) (q (q (q (q (q (q (q (q (w 0x1ce407381cf08f1 0x144c18684930252 0x270c44487af0446 0x1af43bf852d003e) (w 0x216420d81550036 0x19b42d7861d0cc6 0x1e1444b866510b6 0x1fc26e8593085a)) (q (w 0xbf42c884eb0f12 0x1504444407b8036 0x164c12a842d00f6 0x55435f852d05fa) (w 0x94c00d87850836 0x1ee00d805b0036 0x1d2c24780970fd1 0x94c06fc4930187))) (q (q (w 0x1ec070c321056a 0xde41ea407b8036 0x19040738435143e 0xb2c03481e90cba) (w 0x55400f833b011a 0x19a444c844700b6 0x1a8430e85af0c9e 0x22242b386a30d3a)) (q (w 0x106c17f8301073a 0x1e143ba868302aa 0x14e4296877f0d7a 0x1ec2ac85550aae) (w 0x1ee00d80e10036 0x7c3c783211049 0x1e8a00dc07b0036 0x16ea03dc54d0ab2)))) (q (q (q (w 0x1a542b1408d849e 0x107408340e18e36 0x6c033878c81d7 0xaa4249803681ef) (w 0x6c17e883504fa 0x1e3407b85550aae 0x16b403040378036 0x4c1c440f7803e)) (q (w 0x3de17e80f68217 0x1df439c842901c1 0x1a0c265849311a2 0x164c2c8843709d2) (w 0x7c2d687850f16 0xde01b80f705fa 0x9da070c39b0215 0x127c07040f785ba))) (q (q (w 0x267c085c9210aea 0x2342088c5910aee 0x1d4a090c4cb0852 0x16b403341258276) (w 0x6c01b82b9024a 0xde01b805b003e 0xfc4304891d04e9 0x19e05e82b505fa)) (q (w 0x1d4a094c2fd1525 0x247441a8493131e 0x2f413888d70c12 0x4a400d8037056a) (w 0x19a094c01b11d2 0xdc094807b0a4a 0x6c41181550036 0x1ee0c2860280cf))))) (q (q (q (q (w 0x61440e84910e95 0x34c1c841298326 0xb8c39582c10257 0x4a44878609123a) (w 0xa140888037056a 0xbf4033801f0b5a 0xa1408882e10ed2 0x7c17e80670b5a)) (q (w 0x1b6400889088253 0x34c2fb80630392 0x104443c85cf0792 0x13a407084cb0ae6) (w 0xad4467849309de 0xb8417185d9017a 0x10e421b82850222 0x18e00f85ad0b26))) (q (q (w 0x173c095c12b0791 0xad4398841d10f2 0xa1408882e3017a 0x4a4031801f0b5a) (w 0x18e17e803700ce 0x1c624980710e95 0x10a4029820911a1 0x2082094c103073a)) (q (w 0x2f415a80e900e2 0x27c1f88609123a 0x21c0f5808c80e3 0x26a40c98129040e) (w 0x20144688053095a 0xbe408181210852 0xbfc147832d03f6 0x7a2029c39d0602)))) (q (q (q (w 0x2cc22083bf0112 0x14e02988428113 0x124c335822f0c79 0x4c00a84d9119e) (w 0x26a44b880530016 0x27c139842d086e 0xbf42ec849f095a 0x10742bb88d113a2)) (q (w 0x273c4a980890822 0xad40388a690792 0x16b42c9842d017a 0xbfc00f82fd00ce) (w 0x21ac48e82730602 0x181c2fe86090cd2 0xdc031809f07e2 0x13a409083bc8017))) (q (q (w 0x164c21b89bb1042 0x5542ec801f0b5a 0x2e17e80670016 0x24842ba826d00ad) (w 0x2b4c16e80f701f6 0x20404d401384fe 0x179c16081070212 0x3a405b81490b5e)) (q (w 0x24a201bc0b70b5e 0x2dc01b86551262 0x15cc17a84110e6a 0x20940aa880d0aea) (w 0x4c3d287f305fe 0x6c41c85ad05fa 0x892009c00b003e 0x11fc0b8801308d2)))))) (q (q (q (q (q (w 0x22041fb82a90a52 0x20e42d682fd04fa 0x4e00f800b0036 0x4c029c2b91279) (w 0x2092009c00b003e 0x22202bc01f0016 0x199417f827311c2 0x35c2e4865b10f2)) (q (w 0x1a6c3d240638166 0x3a403280d300c6 0x104443c85cf0792 0x2f419689490ae6) (w 0x20e42d680130f1e 0x7c17e800b0036 0x18c202bc05702aa 0x20dc031c493098e))) (q (q (w 0x20e4009878f00ae 0x2e005801f0036 0x1d2a009c27d15b9 0x230c06a401b89a2) (w 0x2c4ef80ad0036 0x150443085788037 0x2c00d82db013e 0x271433c401b858a)) (q (w 0x18202bc249117a 0x290a032c559064a 0x207c3f4804900ae 0x27c2a08861103a) (w 0x2c247848b00ca 0x5a4064835680af 0xb1c52e889513be 0x2b742ac832505b6)))) (q (q (q (w 0x2184410406784fa 0x15c033809f0a82 0x15c39840718016 0x69c00dc01b00e2) (w 0x55410a833080af 0x1dc402b82491046 0x6c399827d03a6 0x10b42c9401b8016)) (q (w 0x27c3348325112e 0xcd429c85410c36 0x2c3c2815510c2 0x15c19080de80af) (w 0x4aa038c01b04a6 0x299c30b809f0ba2 0x1e344118155066a 0x6e005801b00e2))) (q (q (w 0x38408584a102ed 0x1c62ba8921084e 0xbd400f85ad0116 0x20a2040c01b04fa) (w 0x2264b889a9097a 0x12418389db06e1 0x1c5c247872d0e4a 0x26ec00d87310926)) (q (w 0x1e1a040c0810016 0x1ce43be848f006a 0x2c3c584930696 0x2043c281550036) (w 0x20620c8364806b 0x2362a4854b0541 0x195c07983a712e5 0xafc0f282cb0bba))))) (q (q (q (q (w 0x9cc29a808d057a 0x3561fe881c811b 0x248c47584250b79 0x186434882bf0a2a) (w 0x124c06a81550792 0x2f4005801f14de 0x180430682730a6a 0xfc4304886b123a)) (q (w 0x124428a81e281bf 0x10943488751057e 0x20840aa83c90c32 0x2f400580df0ede) (w 0x180430682730a6a 0xfc4304886b123a 0x15dc01082f7013e 0x44206fc01f0b5a))) (q (q (w 0x3861718325050a 0x1da40a281510119 0x38c3fc8821113e 0xf6c15f86910792) (w 0x254c20889730746 0x158400580df139e 0x18043068273017a 0xfc4304886b123a)) (q (w 0x16b40708035013e 0xf22046c01b003e 0x14541ed860d0d9e 0x21e44b986010b9e) (w 0x1c7420883f104e6 0x228c26682450ae6 0x124c38b84250e32 0x14d405e801f0b5a)))) (q (q (q (w 0x1cac4dd87310016 0x6e01a801b011a 0x19c04f85410129 0x4ec02d871704fa) (w 0x1c201ac01b0572 0x1c5c13e808b05ea 0x4942d6813b00b6 0x6c15c801f006a)) (q (w 0xd60cd83348037 0x19e04f814100d1 0xcd401a85430c29 0x59c02540358846) (w 0xc9c0e480110012 0x12e13e8881055a 0xde11080370ca9 0x1d4434a84891051))) (q (q (w 0x108c469882280e3 0x2a43b483eb02f2 0x1d2c40e824906be 0xba046c0b70fd2) (w 0x163c1ba84fb0012 0x1442d68a7b04aa 0x107446181090f9e 0x185c1988241011a)) (q (w 0x17442f088450ce2 0xfdc16089ef0b9e 0x123c56e80d307f2 0x524005827d0096) (w 0x40c0af801f016e 0x26249832d0036 0x24aa017c32100ad 0x1fc43a988790b9e))))))) (q (q (q (q (q (q (w 0x14620e80b70f1a 0x1d3422480371261 0x107405b8149091e 0x1ce43a780b90e8a) (w 0xde2e7867d147e 0x26c30485e501d5 0x1f8c0e88247121e 0x21c01b877d0e86)) (q (w 0x5242e782c101d2 0x23b40334037816e 0x1543c387570b6a 0xeac1af8249048e) (w 0x1df439c8083003a 0x4241f586bd0efe 0xdc2f0884510f2 0x7620e80b70292))) (q (q (w 0x185c43c85d10731 0x14400e83310c2a 0x24061841d005e 0x2dc0a4800b0926) (w 0x7641080098036 0xdd42b9838f0855 0xfd445f8a7b044a 0x16b411e843707f2)) (q (w 0x9f408184910f9e 0x2dc0048035003e 0xbe005801b0292 0x24e42e886170669) (w 0x74017804b01a6 0x2dc0a481030016 0x21e43c5402f8036 0x52400583350c2a)))) (q (q (q (w 0xbc00e841d016e 0x1fba004c01b0012 0x122c246882100e2 0x492004c01b0012) (w 0x225401282f312de 0x118c22f81790406 0x1a742f188470212 0x24c41af890d0ca2)) (q (w 0x1d3404f85310892 0x123c03287430e9e 0x1d2c20e827d0916 0x52400f87510276) (w 0x4ec15c801b016e 0x18ea004c00900b6 0x7b4086401b896e 0x1dcc17888950066))) (q (q (w 0x12434a83070e6a 0x2c24787f3105a 0x7c004882502aa 0x9cc534401d84fa) (w 0x1fcc3e180490f4a 0x109441c877300c6 0x1e3c05e85350642 0x2c2498755003a)) (q (w 0x7c004882502aa 0x14c004801f106e 0x1dba004c01f0012 0x2e4fe8843097a) (w 0x7608c808f0229 0x106420983e703b5 0xbe0648a38804b 0xd625b81931379))))) (q (q (q (q (w 0xde31c853f0eb1 0x1d24028c0090499 0x68c51a40538012 0x18e14489a480af) (w 0xbdc19b82510ae9 0x59c0b582a880cb 0x1c613e88d480cf 0x1ed43ad81890e79)) (q (w 0x154c2a881008107 0x15dc2a8826a810f 0x154427f408d8af6 0x161204ac57b0aee) (w 0x26e18482bd0452 0x30e40d80090e29 0x44a540df803e 0x124c55a40018172))) (q (q (w 0x12b4517802281c7 0x181c42387b911a2 0x1ddc1398533151e 0x3a63c887b70f6a) (w 0xa32079c27310e1 0x161a07bc52d096e 0x40618582bf024e 0x14b4422885b111d)) (q (w 0x42e00187b8820f 0x108c1f587ab06be 0x14f453f410d816e 0x51c2b38127074a) (w 0x1a74075810912da 0x43432a864f0bce 0x41c332844710ea 0x2dc29687ad0f4e)))) (q (q (q (w 0x41e38f814b0846 0x12d425780f10331 0x271c2b580eb02fe 0x11241af85410bc6) (w 0x1edc3d58791121a 0x9f4245873d05b2 0x123c3da8493112a 0x32437e871f0296)) (q (w 0x1ee436187ad0f4e 0x106c0148019015a 0x124c545873c8033 0x123c3da80190eee) (w 0x3f43de40198f72 0x1eac25b8a5e81e3 0x124c24787b50106 0x6407ec75b0836))) (q (q (w 0x87200cc0ad0f72 0x1cf43d5818d0092 0x1ec2086c7b90926 0x44c2b940198032) (w 0x432000c0010aea 0x1ee437e80e30296 0x43638f8777015a 0xccc010848b01d1)) (q (w 0x4078826b084e 0x2b43dc810d0206 0x1eec3bb810b08ba 0x11244e340018032) (w 0x122c17987b70106 0x11743dc88950926 0x4064871f0f62 0x2b400c87bb0216)))))) (q (q (q (q (q (w 0xa62000c7b30052 0x1bf200cc5331176 0x2a540114021952a 0x1ee437e87b10eee) (w 0x21ac57d808c8047 0x118c3dd867713c2 0x20e4db808301fa 0x2bc34a84490196)) (q (w 0x124c245873d0f6e 0x2b43dc86fd0046 0x14c422e87b30002 0x1ee400187b106be) (w 0x32c08180828007 0x11240718777015e 0xd7c249848b0f6e 0x123c3da87b10a62))) (q (q (w 0x2b43dc87b30006 0x1ea2000c7ab0002 0x2c401240038176 0x19c442285830152) (w 0x2ad2011c4bb0a62 0x843bb40258276 0x1d6a010c7b10e7a 0x2bc438f89b70bd6)) (q (w 0xd5433b851510d6 0x11241af853108c6 0x1ec420d86fd0f56 0x23624587b88107) (w 0x1ee424780210f69 0x2a613e89b88043 0x19dc4f0886b15e1 0x5e404184630f76)))) (q (q (q (w 0x11240008a3513be 0x1ec41af85310dfa 0x1ed401087b30f56 0x2343db87b9091e) (w 0x63dc84930f56 0x1442010cab31169 0x14ac0e383cd0a36 0x23602483728107)) (q (w 0x17fc30f84e7029d 0xea40dd83690c42 0x118c2588a0b03aa 0x9cc05c8449045e) (w 0x16ac30088590326 0x14cc0798607108e 0x236124808d0012 0x2302058c2ed1145))) (q (q (w 0x3bc3e040bb896e 0x151c15f88fd01da 0x14ac05d88bc81c7 0x3a60a583028177) (w 0x2054078c0090e1d 0x3c607887b681e7 0x123c41385eb0fd9 0x1db42a0841d105e)) (q (w 0xb943cf872f1062 0x3c416882e705d2 0x125207ec81f102a 0x229423a815b0956) (w 0x1cbc51484f500ce 0x9f414f829d0dca 0x77c054410b81fa 0x40c06580a1055a))))) (q (q (q (q (w 0xa7414f80290216 0x2054078827d01fa 0x3f620e894c81e3 0x297a085c257067d) (w 0x153c1d0410d895a 0x12f41d041118aa2 0x46613f86ca8227 0xc0a090c3250b25)) (q (w 0x123c41341258092 0x15d42138112824f 0x3cc56487b68227 0x4ae096869a8253) (w 0x1b9422283130682 0x4a609480f30f6e 0x21cc099c2b70e1d 0x634299895d0b52))) (q (q (w 0x3c43c481e10e9e 0x1db409384b70842 0x4a416b82d31062 0x4a607987b70e5e) (w 0x2bda0a2c2690621 0x5141a241478996 0xc4408541458682 0xb540a2815b099e)) (q (w 0x3cc3db81290217 0x9c3f641298dca 0x49c40087d30dc6 0x1e7c2a081e10e9e) (w 0x15da0a2c8150252 0xbbc0a381110226 0x3cc3db81451062 0x784099874e81e7)))) (q (q (q (w 0x1c3a088c0f10f12 0xa4c304891d14e2 0x3cc39785330222 0x634094879f04e6) (w 0x1e2409381e10e9e 0x3c641787ed01e2 0x3ce2a982d70aed 0xd141a0825f0621)) (q (w 0x44e20d88c68223 0x207a093c2ed0645 0x108c43c40f181e2 0x4ce00a81f88253) (w 0xac4187801f0d0d 0x1b0414285f70de2 0x3c0028039001a 0x1d4039806b0076))) (q (q (w 0x1bc4216897680d7 0x149c17e831b07f6 0x180435282ad055e 0xf401d803913ea) (w 0x1ac00986bf0172 0x3c00680050cfe 0x1adc24986e880e7 0x1afc0398075856e)) (q (w 0x1aba039c6af0026 0x19fc03986870012 0x1bb40078005001a 0x191418d84a480e7) (w 0xbdc4f5865e828b 0x20fc2ba86330c2e 0x14cc1b584ad069e 0x3c437082b3045e)))))))) (q (q (q (q (q (w 0x124c245848f0d6e 0x3403886bf04e6 0x1cc2a68005001e 0xec15782fd00d6) (w 0x3434386e90072 0x191436e8005001e 0x7c0078005001a 0x3c002800d0d0e)) (q (w 0x180435288ac80e3 0x151c05c803d13ea 0xabc17e82ad0a4e 0x3c00680050cfe) (w 0xec00986bf00d6 0x46a01cc6af0072 0x1afc007803900ea 0x3403881450026))) (q (q (w 0x1b22002c00f000a 0x3c2006c27f05a2 0x122c078400f8912 0xe6238804e8027) (w 0x3c201dc47108b5 0x11f4078403d88fe 0x1ae23884f2809f 0x3c2038c4710391)) (q (w 0x13b40784073891a 0x1e238800680eb 0x3c208dc471144d 0x11c41194145919e) (w 0x53e23886d0828f 0x3c20a8c4710381 0x2ae407840d181a2 0x55e238885681e3)))) (q (q (q (w 0x12a057c471015d 0x11c4363404b88e2 0x2a623880a882bf 0x16520b2c47106a5) (w 0x29e20b5c4ef063a 0xc42c5416f816a 0x1f6002807c8063 0x11120b8c0050815)) (q (w 0x1422c4173800a 0x5ee002847282ef 0xe320bfc00508e9 0x142034187800a) (w 0x66e00284848333 0xc7a0d3c0050955 0x1425f41bb800a 0x70e00284ce8383))) (q (q (w 0x13da0e2c00509b5 0x1411841c7800a 0x42e002810a8393 0x4420e7c00509e1) (w 0x70c08b4005800a 0x7c402c81348223 0x24c03e40118022 0x4d61a0822d025a)) (q (w 0x28520e8c30f1592 0x1cac4af829d0502 0x1a3c26b80f883a7 0x25425189250aee) (w 0x201c00c409585da 0x182c57240f985da 0x24cc04a86790ed2 0x15ec2bb84ad0a9e))))) (q (q (q (q (w 0x3cc04f827301f2 0x3e6224835f0a6a 0x153c1db82350265 0x15d410f82170aa2) (w 0x1da4176825912ea 0x12b40bc819303ae 0x1944423815108c6 0x112407c841107d6)) (q (w 0x14d41af80d500e6 0x157c05e881d0f66 0x208c408870b0fd2 0x3e6004870a81ab) (w 0xcd206ac81101aa 0x38a099c3010286 0x59403a40e38366 0xedc4ce83b110ce))) (q (q (w 0x15d40eb85510856 0xba42668261120a 0x2a407840759502 0x9f42948a1507ee) (w 0x40c0e983d913be 0xba42a785750942 0x109c1de80d50f0a 0x442054c8230852)) (q (w 0xb409c8317010e 0xef450a83b902ce 0x14942a8854f110e 0x74c054808b0af6) (w 0x208c174810303da 0x5d2054c0d50f0a 0x3c6174829d10a6 0x3c40ef88551161)))) (q (q (w 0x11b42a780950152 0x15ec2bb8525053a 0x208c06a878505d2 0x1e145368822812b) (w 0x4f41a0411181aa 0x241420089690876 0xba4007846d02be 0x214c03a88208273)) (q (w 0x32c05080a50272 0x44405480950052 0x225441180d50f0a 0x208c06a878505d2) (w 0xeb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572928),(1,12544200348022356516869),(2,869298094726291616),(3,1130495875447152743),(4,5704785945),(5,139104127500332),(6,1148524020402397338),(7,1876070),(8,75565907353110007013286051),(9,1974374),(10,128657491853475),(11,131952268165252),(12,30528992813381748808515604),(13,37782732347153240260419629),(14,8117414155484147122321),(15,1040449),(16,762629099501846999702903791636),(17,69288058043844768866875206703778045958),(18,140200617910325),(19,20771662138204163540983990606809604102),(21,4612122914324245553177),(22,104466222588000),(23,465520165011050176149608300572),(24,2435123356611209478148),(25,6936791021115491459205),(26,107599010154194612338991149),(27,8032775075259130361909189219549250),(28,1630311),(29,1053967672365326439),(30,15235080294),(31,138554639351848),(32,4787228084364564846807963481251985),(33,122606016749714),(34,851279839268012056),(35,37782658452077358883446825),(37,9408654721493872328807),(38,19647110806758505194979336),(39,16040878182),(40,11341930521),(41,4362403865),(43,99517413531796),(44,102815948365981),(45,1148516865388519449),(46,819296),(47,66498963701488990584733843),(48,140204511314101),(49,1556627),(50,1139548156289327188),(51,12752036003),(52,14351918195407746891782),(53,1080995317913337959),(54,8855234388183685071007),(56,783718705347706983),(57,1384550),(58,106114147385440),(60,4612122914324044128281),(61,25692367130161153571029017),(62,11678236816),(64,12544240887016878350356),(65,4612172462716239650852),(67,1139548705038491794),(68,139104127500388),(69,1139548159443640477),(70,20937430271885136277472212436948164633),(74,120959232082016),(75,8412525998325939642393),(76,1891581670873530460),(77,945881095376892777165056524335),(79,1523770),(83,2760987),(84,106113409187936),(87,815243901531218023),(88,1139548160853024941),(89,414377898720796691),(92,974901),(93,37783433332437439970910249),(97,17046683713),(98,139100368904340),(102,12080873621),(103,15301845109),(104,1139539912435318886),(106,8322285621),(107,152834129715218),(110,139100771754148),(111,2080833),(112,1148557009979138205),(113,3501389872573015421419716306270022617006129156),(116,29318517399701586362703880),(117,85837312243812533516058644),(120,626466575771378914814435066012),(121,139102986444987),(123,309521885785499995703800602660),(124,6443147329),(126,12986944723789992402969),(128,945881095376892777165056524319),(131,58034195288656483206037529),(133,132504104689821),(134,71632581468847567792275476),(135,121506639339669),(137,14020088509750865207355),(140,9408708775686597681322),(141,7121258456353485258855),(142,15369404468),(144,140204511576251),(146,180756172652679664135009706009),(147,1139548160450371757),(148,126035128763680277060100116),(149,104466155315359),(153,11806208973589243486237),(154,7121298999747059966103),(157,17114144825),(160,85837127659277656353087508),(162,1148557009375182950),(163,94019519832167),(166,11806208971938969395217),(167,1148555356886335591),(169,9297974253752610160668),(171,75564874335441878607118439),(176,1711437685778710636),(177,1080989816798355602),(181,1148550411030372527),(183,84628386293605060019691542),(184,75564800543957035869487248),(185,132504104607902),(186,1139516820744798354),(187,17114325136),(189,12819243169),(190,139101174456489),(191,12953575568),(192,11363577186163292930077),(195,112710814679172),(197,138554639351908),(200,9335183030162460082276),(203,16173563928),(204,8154447272264659714180),(205,106114751766686),(210,1080954631151067282),(211,132504104698016),(216,579421832369809290518511001762),(218,91269935308932),(221,1148524019999678624),(222,1711436584052023349),(223,13134536697925339783204),(224,106115489964192),(225,106114550341789),(226,140203907358897),(227,139101174309021),(228,140204712665276),(231,106115489964189),(232,869298094726242455),(235,139104060186811),(244,2877899257575767162896),(246,103366241001619),(249,1139548160853369020),(250,9335137972173403299892),(255,128657491853384),(258,140203706269889),(262,139654150996068),(279,32644797613768524131876905),(283,4888645092908910103338716476342445),(287,2535603292888878165250942257766473),(289,15369338924),(294,1384532),(301,1080989258451591193),(302,97318120980524),(305,1085498365838729361),(307,139104395681965),(325,9408695264887715373203),(328,1387139475112755220),(333,693322893679162034484863508488),(358,11678179472),(404,17114079391),(405,11363649243757330931732),(407,1139543211641315501),(409,140204712886460),(414,106115422822557),(424,128657491853509),(426,31133566511757491043901476),(433,982954919263072627079889969158),(437,11363649245406799765545),(439,139100369035427),(445,287234733838021518402490253380),(453,10330856755609555116040),(470,89464237186550213382578184),(477,1017936126030790834),(483,835608),(490,1513254010118275088),(495,1787978535727161362),(496,1139548160852926637),(501,1531274456545656852),(505,3416373),(519,1139548159376588957),(541,139652943790238),(542,1053962173263708200),(543,193520556802127),(545,37783433390982036237852701),(549,1080963427244155029),(555,97867340628112),(565,1031439776006709404),(573,108210888664126757219663910),(587,11544109100),(643,170157966931520221232220264438032161382406),(674,11806353092075854307345),(700,786472),(715,38388006913677255932002349),(716,128657491853396),(717,14499438098204019703812),(719,14647012050793696116740),(721,14610172612439680614406),(723,15089787958356128956422),(725,3481897),(727,3547417),(733,14462598659850004201478),(735,1711437685778710620),(737,3449161),(738,10940022933),(747,1031430429688086701),(749,126033911278571412229750804),(754,3514653),(755,3547421),(757,37783433323425292444311597),(765,17114341564),(773,3547445),(774,3383611),(775,103366643851428),(776,89070240825416),(782,3547457),(787,3285319),(788,12544348973407935168532),(793,774708206148550700),(799,15053020595190753755202),(807,3449173),(820,3514721),(824,3416421),(825,3449189),(831,89070240825428),(832,292187098531859823111512309828),(835,864780198695960640),(836,89070240825368),(837,124826092412252981700476978),(838,1134996176338190460),(839,89070240825440),(844,1589839396126752860),(850,3383679),(899,140203706007711),(912,9335178504569243369500),(931,126941823295057424194216021),(957,89464237146013418689732616),(994,12987070831177568526368),(996,6778560536),(999,1134975281522778137),(1000,139105066909720),(1008,1139510223473844393),(1010,1053967671761666148),(1019,1139539363417530392),(1025,1139548160047718573),(1053,102762421346442267177951261),(1054,1711436585663037499),(1055,3449141),(1056,2150158270771006118228631549427716),(1058,3416405),(1059,3481957),(1065,1026915284316102803),(1068,3383655),(1069,3416445),(1071,76776124651994073097543806),(1075,584378427639960483573290868876),(1077,3514709),(1078,16174022696),(1086,131404391661743),(1088,12752167062),(1090,958536),(1091,1139516820744978580),(1092,37783433390982036238073888),(1094,140204713017532),(1098,12617949348),(1100,12544308438262509412371),(1104,114852565098911132447055901),(1105,1139548160852983981),(1106,125906699329699),(1108,103366241099939),(1113,12987079838376621940768),(1116,103366643851412),(1118,13134644787066249257001),(1122,1139543209426526292),(1124,1711437685778587693),(1125,103366241132707),(1128,140204713017564),(1129,1139510223473844388),(1131,11363577186163293044761),(1134,15302295669),(1135,16912392245),(1137,12953542806),(1138,3136320309993406652420),(1139,90720179495058),(1148,1139548160047677605),(1151,11363716799401210322980),(1153,1139548159443738805),(1155,106115422920868),(1157,131403183644834),(1158,1042400223539132569968949502025),(1159,11363577186163292930073),(1162,93091568020694714965925929),(1166,3514649),(1168,139104999809212),(1170,1139540462862344365),(1171,84627500849882925092773908),(1174,139105067114622),(1175,12544240884268099248148),(1176,102762421346442267177754644),(1177,13134568225872584286281),(1178,139100771754132),(1183,693275741587213894793495289881),(1184,138001327235236),(1185,102762974748764479068282905),(1189,16980598910),(1190,12986944727638283100185),(1192,4612235508165166907412),(1194,16173924392),(1200,1053962173263904832),(1203,842272647731773588),(1206,14020097521899197440029),(1207,14020088509750864994333),(1210,1139516821348917417),(1213,11363716799401008857108),(1218,1080989263283986477),(1220,11806208973589243617321),(1227,1080989266975457317),(1228,1026913077574279192),(1235,140200685994144),(1236,1139541013557887076),(1237,9335178533707644641304),(1241,1139543211641413805),(1242,1875992),(1246,13134604257418516668452),(1248,815249400096120988),(1263,12617949332),(1271,140203907703006),(1273,13134604257418381959203),(1276,131957100593356),(1277,1139541013557977306),(1284,140200686035110),(1287,76473450412166856345714728),(1291,869298635421351964),(1292,140200686010518),(1298,815240603533221972),(1306,12148048020),(1307,6678451024144154902600),(1310,4612235513113841344553),(1315,99517413490845),(1316,106115020071060),(1317,1085473625216491680),(1321,99517413433428),(1323,103366241132713),(1327,32644723786275776908001300),(1329,1148555356685066407),(1333,11806353092076257083423),(1334,139101174407316),(1336,693275741144415474181533311001),(1338,180756172468212223397914157078),(1339,11946737687),(1341,1148557008368713906),(1342,106115020202148),(1346,3726625146244608368665),(1348,19647332217222037070069768),(1352,1134992876326527001),(1354,3726625148993387438105),(1357,35061247084264401714487304),(1359,881506399539400608224763093028),(1363,140200686092464),(1367,3557007381),(1375,17114710203),(1376,14056563113100126093320),(1379,1148555360107765935),(1380,106115490078896),(1384,846776247090651269),(1386,8412530538214551486492),(1387,4612235504316674449433),(1389,129207448993948),(1391,1139516821280751640),(1392,102762421346435668765810712),(1393,1384472),(1397,14899789971),(1400,102762421346442267177754649),(1402,810740296735727641),(1403,1139540461855711389),(1404,10330856742414945779720),(1407,12953542822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12b40bc89410ae9 0x211c49984630223 0x14c41af83eb0ca2 0x1244039881d0892) (w 0x208c17487e900ea 0x25420880d50f0a 0x1cac3858811016e 0x3e440840758152)) (q (w 0x1a3a03ac0750f66 0x208204ac2810506 0x82c48540a98026 0x46419f859102d2) (w 0x27c168860f062a 0xb206ac5390a82 0x243d988250636 0x108c05d402d9022))) (q (q (w 0xb9c172872b0ed2 0x209406a802d01f3 0x204400487b300ea 0x1d2016c0a90af2) (w 0x1a7446440f981f2 0x1d401688bd0ce6 0x2ba08cc5790152 0xa7c465868f0396)) (q (w 0x4643b481a9012a 0x1d4016853b01f2 0x243d985790152 0x14ec07c88951022) (w 0x15e40548075005a 0x17440880090f66 0x14bc450402d8e16 0x1d6297883c80bb)))) (q (q (q (w 0x21b43f4828f012d 0x256410848f0e16 0x1e1201ac52f0069 0x452016c095005a) (w 0xcfa00ec01d02e2 0x45a04ac25905ca 0x21e043807d0126 0x11da026c1850099)) (q (w 0x235a049c3c1078a 0x216430580930a36 0x1241bf862b0c6a 0xefc05c87e30e0a) (w 0xd7c34040938782 0xf141e083bf0892 0x25c24887fc812f 0x1d1405c87e30153))) (q (q (w 0x2012049c7f50126 0x1c1415b87450926 0x4c40240938126 0xdaa07cc093015f) (w 0x14bc47f41158566 0x466097812a822f 0x2a7a095c2b714e1 0xacc04641398a66)) (q (w 0x4062a38100811b 0x49204dc5470135 0x3e42834125856e 0x50e174889481f3) (w 0x12b4174894b0ae9 0x25c1bd87ad0a6e 0x11241af85310012 0x123c3fe87050fea))))) (q (q (q (q (w 0x1dfc3f183c1077e 0x24e40280af0126 0x25e3fa80a900e5 0x14b420d8699087d) (w 0x142c04988090fea 0x12438240a9805a 0x10fc33385c306fe 0x25c3a2802d0836)) (q (w 0x24c40483c1077e 0x24e05487e30fea 0x25e37b80090eb5 0x1a24054c19d148d) (w 0x25c06480c70012 0x54620483ba815f 0x31c06480a90d0d 0x5d2054c097015e))) (q (q (w 0x6c2057c9df000e 0x123c40b4015802a 0x1b603b806c82bf 0x11bc4b0836d0195) (w 0x15c417482f5000e 0x153c2908895146a 0x3c496801f0aa2 0xb20b2c491023a)) (q (w 0x5a606083eb083a 0x8415b818515bd 0x195430582950532 0xd6413980c102d2) (w 0xbbc39840218a6a 0x24b400f80210f72 0x123c2378553013e 0x1d440b285210ae2)))) (q (q (q (w 0x860af848f0922 0x11bc2bd83b306a1 0x842a8854f0a42 0x15442a7845d1352) (w 0x153c2a889fa8043 0x5a60b3807082cb 0x1a20b8c0930b45 0x24c2dd40698126)) (q (w 0x6ce04985a68363 0x9a0e9c0930c7d 0x24c0f440278126 0x76e049884083ab) (w 0x38a011c0930045 0x24c01b40e38126 0x24e00f8000806f 0x4ac01641dd925a))) (q (q (w 0x247424787310e22 0x4ae29a89150c12 0x1bdc0248a7701c9 0x77e38c80c10ec2) (w 0x77a0f0c48f0ea1 0x1240ec81b70256 0x181c2d58609123a 0x14d413982b7052e)) (q (w 0x78438887ef017a 0x840bc852515ee 0x123c2a9809f02ca 0x1544010801503ba) (w 0x239200ac11d0a9e 0xfb4001811f0372 0x12449380e503b2 0x2ac09b843a8007)))))) (q (q (q (q (q (w 0x1c055c0d915d6 0x21ac2d580030c22 0xa5c3048607123a 0x148c29280bd056e) (w 0x9cc208854d0aa2 0xe429a8553013e 0x1fdc06680aa8007 0x3c01c80030d12)) (q (w 0x15442a785230a4a 0x6b40cf81790a9a 0x540b289250042 0x7742478751023a) (w 0x4c41a1400382be 0xfec21d813d00da 0xe44fc81870142 0x1494443800f091e))) (q (q (w 0x15342a8854f0a46 0xc0d081ab035e 0x24b400f80010042 0x167c0b840038922) (w 0x5613e8528800f 0x832010c2e703d9 0x20dc3f9881b152a 0x157407d801c8073)) (q (w 0x17c019867e803b 0xb7c13f8a25003a 0x744471401d80b2 0x1ca202cc7b115fe) (w 0x1f202fc76700ca 0x155c2cc406d846a 0x5dc2c789ef04c6 0xadc3a4407d8b2a)))) (q (q (q (w 0x49438440ab8926 0x1e0c0c689a7027e 0x2a9a066c72905ca 0xbac06640e584c2) (w 0x124c3a4826101ca 0x33624788130fce 0x2b1c29283f91431 0x7144d340e582d6)) (q (w 0x2ec21087290386 0x3ee29c854d1032 0x53a08fc1250e51 0x204c066876701f6) (w 0x4c2498749091e 0x2b22066c0e5005a 0x214c06540e585a2 0xa7c01480e504c2))) (q (q (w 0xb44307827f0216 0x396249848f0f06 0x3ee0bd812d1101 0x4ae3c18173034e) (w 0x70c01481690369 0x4b618b889513be 0x4c095833f068a 0x2062095c4930f06)) (q (w 0xb941748767147a 0x3943cc85470256 0x123c3a488130892 0x206c3c180130926) (w 0x63407440e5819a 0xadc2478813005a 0x4ae384804901ca 0x123c42380351025))))) (q (q (q (q (w 0x237c3b389150c0e 0xbbc17587991032 0xadc09587290216 0x1dea01ac70901ca) (w 0x18342d582bd03fa 0x245411786010c0e 0xadc29981cf0ece 0x1ca209ec2730092)) (q (w 0x1e642a3813d0256 0xd4247881300b2 0x33440d832d0fce 0x73a01ac70901ca) (w 0xd44aa405985d6 0x52c09287e6806b 0x123c409818d0e12 0xb4072824d0e92))) (q (q (w 0xd040ac8172819b 0x12dc40c82ef067e 0x9cc02c8767045e 0x334394810b0f32) (w 0xbf4072848f1026 0x2ac01a824d0e92 0x1c201ac0e50e12 0x4a055c2af050e)) (q (w 0x28c14f4035806a 0x10e2c98043019b 0x10c019828b0cfd 0xb642ac827f0592) (w 0x103413f8011064a 0x9fc16482d90ab2 0x462c682d90ab2 0x6a40ce80cd0cfd)))) (q (q (q (w 0x3fa019c27f05b2 0x7608780a3003a 0x4dc00e803312cd 0x7c40d401d881a) (w 0x10ec09880048067 0x3418782c90aba 0x3600e827f05b2 0x2afa00ec0330f61)) (q (w 0x484006801d0022 0x66a006c0330ab2 0xb64002833f0232 0x1600687b1061e) (w 0x1f421684430059 0x1ca427c801f1036 0x150401a8a530f62 0x205c06780050f32))) (q (q (w 0x460d48894801b 0x164c2c7832700d5 0x7c0a8881b0aae 0x29f400784690f62) (w 0x166426481ab04fa 0x3600684d50986 0x13a008c2f30021 0x206c2c78a7b0076)) (q (w 0x14a40b4803c803b 0x4bc0ae806f055a 0x7c3d88345067e 0xa7c10980a1003a) (w 0x19fc14188d30fc2 0x194269836f0022 0x15442bb84030802 0x135c262859905e6))))))) (q (q (q (q (q (q (w 0x19fa006c00d1032 0x1b2008c1a90506 0x1040bf401d825e 0xce1c7833f062e) (w 0x87c10b808f0039 0xee179888c803b 0x3bc08281490e11 0x28d42cd8055015a)) (q (w 0x5e40c7835d0b6a 0x26f422f80690362 0x4cc0a6898913e6 0x1a7430e85e70ce6) (w 0x33c22485650d46 0x123c3a487e71026 0x1ca440b824d0026 0x7ec36b87c714a6))) (q (q (w 0x3401d88190a82 0x295a020c0050f32 0x66c19f404385ca 0xb940dd831b0652) (w 0x1f9a020c0410f62 0x58435185af124e 0xcc2cc404f819e 0x15ec2ba84050a9e)) (q (w 0xa7c056804f1032 0x68c33f87490506 0x7409f81a90356 0x34002833f068a) (w 0x1ec417288cb0e12 0xce020881b003e 0x232c1528011053d 0x66c07d81c08023)))) (q (q (q (w 0x7c3d882e50066 0x219a019c0411036 0x23c00a821b0952 0x5ec18b8169007a) (w 0x28444082ad08ae 0x29f40d4867f014a 0x140e5827d0382 0xb944658011001a)) (q (w 0x5600e83448023 0x1d240d1809504b2 0x3600682e50022 0x9343a482b90e11) (w 0x36019800d0f62 0x173c42d896f0059 0xae40a4804901ce 0xbf444080d30e12))) (q (q (w 0x34c54440119032 0x12c15c81490092 0x1f9c06780110e12 0x294c3948013091e) (w 0xec40c84930e92 0x34256801f1036 0xd43d880050f32 0xc045354005902e)) (q (w 0x4656d84d8801b 0x12a019c013102d 0x29d405680d3018a 0xb415c8155124e) (w 0x1d24384801f1036 0x19c448e88bd1032 0x1241d685ef0bea 0x1c2415c80330fce))))) (q (q (q (q (w 0x1d2412488130312 0x205c01a87b10926 0x5ca002c0050ece 0xb440d38ac90232) (w 0x205c24780048067 0xee213808a800b 0x1ef201ec42710bd 0x1c52020c0c3038e)) (q (w 0x252c045878f0072 0x1043aa4039807a 0x1ef201cc4bd0072 0x252c2ba82ef01be) (w 0xd8c01b40398072 0x19c442d82930272 0x20c257853307e6 0xf649887ee806f))) (q (q (w 0x38a020c449037d 0x2b044b6404f80fe 0xd7c00c40558296 0x660c9801880cb) (w 0x14942aa887d00d5 0x1a618d85930b2a 0x3cc0eb83b50021 0x1ae04b87668023)) (q (w 0x1c6450b802f1491 0x9f4078402f8eae 0xba447c814280db 0x2a543b3407d8006) (w 0x1cdc121876b0dee 0x2a041c761092e 0xa7c29285750076 0xee041875705d2)))) (q (q (q (w 0x15dc2bd85510015 0x19dc435892f0822 0x5e43b780130082 0x1d9c3198281053a) (w 0x1d8401d80ad0192 0xba4121876b0042 0x1b2005c0830eae 0x2c04187570486)) (q (w 0x444499403b8396 0x2bc432888470082 0x1d9c3b0808b85d2 0x1c6401d873700e6) (w 0x1dac04187570016 0x1ac01686f70486 0xadc01587668017 0x2c3b8802d0eae))) (q (q (w 0x4b4033403b8dee 0xa74041c1a700d7 0x9f4147802f142e 0x1dbc04b8013092e) (w 0x2be4025402f8ece 0x25b432a87730b5e 0x40c0a580b715e2 0x9f4486869d005e)) (q (w 0x123c3b0876b0092 0x2c3b8841b0a5a 0x1bdc3b38013005a 0xec24b87370ede) (w 0x2c24987368017 0xc940ab400b8ede 0xee09a833e805f 0x253204bc0030aed)))))) (q (q (q (q (q (w 0x8bc3f540a38842 0xf6c0ed40c38e86 0x16bc57c40c587ba 0x2dc57886551432) (w 0x3da064c0490296 0x33629d841b0312 0x7d204ec09d07bd 0x21ac578871b05de)) (q (w 0x4c069c0410cee 0x1ddc058800b0312 0x124c39c87830012 0x2a071c78d0a9a) (w 0x2437c40e784c2 0xc6c3bb40ef8f06 0x149406440f181de 0xd0c0e1871b029e))) (q (q (w 0x13f438340c98e72 0x2ec50b40f782e6 0x2b1c0ae85390206 0xcfc064806f00ee) (w 0x106c39c80f70686 0x123c3c3802d0926 0x1df407787770026 0x1be3c186f901e2)) (q (w 0x1bc37c80e30059 0x1e2c24787870efa 0x1de0558a1880df 0xcfa055c0590015) (w 0x2c50b8261002a 0x24cc0bc8189095a 0x2114338802315e2 0x19cc29d87468047)))) (q (q (q (w 0x12b426689330f1a 0xf3c46e82610a02 0x1ddc011862d0702 0x1af4037878f003e) (w 0x124c39c86f90092 0x1e1c3c5878306be 0x1e32064c77d023a 0x1ddc066818901a6)) (q (w 0x1df4037878f003e 0x124c39c811d0f0e 0x102066c6f90f16 0x2bc40e68651108e) (w 0x11e402c871b127e 0x33400580c909ba 0x1e0c011867d0b9e 0x14dc00f87770d7a))) (q (q (w 0x11243be806f0f1e 0x124c39c811d0f0e 0x4c3c286f90f16 0x189c23d40238f16) (w 0xc42e584510372 0x14c37a403181ae 0x326004870c80a7 0x205a049c093106d)) (q (w 0xcbc00540cd806a 0xccc0f987f681a7 0x38e0d5800a81af 0x1c0a00cc2730031) (w 0x454304886b15c2 0x124c17b86f50de6 0x1bec1f088a30046 0x153418d86fd064a))))) (q (q (q (q (w 0x1c0a077c48f0e1a 0x181c42380f18082 0x3be077802c81ef 0x150438480270059) (w 0x1bec35686ff0e26 0x3ee38686f5064a 0x79c07680bf000d 0xaf415f83eb03ca)) (q (w 0x21ac28e851507ba 0x19bc33b83550c1a 0x1bcc384835f0082 0x23440c484110fee) (w 0x1bd407d80ef0016 0x1bfc24784930e1a 0xc9437d82fd0d5a 0x1e274817700fe))) (q (q (w 0x1fe24780f10e19 0x2fe2a682f501ad 0x5e44cc81430df1 0x3be179800a81db) (w 0x181c42387c908c5 0x1bd422486fb022a 0x1c342998ae31332 0x3dc0c040f1936a)) (q (w 0x1c5407086f30e12 0x2664078801f1296 0x1c3457186f50566 0x13e400340e1936a) (w 0x18402583f90b1e 0x38437c80bf0e06 0x2b8c00f87151296 0x15340a740078e22)))) (q (q (q (w 0x18617789aa8097 0x1bcc036883b0df1 0x1fc33b886b00c2 0x1c3401680b10e12) (w 0x1c0c571848f01da 0x18638880070dfa 0x132c57b82e9015d 0x2abc032407f8fa2)) (q (w 0x1fc37c82730e12 0x1bec2658af70de6 0x112403085530fa2 0x123c38680ed0e06) (w 0x2b8c38880070dfa 0x8dc4d94007878e 0x18626b82ed04c2 0x135c10781990855))) (q (q (w 0x440eb80f30352 0x248421540118c1e 0x6cc32340659206 0x2be002878280ff) (w 0x27e205fc14b0249 0x2bdc2ba854f0aa2 0x2bc43f740e185de 0x3c6001880281db)) (q (w 0x12443f7807b0ea1 0x3c4005802d0296 0x265c15b829080f7 0x25d2078c28f0ea2) (w 0x2c12e82ed002a 0x24cc0bc8193095a 0x1cc04f87ef12f6 0x14d405a80f102fa)))))))) (q (q (q (q (q (q (q (w 0x194442386550c16 0x243dc807b1052 0x12bc25a80c4816b 0x1504139805d0d16) (w 0x60c0ca85350172 0x176327869d0c96 0x17404f82d31591 0xb202ec1930016)) (q (w 0x1fbc09485cf127e 0x1c42060c0c10e22 0x1ee4060883500f6 0x24388407b8ea2) (w 0x1d4415b807a8183 0x1ee38884910182 0x7b44548ad1002d 0x1544207401785ce))) (q (q (w 0x3c62488828818b 0x2c224835f0031 0x124403980591052 0xcf404f87ef019a) (w 0x16606680bd0e62 0xcac487825d00b9 0x20dc039813b0892 0x193c305869d12da)) (q (w 0xcb43eb86e70caa 0xb406680bd0a6a 0xf402c84911052 0xb40668059017a) (w 0x3b201ec4911052 0xb401e8835016a 0x33402c84911052 0xb404587ee807b)))) (q (q (q (w 0x33400b873100e6 0x5202cc03d0f16 0x2c12e809505ca 0x24cc0bc84ad130a) (w 0x2bc432888470082 0x1cc4039832d0fde 0xf43c580cd002e 0xb402c883508ba)) (q (w 0x1c4200ac71101e2 0x5600a87b900a2 0x5e40b80c10f71 0x1a201ec5eb0fdd) (w 0xf4414800f07f2 0x286401d82e50016 0x106c13e831b1412 0x20d4016801701aa))) (q (q (w 0x1b9c0134017902e 0x14ec00a87510fae 0x2840d2403d8fde 0xb4448388b900ce) (w 0x20a2028c30f11c6 0x13c0bf403d807a 0x112c031873105fa 0x1b9c44a88a502c6)) (q (w 0x9f42eb800b0fae 0x1541e981d4809f 0x1c4402ac0490146 0x26c02782e70e62) (w 0x147428783dd0202 0x2b4314895106c2 0x183429d80150ea2 0x1a7432786970d4a))))) (q (q (q (q (w 0x14b42df86a10cd2 0x3a027c7ef0836 0x28d40b180d90236 0x54028809f009e) (w 0x5c41b8093007a 0x3e40b8835005a 0x2a00bc2e50015 0xb7c005403d85e2)) (q (w 0x14616c800a809f 0xbea02cc4cd0015 0x864005405d83f6 0x1a6433800a80c7) (w 0x2a039ca4b0015 0x29f400540958382 0x2d6451800a8147 0x2a02bc0570015))) (q (q (w 0x7ec42940b18162 0x366093800a8183 0x1b2076c8cb0015 0x74005406d83f6) (w 0x3c6133800a803b 0x2a021c0430015 0x100c235400b80c2 0xba404b800300ca)) (q (w 0xe081857d0126 0x3443f7810d00d1 0x115c11c808f00e2 0x25415682ab02f6) (w 0x171403680a1014a 0x277c0bc80ad02ea 0x20a4008827d112a 0x54081841d0006)))) (q (q (q (w 0xe2be809305d2 0x14a4048856f010d 0xab40ad83f7068a 0x5b40bf83170632) (w 0x2254225806702ce 0x7b4070827d1492 0x24c001873105d2 0x4641a80038afa)) (q (w 0x243dc82e90391 0x20d400888370e22 0x1862a780d88023 0x19638987cf02a5) (w 0xa72033c0c90f69 0x14444a4069802e 0x21e0718a3480a3 0x3bc01e81070f75))) (q (q (w 0xb437e87b113be 0x2402b86f4807b 0x9c3814057807a 0x277c38980450a82) (w 0xb435686ff000e 0x1401e80570012 0x1160338812807b 0x277a01ec03d010e)) (q (w 0x1c4a01ec03d002e 0x5e40284057800e 0x14542a08355013e 0x4c3868703004e) (w 0x1ab4002802d091e 0x1c4c24986f50dfe 0x1c4401686f3083a 0x14004803d0152)))))) (q (q (q (q (q (w 0x3bc4a580b480a3 0x7c004871100a2 0xcfa00fc001000a 0x69c00980e7025a) (w 0x7c00b883700a3 0x19e00f80170bf6 0x7a043c021146d 0x28a021c0670086)) (q (w 0x19e414801f01c6 0x19c028c49300a1 0x192033c01f002e 0x24bc314841101a6) (w 0x4c020867710d6 0x5c076803d015a 0x141af801f005a 0xc007409180ce))) (q (q (w 0xb40bc80910007 0x12048c0050086 0xe021802d0006 0x104420d857700c9) (w 0xcfc256801c8087 0x39c03988471266 0x24bc00186510026 0x24403485250086)) (q (w 0x1401e80ad005a 0x7c033801701da 0x7c00b80508007 0x1d42001c0030fde) (w 0x9cc1174015802a 0x2ac08584b70f4a 0xadc02480e90e6a 0x4c3f98715031a)))) (q (q (q (w 0x1da00bc755105a 0x5a4031401d8636 0x1564154805d028e 0x7e18d814f0a4a) (w 0x7a01ec3f90409 0x13e416681c3011e 0x269c553803d09de 0x298a00fc0db02e6)) (q (w 0x2864157801d0a4a 0x76009831b003e 0x15842478493002e 0x15f4016828f0002) (w 0x12c0a24017865a 0x124c18d80171056 0x1c40b489c0802f 0x9f4009803d09de))) (q (q (w 0xcfc17388811412 0xc6c249801700de 0x2ec2f58742802f 0x7e00180d50836) (w 0xf60098493029d 0xa3c01e854d0039 0xb9c2fd401d8926 0x7403780351522)) (q (w 0x71400b40438e26 0x124c0218035003e 0x740378013091e 0x5e016803d0a9a) (w 0x123c00ec4930e99 0x1c0c00487e6803f 0x1c4c0048818807b 0x23454d805e8087))))) (q (q (q (q (w 0x1402288dd031a 0x1242478009015e 0x2401e80130e92 0x42be8493000e) (w 0x47a025c54d002e 0x1e00381550012 0x37449a80c111cd 0x64c003805280a3)) (q (w 0xb4249805100de 0xf4025809f01e2 0x5c24780450002 0x231400480d6800f) (w 0x27c003854d05c6 0x1e00b80010096 0x1264345809d0585 0x107c20a81d3089e))) (q (q (w 0x6f403a81710366 0x1a7400689890a8a 0x180441f860d0c2e 0x14bc2a082730172) (w 0x12e2478044801b 0xc037802501f2 0x1bfc356802d007a 0x10c24980090dea)) (q (w 0x9600b8001000e 0x94247801b0089 0x10c009802d007a 0x6e00b8001000e) (w 0x124c3a4818d0095 0x9600b801b015e 0xe2a006c00d022d 0x11c01b802f0b9e)))) (q (q (q (w 0x1564027848f008a 0x494394800d013e 0x16c024804d004a 0x1b5c3e3874902aa) (w 0x6c3848005015e 0xf402180130926 0xb400b8001000e 0x2c2006c0df000f)) (q (w 0x1c01c894b00da 0x6e15b80e8802f 0x1240c480170046 0x1d5405887350fe6) (w 0x124c4a58039105a 0x1c38a8839091e 0xd200bc00d0002 0x960068001152a))) (q (q (w 0x40c072808b1521 0x401280130046 0xec440402f801a 0x69c09f812d0536) (w 0x34000801305d2 0xe60418894806f 0x1ccc52482e702a6 0x10433c85af006e)) (q (w 0x4c02481cb01ca 0xc0c4800d0002 0x96012802f0046 0x40c001806d0f9d) (w 0x154400581fe805f 0xde07880b100c2 0x1794018812301d5 0x173c30480b302de))))))) (q (q (q (q (q (q (w 0x176c19583670cfa 0x63415b8037150a 0x2dc20e814b0f7e 0x8c03680028063) (w 0x72c22e81030062 0x14dc0068001019a 0x1ac04340318026 0x8c0a18a6d034e)) (q (w 0x1c9417780130396 0x7fa01bc00d0002 0x12b457b85750a9e 0xdc15b82730186) (w 0x42c17780c5013e 0x1fc400980310e4a 0x5c0068001004a 0x5e02b81cb08ba))) (q (q (w 0x2bc438b4025832e 0x19dc04f886b0216 0x1d0c1af80410032 0x3400081930926) (w 0x6605e80130892 0x124c2a8800b0879 0x6407880b100c2 0x32a00cc00d0002)) (q (w 0x10f4060802915ee 0x15442b78887053a 0xba400185250a9e 0xa401787208053) (w 0x8c174845d141e 0x400b80250032 0x5c01f8493001a 0x5e0068001006a)))) (q (q (q (w 0x8c00cc185017d 0x96058857505d2 0x642014c0170315 0x314044857515ee) (w 0x61400d403185de 0x1f94005802f0046 0x75c012854f0aa2 0x1240e580310e5a)) (q (w 0xbc011400b8e1a 0x1fac00580590032 0x1cb438680cd0396 0x123c00680010062) (w 0x123c00e80170052 0x1fa005c02d002e 0x42404283d50136 0x3f428e850f0282))) (q (q (w 0x3344a180b70102 0x1a942f3864f0cd2 0x1a8c34e86a10c1a 0x1b34442896f0d2e) (w 0x3d200bc4210296 0x10c404283d5014e 0x3f445980eb0212 0x2dc04088990f8a)) (q (w 0x179c3278669019a 0x159c351869d0d42 0x10840a5853b110a 0x22a43084017802e) (w 0x19cc45e874315a2 0x8400988c90d3a 0x5c392800305ce 0x1c0c00387f3005a))))) (q (q (q (q (w 0x66005800d0002 0x6e381849315e9 0x9cc00d85970155 0x42c04f80190046) (w 0x3400080170e4a 0x1fcc005802d0e06 0x123c3f54017800e 0x292439a4017802e)) (q (w 0x62452f80ad016e 0x2a540118003096e 0x1c5400b84930eaa 0x106c003848f105a) (w 0x2c0068001019a 0xb9c3964007805a 0x222409f814b034e 0x106c06780070a76))) (q (q (w 0x34000848f019a 0x26a00cc02d0016 0x2dc56b80550a3a 0x1a5c352860d0a76) (w 0x193c44c86a10cd2 0x6e20d81130d3a 0x2924173803915a9 0x27c218801b0e5a)) (q (w 0x1e401180330032 0x7c0e580cd019e 0x340008537091e 0x5c01680070016) (w 0x193c04c40198026 0x106c29580bd125e 0xc25b823e8037 0x5c20d801b0046)))) (q (q (q (w 0x14ac003802d0a76 0xd4009800b0032 0x1bd2001c00d0002 0x14ec00b8493004e) (w 0x1bfc356800b000e 0x4247870d019a 0xe0168003001a 0xc00a40078e62)) (q (w 0xbbc06280888017 0x1c42006c00301c2 0x1ec00340138006 0x36001845d001a) (w 0x20d200bc003102d 0x2400b40198006 0x5612d80148013 0x1a00dc0c7000d))) (q (q (w 0x4400b400785ce 0xc00a80128023 0x158400740158046 0xb400a80030022) (w 0x4200ac1af0023 0x1f4008401d914a 0x360068010803f 0xa7a008c0150549)) (q (w 0x6200ac2830036 0x1c4415b800d0056 0x8c00180170016 0x54c008400b805a) (w 0x3600e80150d1a 0xc2b0800f0015 0x2c003800c8007 0x1c3e78004800f)))))) (q (w 0x2c001801f0e26 0x2400940018002 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h56 h64 h91 h92 h100 h107 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2461410 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1089,(R u101 Z2304 101),Z3563⟩,⟨(R u7 Z335 7),(R u121 Z1270 121),(R u116 Z2627 116),Z3816⟩,⟨(R Z651 u69 69),Z1556,(R Z2909 u128 128),(R Z3947 u76 76)⟩,⟨Z869,(R (R Z1844 u44 44) u52 52),Z3231,Z4024⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4149 u56 56) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2345,Z3632⟩,⟨(R u65 Z415 65),(R (R Z1338 u92 92) u122 122),(R u101 Z2732 101),Z3878⟩,⟨(R u7 Z713 7),(R u91 Z1590 91),(R u121 Z2939 121),Z3966⟩,⟨Z899,(R u37 Z1907 37),Z3324,(R Z4061 u56 56)⟩⟩,⟨⟨Z157,Z1182,(R Z2457 u44 44),Z3689⟩,⟨Z459,(R Z1471 u30 30),Z2784,Z3908⟩,⟨Z759,(R (R Z1655 u92 92) u128 128),(R u57 Z3112 57),Z3986⟩,⟨Z947,(R u37 (R u7 Z1971 7) 37),Z3390,(R Z4080 u100 100)⟩⟩,⟨⟨(R u7 Z306 7),Z1223,(R Z2563 u52 52),Z3757⟩,⟨(R Z568 u44 44),Z1535,Z2821,Z3928⟩,⟨(R (R Z810 u76 76) u112 112),Z1727,Z3158,(R Z4005 u100 100)⟩,⟨(R u116 Z1003 116),(R u121 (R u107 Z2102 107) 121),Z3452,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1102 u30 30),(R u101 Z2313 101),Z3569⟩,⟨(R u7 Z341 7),(R u121 (R u91 Z1277 91) 121),(R u124 (R u116 Z2675 116) 124),Z3830⟩,⟨(R Z678 u30 30),Z1568,(R u57 Z2918 57),(R (R Z3951 u76 76) u106 106)⟩,⟨Z877,(R u37 (R Z1888 u5 5) 37),(R Z3235 u64 64),Z4029⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4154 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1145 7),Z2375,Z3651⟩,⟨(R u65 Z430 65),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2746 101),Z3882⟩,⟨(R u7 Z722 7),(R u91 Z1598 91),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3971 u106 106)⟩,⟨Z907,(R u37 Z1911 37),Z3333,Z4066⟩⟩,⟨⟨Z161,Z1193,(R u57 Z2490 57),Z3701⟩,⟨Z483,Z1496,Z2792,Z3913⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),(R u57 Z3123 57),(R Z3990 u106 106)⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),Z3425,(R Z4086 u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1228,(R u116 Z2568 116),Z3762⟩,⟨(R Z572 u44 44),Z1539,Z2834,(R Z3932 u56 56)⟩,⟨(R u65 Z843 65),Z1734,(R (R Z3182 u30 30) u64 64),(R Z4010 u112 112)⟩,⟨Z1030,(R Z2138 u44 44),Z3477,(R (R Z4107 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4133 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1111,Z2329,Z3613⟩,⟨(R u71 Z363 71),(R Z1309 u30 30),(R u124 (R u116 Z2688 116) 124),Z3861⟩,⟨Z690,Z1581,(R u57 Z2922 57),(R (R Z3956 u56 56) u76 76)⟩,⟨Z881,(R u101 Z1895 101),(R (R Z3259 u123 123) u128 128),Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),Z2392,Z3656⟩,⟨Z444,(R (R u91 Z1393 91) u123 123),Z2760,Z3897⟩,⟨(R u71 Z740 71),(R Z1627 u30 30),(R u57 Z2954 57),(R Z3976 u56 56)⟩,⟨Z911,(R u101 Z1933 101),Z3353,(R Z4070 u106 106)⟩⟩,⟨⟨Z247,Z1210,(R u57 Z2503 57),Z3712⟩,⟨(R (R Z492 u76 76) u106 106),Z1527,Z2796,Z3918⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u121 Z3137 121),(R Z3995 u56 56)⟩,⟨Z982,Z2022,Z3434,Z4092⟩⟩,⟨⟨(R u71 Z322 71),Z1235,Z2594,Z3776⟩,⟨Z609,Z1543,Z2853,Z3938⟩,⟨(R u65 Z853 65),(R Z1787 u43 43),Z3193,Z4015⟩,⟨Z1054,Z2142,Z3510,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4138 u106 106),Z35,Z35⟩,Z1125,Z2340,Z3617⟩,⟨(R u1 Z395 1),(R Z1313 u30 30),(R u37 Z2710 37),Z3874⟩,⟨Z703,(R u91 Z1585 91),(R u57 Z2926 57),Z3961⟩,⟨Z891,(R u101 Z1901 101),Z3317,(R Z4056 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4167,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),(R u107 Z2427 107),Z3665⟩,⟨Z454,Z1411,Z2773,Z3901⟩,⟨(R u71 Z748 71),(R Z1631 u64 64),Z3105,Z3981⟩,⟨Z921,(R u101 Z1941 101),Z3382,(R Z4075 u56 56)⟩⟩,⟨⟨Z287,Z1219,(R u121 Z2532 121),Z3752⟩,⟨(R u107 (R u91 Z535 91) 107),Z1531,Z2802,(R Z3922 u106 106)⟩,⟨Z787,Z1712,(R u121 Z3144 121),Z4001⟩,⟨(R Z994 u52 52),Z2064,Z3443,(R Z4096 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1253 57),(R Z2616 u52 52),Z3783⟩,⟨Z631,Z1547,(R u116 Z2886 116),(R Z3942 u76 76)⟩,⟨Z864,Z1831,(R Z3209 u122 122),Z4020⟩,⟨(R Z1075 u69 69),(R u108 (R u107 Z2203 107) 108),Z3524,(R Z4118 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1095,(R u101 Z2307 101),Z3564⟩,⟨(R u7 Z337 7),(R u121 Z1271 121),(R u116 Z2630 116),Z3818⟩,⟨Z652,Z1557,(R u57 Z2914 57),(R (R Z3948 u76 76) u100 100)⟩,⟨Z873,(R u37 Z1873 37),(R Z3232 u64 64),(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4151 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1137 7),Z2348,Z3642⟩,⟨(R u65 Z418 65),(R Z1339 u122 122),(R u101 Z2736 101),Z3879⟩,⟨(R u7 Z716 7),(R u91 Z1591 91),(R u121 Z2940 121),Z3967⟩,⟨Z901,(R u37 Z1908 37),Z3325,Z4063⟩⟩,⟨⟨Z158,Z1183,(R (R Z2458 u44 44) u64 64),Z3690⟩,⟨Z460,(R Z1472 u30 30),Z2786,Z3909⟩,⟨Z761,(R (R Z1657 u92 92) u128 128),(R u57 Z3116 57),(R Z3987 u100 100)⟩,⟨(R u91 Z948 91),(R u37 (R u7 Z1973 7) 37),Z3408,Z4082⟩⟩,⟨⟨(R u7 Z311 7),Z1224,(R Z2565 u52 52),Z3758⟩,⟨(R Z569 u44 44),Z1536,Z2824,Z3929⟩,⟨(R u1 Z817 1),Z1728,(R Z3179 u64 64),Z4006⟩,⟨Z1023,(R u121 (R u107 Z2106 107) 121),Z3454,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1103,(R u101 Z2316 101),Z3570⟩,⟨(R u7 Z342 7),(R u121 Z1279 121),(R u124 (R u116 Z2678 116) 124),Z3833⟩,⟨Z679,Z1569,(R u57 Z2919 57),(R (R Z3953 u76 76) u112 112)⟩,⟨Z878,(R u101 Z1889 101),(R Z3236 u64 64),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1149 7),(R (R Z2377 u106 106) u112 112),Z3652⟩,⟨Z436,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2748,Z3883⟩,⟨(R u7 Z725 7),Z1603,(R u57 Z2951 57),(R Z3973 u112 112)⟩,⟨Z908,(R u37 Z1912 37),Z3335,(R Z4067 u100 100)⟩⟩,⟨⟨Z164,Z1196,(R u57 Z2493 57),Z3707⟩,⟨(R (R Z488 u76 76) u106 106),Z1497,Z2793,Z3914⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R u57 Z3124 57),(R Z3992 u112 112)⟩,⟨Z970,(R u101 (R u71 Z1999 71) 101),Z3427,(R Z4089 u112 112)⟩⟩,⟨⟨(R u71 Z319 71),Z1229,(R u116 Z2571 116),Z3763⟩,⟨Z599,Z1540,Z2837,Z3935⟩,⟨(R u65 Z845 65),Z1735,(R Z3183 u30 30),Z4011⟩,⟨Z1032,(R Z2139 u44 44),Z3488,(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4134 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1115,Z2330,Z3614⟩,⟨(R u71 Z368 71),(R Z1310 u30 30),(R u124 (R u116 Z2691 116) 124),Z3866⟩,⟨Z697,Z1582,(R u57 Z2923 57),(R Z3958 u76 76)⟩,⟨Z882,(R u101 Z1896 101),(R (R Z3260 u123 123) u128 128),Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4161,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),(R Z2404 u43 43),Z3658⟩,⟨Z450,Z1405,Z2762,Z3898⟩,⟨(R u71 Z742 71),(R (R Z1628 u30 30) u64 64),(R u57 Z2955 57),Z3978⟩,⟨Z913,(R u101 Z1936 101),Z3359,(R Z4072 u112 112)⟩⟩,⟨⟨(R Z269 u5 5),Z1212,(R u121 Z2516 121),Z3713⟩,⟨Z493,Z1528,Z2797,Z3919⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u121 Z3138 121),Z3997⟩,⟨Z991,Z2029,Z3436,Z4093⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1242 57),Z2613,Z3778⟩,⟨(R Z621 u5 5),Z1544,Z2855,(R Z3939 u76 76)⟩,⟨(R u65 Z854 65),(R Z1791 u43 43),(R (R Z3205 u122 122) u128 128),Z4016⟩,⟨Z1058,(R Z2143 u44 44),Z3512,(R Z4113 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4139 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1126,Z2341,Z3618⟩,⟨(R u1 Z398 1),(R Z1314 u30 30),(R u37 Z2716 37),Z3875⟩,⟨Z704,(R u91 Z1586 91),(R u57 Z2927 57),Z3962⟩,⟨Z892,(R u101 (R Z1904 u69 69) 101),Z3319,(R Z4058 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),(R Z2432 u112 112),Z3666⟩,⟨Z455,Z1447,(R Z2776 u56 56),Z3902⟩,⟨(R u71 Z749 71),(R (R Z1632 u30 30) u64 64),(R u57 Z3106 57),Z3983⟩,⟨Z924,Z1957,Z3384,Z4077⟩⟩,⟨⟨Z288,Z1220,Z2537,Z3753⟩,⟨(R u107 (R u91 Z538 91) 107),Z1532,Z2804,(R Z3925 u112 112)⟩,⟨Z798,Z1723,(R u121 Z3149 121),Z4002⟩,⟨(R Z995 u52 52),(R u57 Z2070 57),Z3445,Z4099⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1254 57),(R Z2618 u52 52),Z3784⟩,⟨Z635,Z1551,(R u116 Z2891 116),(R Z3944 u76 76)⟩,⟨Z865,(R (R Z1839 u44 44) u52 52),(R (R Z3210 u122 122) u128 128),Z4021⟩,⟨Z1076,(R (R u107 Z2222 107) u123 123),Z3530,(R Z4119 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1098 u30 30),(R u101 Z2310 101),Z3566⟩,⟨(R u7 Z338 7),(R u121 (R u91 Z1274 91) 121),(R Z2646 u123 123),Z3820⟩,⟨(R Z673 u30 30),Z1562,(R u57 Z2915 57),(R Z3949 u76 76)⟩,⟨Z875,(R u37 Z1879 37),(R Z3233 u64 64),(R Z4027 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4152 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1139 7),Z2353,Z3645⟩,⟨(R u65 Z422 65),(R (R Z1340 u92 92) u122 122),(R u101 Z2740 101),Z3880⟩,⟨(R u7 Z719 7),(R u91 Z1592 91),(R u121 Z2941 121),(R Z3968 u100 100)⟩,⟨Z904,(R u37 Z1909 37),Z3327,Z4064⟩⟩,⟨⟨Z159,Z1184,(R (R Z2460 u44 44) u64 64),Z3692⟩,⟨Z461,Z1494,Z2788,Z3910⟩,⟨Z764,(R (R Z1658 u92 92) u128 128),(R u57 Z3117 57),Z3988⟩,⟨(R u91 Z952 91),(R u37 (R u7 Z1974 7) 37),Z3417,Z4084⟩⟩,⟨⟨(R u7 Z315 7),Z1225,Z2566,Z3759⟩,⟨(R Z570 u44 44),Z1537,(R Z2829 u56 56),Z3930⟩,⟨Z833,Z1729,(R (R Z3180 u30 30) u64 64),Z4007⟩,⟨Z1025,Z2126,Z3456,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1107,(R u101 Z2317 101),Z3589⟩,⟨(R u7 Z344 7),(R u121 Z1280 121),(R u124 (R u116 Z2682 116) 124),Z3841⟩,⟨Z682,(R Z1579 u27 27),(R u57 Z2920 57),(R Z3954 u76 76)⟩,⟨Z879,(R u101 Z1890 101),Z3257,Z4032⟩⟩,⟨⟨⟨Z88,Z4157,Z88,Z88⟩,(R u71 Z1161 71),Z2382,Z3653⟩,⟨Z440,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2753,(R Z3895 u76 76)⟩,⟨(R u71 Z736 71),Z1606,(R u57 Z2952 57),Z3974⟩,⟨Z909,(R u37 Z1913 37),Z3337,Z4068⟩⟩,⟨⟨Z179,Z1199,(R u57 Z2497 57),Z3708⟩,⟨(R (R Z489 u76 76) u106 106),Z1498,Z2794,(R Z3915 u100 100)⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),(R u121 Z3132 121),Z3993⟩,⟨Z972,(R u101 (R u71 Z2000 71) 101),Z3430,(R Z4090 u112 112)⟩⟩,⟨⟨(R u71 Z320 71),Z1231,(R u116 Z2580 116),Z3764⟩,⟨Z602,Z1541,Z2839,Z3936⟩,⟨(R u65 Z847 65),Z1757,(R (R Z3184 u30 30) u64 64),Z4012⟩,⟨(R Z1046 u5 5),(R Z2140 u44 44),Z3506,(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4135 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1123,Z2332,Z3615⟩,⟨Z386,(R Z1311 u30 30),(R u116 (R Z2696 u100 100) 116),Z3868⟩,⟨Z701,Z1583,(R u57 Z2924 57),(R Z3959 u76 76)⟩,⟨Z884,(R u101 Z1898 101),(R (R Z3262 u123 123) u128 128),(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4163 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),(R Z2408 u43 43),Z3660⟩,⟨Z452,Z1406,Z2770,Z3899⟩,⟨(R u71 Z745 71),(R (R Z1629 u30 30) u64 64),(R u57 Z2956 57),Z3979⟩,⟨Z914,(R u101 Z1939 101),Z3372,Z4073⟩⟩,⟨⟨(R Z270 u5 5),Z1213,(R u121 Z2525 121),Z3715⟩,⟨Z494,Z1529,Z2798,Z3920⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u121 Z3142 121),Z3998⟩,⟨(R Z992 u52 52),(R Z2034 u56 56),Z3437,Z4094⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1244 57),Z2614,Z3780⟩,⟨(R Z625 u5 5),Z1545,Z2857,(R Z3940 u76 76)⟩,⟨(R u65 Z856 65),(R Z1814 u100 100),(R (R Z3206 u122 122) u128 128),Z4018⟩,⟨(R Z1072 u69 69),(R u108 (R u107 Z2197 107) 108),Z3514,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4147 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1127,Z2342,Z3619⟩,⟨(R u1 Z405 1),(R (R Z1336 u92 92) u122 122),Z2722,Z3876⟩,⟨Z705,Z1588,(R u57 Z2928 57),Z3964⟩,⟨Z895,Z1905,Z3321,Z4059⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1175 71),Z2450,Z3668⟩,⟨Z456,(R Z1469 u30 30),Z2781,Z3903⟩,⟨(R u71 Z751 71),(R Z1653 u92 92),(R u57 Z3110 57),Z3984⟩,⟨(R Z942 u27 27),Z1958,Z3385,Z4078⟩⟩,⟨⟨Z289,Z1221,Z2541,Z3754⟩,⟨Z560,Z1533,Z2806,(R Z3926 u112 112)⟩,⟨(R (R Z806 u76 76) u112 112),Z1724,(R u121 Z3150 121),Z4003⟩,⟨(R Z996 u52 52),(R u57 Z2074 57),Z3446,Z4100⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 (R u91 Z1265 91) 121),(R u116 Z2621 116),Z3786⟩,⟨Z644,Z1553,(R u116 Z2892 116),(R Z3945 u76 76)⟩,⟨Z866,(R (R Z1842 u44 44) u52 52),Z3211,(R Z4022 u100 100)⟩,⟨Z1080,(R u37 Z2285 37),Z3531,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4125 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1101 u30 30),(R u101 Z2311 101),Z3568⟩,⟨(R u7 Z340 7),(R u121 (R u91 Z1276 91) 121),(R u116 Z2674 116),Z3823⟩,⟨(R Z675 u30 30),Z1563,(R u57 Z2917 57),(R Z3950 u76 76)⟩,⟨Z876,(R u37 Z1880 37),(R Z3234 u64 64),Z4028⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1143 7),Z2365,Z3647⟩,⟨(R u65 Z424 65),(R (R u91 Z1388 91) u92 92),(R u101 Z2742 101),Z3881⟩,⟨(R u7 Z720 7),(R u91 Z1597 91),(R u121 Z2944 121),Z3969⟩,⟨Z905,(R u37 Z1910 37),Z3328,Z4065⟩⟩,⟨⟨Z160,Z1187,(R (R Z2461 u44 44) u64 64),Z3696⟩,⟨Z472,Z1495,Z2790,Z3912⟩,⟨Z768,Z1659,(R u57 Z3118 57),Z3989⟩,⟨(R u91 Z958 91),(R u101 (R u71 Z1988 71) 101),Z3424,(R Z4085 u106 106)⟩⟩,⟨⟨(R u7 Z316 7),Z1226,(R Z2567 u52 52),Z3760⟩,⟨(R Z571 u44 44),Z1538,(R Z2830 u56 56),(R Z3931 u56 56)⟩,⟨(R u65 Z840 65),Z1732,(R (R Z3181 u30 30) u64 64),(R Z4008 u106 106)⟩,⟨Z1028,Z2135,Z3458,(R (R Z4105 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1109,Z2325,Z3610⟩,⟨(R u71 Z362 71),Z1288,(R u124 (R u116 Z2684 116) 124),Z3854⟩,⟨Z685,(R u91 Z1580 91),(R u57 Z2921 57),(R Z3955 u76 76)⟩,⟨Z880,(R u101 Z1892 101),(R (R Z3258 u123 123) u128 128),Z4033⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4158 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),Z2385,Z3654⟩,⟨Z443,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2758,(R Z3896 u76 76)⟩,⟨(R u71 Z739 71),Z1612,(R u57 Z2953 57),Z3975⟩,⟨Z910,(R u37 Z1915 37),Z3339,Z4069⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1209,(R u57 Z2499 57),Z3710⟩,⟨(R (R Z490 u76 76) u106 106),Z1499,Z2795,(R Z3916 u100 100)⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),(R u121 Z3136 121),Z3994⟩,⟨Z976,Z2011,Z3433,Z4091⟩⟩,⟨⟨(R u71 Z321 71),Z1233,(R Z2592 u122 122),Z3775⟩,⟨Z605,Z1542,Z2841,Z3937⟩,⟨(R u65 Z849 65),(R (R Z1760 u100 100) u106 106),Z3192,(R Z4013 u56 56)⟩,⟨Z1051,(R Z2141 u44 44),Z3509,(R (R Z4110 u56 56) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4136 u56 56) u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1124,Z2335,Z3616⟩,⟨(R u1 Z392 1),Z1312,(R u37 Z2703 37),Z3873⟩,⟨Z702,(R u91 Z1584 91),(R u57 Z2925 57),Z3960⟩,⟨Z887,(R u101 Z1899 101),(R Z3263 u123 123),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4164 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),(R u107 Z2420 107),Z3663⟩,⟨Z453,Z1408,Z2771,Z3900⟩,⟨(R u71 Z746 71),(R (R Z1630 u30 30) u64 64),(R u57 Z3010 57),Z3980⟩,⟨Z917,(R u101 Z1940 101),Z3373,Z4074⟩⟩,⟨⟨Z285,Z1217,(R u121 Z2529 121),Z3746⟩,⟨(R (R Z519 u27 27) u43 43),Z1530,Z2799,(R Z3921 u106 106)⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),(R u121 Z3143 121),Z3999⟩,⟨(R Z993 u52 52),Z2053,Z3439,(R Z4095 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1245 57),(R Z2615 u52 52),Z3782⟩,⟨Z628,Z1546,Z2858,(R Z3941 u76 76)⟩,⟨Z859,Z1822,(R (R Z3207 u122 122) u128 128),Z4019⟩,⟨(R Z1073 u69 69),(R u108 (R u107 Z2200 107) 108),Z3515,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4148 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,Z2343,Z3620⟩,⟨Z410,(R (R Z1337 u92 92) u122 122),(R u101 Z2729 101),Z3877⟩,⟨(R u7 Z710 7),Z1589,(R u57 Z2929 57),Z3965⟩,⟨Z897,(R u37 Z1906 37),Z3322,Z4060⟩⟩,⟨⟨Z155,Z1177,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨Z458,(R Z1470 u30 30),Z2783,Z3904⟩,⟨Z758,(R (R Z1654 u92 92) u128 128),(R u57 Z3111 57),Z3985⟩,⟨(R u91 Z945 91),(R u37 (R u7 Z1962 7) 37),Z3386,(R Z4079 u100 100)⟩⟩,⟨⟨Z293,Z1222,(R Z2562 u52 52),Z3756⟩,⟨Z567,Z1534,Z2817,Z3927⟩,⟨(R (R Z807 u76 76) u112 112),Z1726,Z3155,Z4004⟩,⟨(R u116 Z1000 116),(R Z2086 u43 43),Z3449,Z4101⟩⟩,⟨⟨Z334,(R u121 Z1268 121),(R u116 Z2624 116),Z3806⟩,⟨(R Z647 u69 69),Z1555,(R u116 Z2898 116),(R Z3946 u76 76)⟩,⟨Z868,(R (R Z1843 u44 44) u52 52),Z3230,Z4023⟩,⟨Z1088,(R u37 Z2294 37),Z3534,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
