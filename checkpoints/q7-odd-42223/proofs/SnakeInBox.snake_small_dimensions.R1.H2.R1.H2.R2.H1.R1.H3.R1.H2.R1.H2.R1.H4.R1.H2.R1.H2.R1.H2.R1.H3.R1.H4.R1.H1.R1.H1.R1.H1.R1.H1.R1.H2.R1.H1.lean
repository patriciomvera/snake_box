import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478315 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 1884359) (lf 1957999)) (node (node (lf 5436219409) (lf 139649252048936) (lf 5436219409) (lf 5436219409)) (lf 11068532859376786243596) (lf 14967054487) (lf 8523833435)) (node (lf 1253401) (lf 12148170899) (lf 9298167940976811344028) (lf 3252619)) (node (lf 14966579355) (lf 139100905971869) (lf 61029808365607) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 7315496973) (lf 7315529777)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243499) (lf 14564368537) (lf 1711436586065756252)) (node (lf 32437673631771) (lf 103366241173652) (lf 1144037465621479582) (lf 3244301)) (node (lf 53328528744465) (lf 106115691405487) (lf 1071983720075411622) (lf 3473729))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 1035923583082487970) (lf 15034097868) (lf 1007699)) (node (node (lf 86321931657363) (lf 1736788) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 53332555817045) (lf 1153060608667254972)) (node (lf 10478164982626875818004) (lf 1405154423310975000) (lf 6913040483) (lf 3490073)) (node (lf 123708011454609) (lf 35738356228145) (lf 16040960235) (lf 3211601))) (node (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (lf 1044931881915941000) (lf 102762974726246480931749908) (lf 7852564565)) (node (node (lf 6641530511650192507012) (lf 138553766936676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 105181121531399715726917660) (lf 1153061708313116862)) (node (lf 2214846491) (lf 106115557187741) (lf 107598678058756990325784612) (lf 3211559)) (node (lf 8338730055520019054755) (lf 1153027620096835744) (lf 7315693613) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 1925325) (lf 7449927727)) (node (node (lf 11879456905) (lf 1409068) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 118761350283414) (lf 17114833147)) (node (lf 84628054144109948558278664) (lf 12550824099) (lf 69825498701915) (lf 3350935)) (node (lf 1318945) (lf 9298010295745849426076) (lf 108202919607636519910162470) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 14832738501) (lf 1657385142991847472)) (node (node (lf 46730922074131) (lf 105565599039546) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 6241869851) (lf 141304224768237)) (node (lf 50031738707987) (lf 12819259559) (lf 12986944728738600517712) (lf 3260687)) (node (lf 88521357631641) (lf 12953575583) (lf 7047274537) (lf 3178821))) (node (node (node (lf 24740957921293) (lf 116558433779736) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678582308) (lf 1745107) (lf 679987)) (node (node (lf 117108525670547) (lf 2064508) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 51133398294557) (lf 14093884496544902529118)) (node (lf 121506572230805) (lf 11585104751532957843482) (lf 15504023779) (lf 3244315)) (node (lf 8265006124671624773776) (lf 11806208975238511067168) (lf 16846282987) (lf 3391829))) (node (node (node (lf 1433759) (lf 138548935098396) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 117112149942421) (lf 17248887001)) (node (lf 7822230220957683957892) (lf 797232803100295312) (lf 121510733455517) (lf 141304359002305)) (node (lf 2080595991) (lf 139100906021045) (lf 128108474425509) (lf 3424553)) (node (lf 29140078338083) (lf 1459212463857246212) (lf 68726792429645) (lf 3539297)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 99517413531813) (lf 5436448837) (lf 140203773485231)) (node (node (lf 3422724115) (lf 126455380754476) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486540) (lf 53332287332377) (lf 17114816747)) (node (lf 84628054252200188107194376) (lf 11363446580124630417428) (lf 1576329145188302878) (lf 3514795)) (node (lf 53330676293663) (lf 69823350956091) (lf 128108608643239) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1324114368627269666) (lf 14832738445) (lf 958563)) (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 14967087323) (lf 139105067180221)) (node (lf 102815008792731) (lf 12752142486) (lf 12986944727638820388896) (lf 3162391)) (node (lf 123708011454623) (lf 12819325103) (lf 15638241449) (lf 3227975))) (node (node (node (lf 9887797121270329483268) (lf 138548666662936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447402149) (lf 1728659) (lf 2056371)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 53332555767837) (lf 14093884494345342271550)) (node (lf 121508719763613) (lf 7010609527555859234970) (lf 15504007331) (lf 3440925)) (node (lf 2617548835) (lf 11806208975238511067168) (lf 1941613) (lf 3359067))) (node (node (node (lf 2214731789) (lf 102265856147496) (lf 2214731789) (lf 2214731789)) (lf 102816082665643) (lf 990910679573217476) (lf 1900760)) (node (lf 152834129715218) (lf 3959857203) (lf 123709890928797) (lf 17249050817)) (node (lf 6375596055) (lf 106115557138605) (lf 128108474179749) (lf 3195179)) (node (lf 24741763391493) (lf 125907840311429) (lf 139104127639781) (lf 3457381)))) (node (node (node (node (lf 2483134469) (lf 3539315) (lf 2483134469) (lf 2483134469)) (lf 125906229469349) (lf 6241755205) (lf 139654017663150)) (node (node (lf 10403094675) (lf 105565196386356) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1843417) (lf 16846119099)) (node (lf 972861642219094152) (lf 11363716796102272647188) (lf 15101321375) (lf 3211529)) (node (lf 35736342732817) (lf 69823216705567) (lf 1071984270166999238) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (lf 15503532199) (lf 6510223437) (lf 974947)) (node (node (lf 29139004465157) (lf 125357211287616) (lf 29139004465157) (lf 29139004465157)) (lf 16040583343) (lf 16846151899) (lf 1153060609606910172)) (node (lf 120409073868947) (lf 35737953542185) (lf 9445746397716005191888) (lf 3326231)) (node (lf 106113677893777) (lf 17114325167) (lf 7449960547) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 98966515908636) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 102762974726248130400632900) (lf 137454121795762)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 91880723694654925561987088) (lf 68725718556749) (lf 141304358756543)) (node (lf 8117414157133615939724) (lf 9224218816401005428890) (lf 57731139018789) (lf 3244321)) (node (lf 11476967587) (lf 869299194305052832) (lf 59930565189677) (lf 3277151))) (node (node (node (lf 3288473609) (lf 123156577386536) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 990910679573102740) (lf 8389615723)) (node (lf 1253527) (lf 3959840787) (lf 121510330736797) (lf 3162371)) (node (lf 12819112095) (lf 139101174472877) (lf 1044961022799544484) (lf 3457325)) (node (lf 55528088969221) (lf 125358017388676) (lf 139104127590573) (lf 3408231))))) (node (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 88253503491431971867082756) (lf 745549) (lf 7449960551)) (node (node (lf 9731940489) (lf 98967589650476) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 14564253847) (lf 8523833403)) (node (lf 18143619751945) (lf 1532083) (lf 9298167940976811278492) (lf 3285391)) (node (lf 12819095703) (lf 139100905906333) (lf 65428391780391) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 14027432133) (lf 1657385143260479568)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 15101272217) (lf 1711436586065690716)) (node (lf 32437539397651) (lf 99517749035156) (lf 1843297) (lf 3162383)) (node (lf 53330676293657) (lf 106115691405471) (lf 1908841) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 102264782405656) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 1728595) (lf 1007667)) (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 3288719401) (lf 68725987057755) (lf 2089087)) (node (lf 10478164982626875768844) (lf 1531963) (lf 7181475939) (lf 3522841)) (node (lf 7084274890716363292816) (lf 35738356228129) (lf 15906726115) (lf 3244369))) (node (node (node (lf 148437157003280) (lf 123155772080156) (lf 148437157003280) (lf 148437157003280)) (lf 1400875) (lf 102762974726248130400518164) (lf 7852564533)) (node (node (lf 7822122132367603810436) (lf 139653278580836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318390276241) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 2214846487) (lf 139101174472891) (lf 107598678076773038304034852) (lf 3227943)) (node (lf 1351717) (lf 1613893) (lf 8389501005) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 99517413499043) (lf 1925339) (lf 8523735087)) (node (node (lf 11879587985) (lf 116559775957036) (lf 11879587985) (lf 11879587985)) (lf 130304007577765) (lf 122060287819926) (lf 16980599019)) (node (lf 84628054252200188107210772) (lf 12550824083) (lf 53332690034719) (lf 3416479)) (node (lf 18144022470681) (lf 1564735) (lf 108203214755541699262988326) (lf 3326265))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (lf 56627600613411) (lf 15906480325) (lf 1657384043480219696)) (node (node (lf 29139004465171) (lf 1523770) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 6376087579) (lf 141304224768221)) (node (lf 10404368998033204142098) (lf 12013854871) (lf 12986944728738600517664) (lf 3326223)) (node (lf 106113677910173) (lf 17114341567) (lf 7047258153) (lf 3227973))) (node (node (node (lf 24740957888517) (lf 123155503644696) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826477860678582280) (lf 14698586323) (lf 111830139851395718072385586)) (node (node (lf 117110136283283) (lf 2080894) (lf 117110136283283) (lf 117110136283283)) (lf 3288703017) (lf 68725718605853) (lf 14093884496544902529086)) (node (lf 121508719730843) (lf 11585104749883086422042) (lf 15772459235) (lf 3277083)) (node (lf 8265006124671624741008) (lf 1441187619047669808) (lf 16040943787) (lf 3424597))) (node (node (node (lf 11678236816) (lf 139648446742556) (lf 11678236816) (lf 11678236816)) (lf 10994520702001000833058) (lf 121510599237781) (lf 17181769944)) (node (lf 7822230220957885309060) (lf 864788446912544912) (lf 139103053766813) (lf 17249067233)) (node (lf 4228112411) (lf 103916399599773) (lf 125909316706469) (lf 3457321)) (node (lf 55528357404707) (lf 1459221259950268420) (lf 68726792429613) (lf 3375461)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 6241787981) (lf 140203773452463)) (node (node (lf 1812127763) (lf 138550008840236) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 15101272277) (lf 17114816731)) (node (lf 119307280507029) (lf 11363716797751741530148) (lf 15101321435) (lf 3547567)) (node (lf 18143888220177) (lf 69823350956079) (lf 131407277777095) (lf 3244351))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 11342766243) (lf 15906480269) (lf 958547)) (node (node (lf 29138736029701) (lf 1572928) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 14832853203) (lf 141304224653501)) (node (lf 102814874558611) (lf 11946737814) (lf 141302345490653) (lf 3211543)) (node (lf 88521223381137) (lf 12819325087) (lf 128108541542568) (lf 3342663))) (node (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824393) (lf 1744981) (lf 1859795)) (node (node (lf 99516071190661) (lf 138552693194836) (lf 99516071190661) (lf 99516071190661)) (lf 4362477609) (lf 68725987057741) (lf 141304358985951)) (node (lf 6936696433977169445004) (lf 9224227824150620029098) (lf 15772442787) (lf 3490077)) (node (lf 2886000675) (lf 1441187618644951072) (lf 7315742821) (lf 3490139))) (node (node (node (lf 3288473613) (lf 105564391079976) (lf 3288473613) (lf 3288473613)) (lf 102815948431523) (lf 990910679573217428) (lf 17181769944)) (node (lf 10268893331) (lf 3557187619) (lf 139103322218701) (lf 141304224555201)) (node (lf 6375858207) (lf 106115557138589) (lf 130307497435301) (lf 3309867)) (node (lf 55528357437477) (lf 125908377182341) (lf 130307900350637) (lf 3506533)))) (node (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (lf 125905424130181) (lf 7315497029) (lf 139654017630382)) (node (node (lf 14161191059) (lf 1474612) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 15101272217) (lf 2072701)) (node (lf 972865490711134344) (lf 11363716797751741415444) (lf 140202833862815) (lf 3227913)) (node (lf 53328528777233) (lf 11732696719620923834398) (lf 1071984270166999206) (lf 3375425))) (node (node (node (lf 1188972292932182020) (lf 85772107743256) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 127005338427555) (lf 5436448785) (lf 974931)) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (lf 8781505959783715651750) (lf 14967070875) (lf 1153060609606910140)) (node (lf 981871590655615122) (lf 35737953542169) (lf 8302034753247350751392) (lf 3408153)) (node (lf 123708011454621) (lf 17114325151) (lf 7449960491) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 102762089264516544363790356) (lf 8389566565)) (node (node (lf 117108525670533) (lf 138553498501216) (lf 117108525670533) (lf 117108525670533)) (lf 97318524526761) (lf 68725718556701) (lf 1153061709118554334)) (node (lf 8117414155484147122316) (lf 9224227823600260169882) (lf 107598678076773038304280644) (lf 3277089)) (node (lf 15235063971) (lf 1153027620231151792) (lf 68726792478765) (lf 3318163))) (node (node (node (lf 5435957257) (lf 125355600674856) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 14967054547) (lf 8389615707)) (node (lf 10671546515) (lf 1482931) (lf 139103053717661) (lf 3187075)) (node (lf 14966595743) (lf 139101174472861) (lf 1062975421309026468) (lf 3522861)) (node (lf 29140078338053) (lf 125358554259588) (lf 130307497500845) (lf 3457383))))) (node (node (node (node (node (lf 141839281831940) (lf 3244399) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 181426532859980) (lf 8523735147)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (lf 103915460059301) (lf 122060287918278) (lf 8255266875)) (node (lf 48930482233353) (lf 1466531) (lf 9298167940976408625308) (lf 3293443)) (node (lf 14966579351) (lf 9298023808194401697964) (lf 108203214782563847118798918) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 14832771277) (lf 1657385143260479536)) (node (node (lf 15944596496403) (lf 138550545711156) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 1794139) (lf 14020088513050675347548)) (node (lf 50031738724379) (lf 846776247694688404) (lf 53332690051153) (lf 3211535)) (node (lf 53330676293649) (lf 140200686117051) (lf 7047274597) (lf 3522881))) (node (node (node (lf 83572548509828) (lf 105563317338136) (lf 83572548509828) (lf 83572548509828)) (lf 57727649128487) (lf 6107603027) (lf 811091)) (node (node (lf 117108257235091) (lf 1867876) (lf 117108257235091) (lf 117108257235091)) (lf 4362477615) (lf 53332555816989) (lf 69826975096895)) (node (lf 88521223397525) (lf 11585104751532957909034) (lf 6778806307) (lf 3162395)) (node (lf 8264866511433774596240) (lf 35738356162593) (lf 15906726059) (lf 3260753))) (node (node (node (lf 1302673) (lf 125354795368476) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 121510330785989) (lf 7852433461)) (node (node (lf 7822230220957885309074) (lf 138553901154406) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751766673) (lf 139103322218715) (lf 17249067261)) (node (lf 4228128799) (lf 103916399665325) (lf 130307766132963) (lf 3309863)) (node (lf 29139809902627) (lf 55531042086981) (lf 8389500973) (lf 3490145)))) (node (node (node (node (lf 10872832132) (lf 3408241) (lf 10872832132) (lf 10872832132)) (lf 125905692565667) (lf 15705260236) (lf 13503584176538450182190)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 122059885166742) (lf 16980599003)) (node (lf 84628054252196339615170568) (lf 1482805) (lf 69825498701855) (lf 3449251)) (node (lf 35736342749213) (lf 35738356244527) (lf 108203214782563847118569510) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 13758931085) (lf 974965)) (node (node (lf 46732801122323) (lf 123157785346106) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 6107586587) (lf 141304224768189)) (node (lf 10404369013426501148690) (lf 12819161239) (lf 12986944728738600452128) (lf 3358995)) (node (lf 106113677910169) (lf 140200686117039) (lf 15638257893) (lf 3293509))) (node (node (node (lf 42334217805837) (lf 125354526933016) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826477860678565896) (lf 14295916691) (lf 2056419)) (node (node (lf 86321931657349) (lf 123159530176596) (lf 86321931657349) (lf 86321931657349)) (lf 4362477613) (lf 53332555767885) (lf 14093884496544902398014)) (node (lf 103914654638229) (lf 105015911211163) (lf 15369789603) (lf 3326235)) (node (lf 8265006124671490523280) (lf 1441187619047669792) (lf 15772442795) (lf 3490133))) (node (node (node (lf 1187857) (lf 94569274638376) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 119311307415701) (lf 2097384)) (node (lf 1237015) (lf 864788446912512144) (lf 123709890928845) (lf 17249067201)) (node (lf 6375596059) (lf 139100906021037) (lf 130307766132933) (lf 3522857)) (node (lf 55528894275619) (lf 125908377247941) (lf 59930162339885) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 7315529805) (lf 139654017663206)) (node (node (lf 82814444134824463330082835) (lf 139649520484396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 1777877) (lf 17114816699)) (node (lf 88520954929289) (lf 11363716797751741530132) (lf 140202833862875) (lf 3383707)) (node (lf 35736342732825) (lf 69823350956063) (lf 131407277777063) (lf 3277119))) (node (node (node (lf 13745036271621) (lf 3408255) (lf 13745036271621) (lf 13745036271621)) (lf 127004935774371) (lf 8707854109071898083468) (lf 958515)) (node (node (lf 46730922074117) (lf 116561118134336) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 16846135515) (lf 141304224522429)) (node (lf 120407060603027) (lf 12752044182) (lf 141302345490593) (lf 3227927)) (node (lf 106113677893785) (lf 17114325179) (lf 1925227) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289447) (lf 48933972254741) (lf 1859763)) (node (node (lf 117108257235077) (lf 139652204838996) (lf 117108257235077) (lf 117108257235077)) (lf 3288670225) (lf 53332555702301) (lf 141304358985919)) (node (lf 8117288054694580748428) (lf 9224227824150620029082) (lf 1053968771944571042) (lf 3522845)) (node (lf 87650737709102135901454371) (lf 141300197744817) (lf 8389501035) (lf 3277149))) (node (node (node (lf 5435957261) (lf 1376296) (lf 5435957261) (lf 5435957261)) (lf 129205167038635) (lf 972894631594852500) (lf 2056315)) (node (lf 10671562903) (lf 3557187603) (lf 139103322218653) (lf 17248821441)) (node (lf 10805829787) (lf 139101174472885) (lf 1062977070778040516) (lf 3391789)) (node (lf 29139809902597) (lf 125358554316997) (lf 139104127639725) (lf 3539301)))) (node (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 5167947789) (lf 7449976937)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 1777817) (lf 14020088513050675347548)) (node (lf 972865490711117960) (lf 103915996881045) (lf 17114587355) (lf 3178765)) (node (lf 53330676293661) (lf 11732696719070832476190) (lf 1044962122311188646) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (lf 15503515811) (lf 6510223377) (lf 974899)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 9224371956933029675162) (lf 1153060609606779068)) (node (lf 981886983952621714) (lf 31339638497305) (lf 9445746397716005191840) (lf 3424537)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 7181459499) (lf 3342667))) (node (node (node (lf 253969) (lf 105563585773596) (lf 253969) (lf 253969)) (lf 1044928033423917192) (lf 102762974726248130400632852) (lf 8389566549)) (node (node (lf 117110136348821) (lf 139653010145376) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 68725718491165) (lf 1153061709118554302)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 107598678076773038304280612) (lf 3359011)) (node (lf 11476983971) (lf 1153027620231151776) (lf 8389501029) (lf 3342687))) (node (node (node (lf 3288604689) (lf 126455112319016) (lf 3288604689) (lf 3288604689)) (lf 11068532859376786292772) (lf 14564352199) (lf 8389615675)) (node (lf 1237139) (lf 12550840499) (lf 139103053652125) (lf 3195139)) (node (lf 10671579287) (lf 103915996946589) (lf 1062977070777794724) (lf 3178801)) (node (lf 55528894341157) (lf 1630279) (lf 139104127393965) (lf 3359083))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 99517145063587) (lf 1794253) (lf 8523735143)) (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 122060287918230) (lf 8255135803)) (node (lf 84626873552489231146975240) (lf 1466515) (lf 1826911) (lf 3326211)) (node (lf 14966841503) (lf 9298023808194401632412) (lf 108203214782563847118798886) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 15906513101) (lf 1657385143260282928)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 6376104027) (lf 1711436585663037532)) (node (lf 50031738740763) (lf 103366241058964) (lf 53332690018385) (lf 3244303)) (node (lf 87046200935750735069642768) (lf 12953575599) (lf 57731273498665) (lf 3547567))) (node (node (node (lf 92368641532036) (lf 1245208) (lf 92368641532036) (lf 92368641532036)) (lf 26940786647049) (lf 5704933395) (lf 811059)) (node (node (lf 99516339626131) (lf 1884262) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 68725718605909) (lf 69826438225983)) (node (lf 121506840682651) (lf 11585104751532957909018) (lf 7181492323) (lf 3195163)) (node (lf 8265006124671624773784) (lf 35737953509409) (lf 16040943843) (lf 3342673))) (node (node (node (lf 1433745) (lf 126454307012636) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 121510330785941) (lf 8523800679)) (node (node (lf 7822230218758660702340) (lf 139654889193596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751733905) (lf 139103053766869) (lf 141304359002337)) (node (lf 6375612447) (lf 103916399665309) (lf 128108474425541) (lf 3408169)) (node (lf 55528088969251) (lf 55531042021381) (lf 7315497005) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 1679437) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 125355869110316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 1777753) (lf 16980598971)) (node (lf 84628054252200188107210760) (lf 31339638464533) (lf 1576312652513886238) (lf 3482023)) (node (lf 35736342749209) (lf 35738356244511) (lf 128108608643271) (lf 3440955))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 1324083581899038754) (lf 15906611405) (lf 1007733)) (node (node (lf 29139004497941) (lf 125356808634426) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 104576584825608357357961242) (lf 139105067180253)) (node (lf 87421711769747) (lf 12752142502) (lf 12986944728738332016672) (lf 3490067)) (node (lf 123705863954585) (lf 140200686117023) (lf 15638257833) (lf 3211591))) (node (node (node (lf 9887797112474236461060) (lf 126454038577176) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 92919941079177) (lf 1794259) (lf 2056403)) (node (node (lf 99516339658901) (lf 125358553464916) (lf 99516339658901) (lf 99516339658901)) (lf 3288702993) (lf 68725987057749) (lf 14093884496544365527102)) (node (lf 121506840682645) (lf 138001528610971) (lf 15772475619) (lf 3391773)) (node (lf 1335331) (lf 1441187619047604256) (lf 9224444023324234498218) (lf 3539285))) (node (node (node (lf 1140957193) (lf 98967321215016) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318601250) (lf 121510330671253) (lf 2097368)) (node (lf 17044108140563) (lf 1466419) (lf 139103322218709) (lf 17249050849)) (node (lf 4228112407) (lf 139100906021021) (lf 130307766132901) (lf 3162411)) (node (lf 29140078370853) (lf 117111747289221) (lf 68726792233005) (lf 3424613)))) (node (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (lf 99517145063557) (lf 5436448781) (lf 131407344877742)) (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 14564368537) (lf 16846250171)) (node (lf 972865490711134356) (lf 93091568007182266614972436) (lf 17114603743) (lf 3178761)) (node (lf 53328528777241) (lf 69823216705583) (lf 128108608413863) (lf 3326271))) (node (node (node (lf 22541666164741) (lf 3473791) (lf 22541666164741) (lf 22541666164741)) (lf 11745435815) (lf 1712209) (lf 1007735)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 14832853147) (lf 139104127525053)) (node (lf 120409073885339) (lf 104465551376534) (lf 123709890961569) (lf 3277079)) (node (lf 123705863938201) (lf 140200551866543) (lf 7449976939) (lf 3195211))) (node (node (node (lf 112711552868493) (lf 94568469331996) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402121) (lf 51132995510293) (lf 1728691)) (node (node (lf 117110136316053) (lf 125359358771296) (lf 117110136316053) (lf 117110136316053)) (lf 4362477585) (lf 68725987057693) (lf 141304358887615)) (node (lf 8117414157133615939732) (lf 9224227824150619963546) (lf 1876069) (lf 3178785)) (node (lf 11208532131) (lf 141300197744801) (lf 68726792478821) (lf 3211615))) (node (node (node (lf 2214731785) (lf 116559507521576) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 990909030104334484) (lf 8523849851)) (node (lf 10671562903) (lf 3959840803) (lf 139103053717709) (lf 1157564759124213952)) (node (lf 10805829783) (lf 106115557073053) (lf 1062977070778040484) (lf 3440941)) (node (lf 55528894308389) (lf 116561924366468) (lf 139104127590605) (lf 3359079)))) (node (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 7315628109) (lf 7449747505)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 3154468903) (lf 15101272277) (lf 1711436586065756268)) (node (lf 1269787) (lf 103366241173668) (lf 17114587295) (lf 3195149)) (node (lf 35736342700049) (lf 12953575611) (lf 1071984270166769830) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 94568200896536) (lf 92918464454789) (lf 92918464454789)) (lf 15503581351) (lf 1513262256791060496) (lf 1007715)) (node (node (lf 46732801122309) (lf 139650862661696) (lf 46732801122309) (lf 46732801122309)) (lf 3288719405) (lf 1810525) (lf 1139548160517701820)) (node (lf 1286173) (lf 35737953443865) (lf 9445746396616225063072) (lf 3473689)) (node (lf 123705863905425) (lf 1581121) (lf 109412288176133265261609002) (lf 3178833))) (node (node (node (lf 385041) (lf 1277980) (lf 385041) (lf 385041)) (lf 1044931881915957384) (lf 102762974708232082422267924) (lf 8389566517)) (node (node (lf 117110136283269) (lf 126459138850916) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783081) (lf 105180088500219139439820828) (lf 1153061709118423230)) (node (lf 1302559) (lf 106115557187757) (lf 107598382910851810972958756) (lf 3309861)) (node (lf 15235080355) (lf 1153027620231053472) (lf 7315693645) (lf 3375457))) (node (node (node (lf 5436088337) (lf 138549740404776) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786292748) (lf 14564352151) (lf 8523833451)) (node (lf 1302679) (lf 12148170915) (lf 8265136760400524181660) (lf 3227907)) (node (lf 12819095707) (lf 139100905971885) (lf 1892455) (lf 3375413)) (node (lf 55528357404677) (lf 2670663) (lf 1067481769849749676) (lf 3391851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135621c84d50a61 0x116e22d863308c5 0x118e10382170019 0x18ce34886930819) (w 0xd361b5834d0521 0x1df6391881f0ef9 0x1a7a474c8270f01 0x1c343c148eb8cfa)) (q (w 0x1bfc40d87b891db 0x1032477c005080a 0x1f22272c4e509e6 0x23ce3ce88f1904e) (w 0x23d627384f70819 0x1fc23d2c7130f49 0x23e63c288f79026 0x1c0437f48fb8aba))) (q (q (w 0x1c84380c0050dff 0x504028812311fb 0x208439248ff8286 0x240600280630dfa) (w 0x1552481c81d0f3d 0x1274337490583b6 0x242607e8332920f 0x3412080970665)) (q (w 0x243641987f69217 0x1284337490f8fd6 0x244e24a866e9223 0x1e7448ac8271049) (w 0x24661e686a1122f 0xf3248dc8270f39 0x68c48c491d922e 0xa440ec82789233)))) (q (q (q (w 0xbc418a491f852a 0x248e38887cc9243 0xc4a492c8ed1051 0x7bc189492783fa) (w 0x24ae26b852a9253 0x1caa496c05500d5 0x1ecc384c0630e12 0x1c8c40f87168e57)) (q (w 0x15da38bc0630076 0x2054325492f83c6 0x24c60df806a902b 0x32499c4db0d41) (w 0x11342394935805a 0x248c3c340c5818a 0x24e6413873a926f 0x112424247818f02))) (q (q (w 0x1e2638987889277 0x20cc3cd493d862a 0x25062258658927f 0x23024a1c3ed0ae9) (w 0x251e3328945892a 0x10324a4c4950ce1 0x23cc22d49439286 0x68c19f84d10792)) (q (w 0x31c169884710be 0x123c00688750186 0xe4410c820f07c6 0x15d433880a30056) (w 0x230c45988ab0aee 0x1a3c35488cb0642 0x1b9435686ef0de2 0x197433288c91136))))) (q (q (q (q (w 0x193433689491182 0xae430c48f38ca2 0xcbc2ce859f0a9e 0x23024a5c2fb0472) (w 0x25362d186611292 0xc9c18082ff1269 0x15e42bb86b3063e 0x24d627d86be8d67)) (q (w 0x324a7c4490cb1 0xf4a4a8c20f0446 0x181c3124953832a 0x157c2f0888892ab) (w 0xab415983e30522 0xef423881e3085a 0x1aa4355831f081a 0x1ab4345868d0d1e))) (q (q (w 0x165c2c7832f0cb2 0x141c243848501fe 0x1bc433088c10c62 0xbec338894d0dca) (w 0x19624a6c6631136 0x22ac2c889578d1e 0x1b341c58391065e 0x19c42d982fb129a)) (q (w 0x198c44d862f0c5a 0x1bc445986e51196 0x1e6c38a8831118a 0x25663ce870b0fda) (w 0x25624adc2fb0661 0x231433088c1092a 0x21d4169833f07a6 0x22cc37788c30346)))) (q (q (q (w 0x17342aa49598de2 0x1a3c1b483530cb2 0xcbc45582390466 0x173617d838b0722) (w 0xc7c19080cb08c5 0x231c24a894c92bb 0x1fb436586cd0c0e 0x1e7438a870b1062)) (q (w 0x222416683cf0f36 0xbec2e6895d06fe 0x198c44d862f0c5a 0x1b9446586611182) (w 0x22cc37788c30346 0x17364ac88c50de2 0x13dc1fc802f064d 0x35c23984750d6a))) (q (q (w 0x1734423494d8942 0x2304331889b129a 0xf422e6c8c50cc2 0x20cc418494d867e) (w 0x230422485cc92b3 0x25422e6c8c50cc2 0x195c190831f0136 0xb340ce83ce92bb)) (q (w 0xdfc1c0888910be 0xc044a8495f92ba 0x15da4b0c321064e 0x3e424449638b62) (w 0x19c42d6840112cb 0x230424e89678892 0x25924b4c5cd0cca 0x20c438a879b12be)))))) (q (q (q (q (q (w 0x100446386070d96 0x18b424e86710b5a 0x25a444d85cd0c5e 0x25a637288ca92bf) (w 0x22cc37788c312be 0x3e4198495f8de2 0x22ac4b6c30312d7 0x1b94465896f8722)) (q (w 0x1bc4459895f0716 0x1c543cd83d292bf 0x181c16985870fee 0x16b42d888c710ea) (w 0x2524318862d0b46 0x23041c5832f0452 0x1fde19d81a30cca 0xf4449fc93f1061))) (q (q (w 0x21d430382d30d96 0x18b42d685b1118e 0xc0c45549718c5e 0x68c4b883910fee) (w 0x251c33847f78676 0x232c46188b30fee 0x173437286ef0de2 0x25423fbc95f108e)) (q (w 0xc8418f83550132 0xe44455868f06d2 0x24fc36549478716 0x25d630383cf12e7) (w 0x152444488c7059a 0x18b418f86b306fe 0x1bbc46181a30c5e 0x226c4a3895f108e)))) (q (q (q (w 0x1962359c5cd0fee 0x231c2a4845111e6 0x1c5441886cb0c0e 0xcfc16983cb0f36) (w 0x1acc10c895110ea 0x18bc31682fb128e 0x211c3fb889b0b9a 0xbec4a346b392be)) (q (w 0x21d419f89708e2b 0x1acc46185b10346 0x1c544af88470dde 0x17362e687f71136) (w 0xdfc1e982cd1111 0x17362e689688d67 0x1c5618080cb0641 0x17343fbc6f11165))) (q (q (w 0x15e433484748b9b 0xbfc00683f301be 0x20c632a86570602 0x1b24479c9591015) (w 0xdc444449478c4a 0xb4c16588b312bf 0x25e648a880c92ef 0x135c2f286250d46)) (q (w 0x232c46188890c0e 0x25ee37686f506e2 0x121446586d30cb1 0x230431286070892) (w 0x100433485a30cba 0x196c46285ad118e 0x25c24bec5cd1192 0x18cc45588cb0722))))) (q (q (q (q (w 0x11a41f683650cb2 0x17442f2857b1112 0x1e84387881112fa 0x22cc0ca833f07a6) (w 0x231c43a897712f6 0x18bc2d185ad0b62 0x217c06b8847063e 0x37c006854d01ba)) (q (w 0x226c41883230196 0x231432e88c10cbe 0x25c62e688c90cb6 0x25c42bc846d0ce1) (w 0x32c06f800d0a9a 0x197c44d88310646 0x196c462865d1182 0x1222418c5cd1192))) (q (q (w 0x209c3f049718892 0x25de2958825904a 0x1734464865d1289 0x128433849458ce2) (w 0x19a42b8847492f7 0x25f63f387e48ae3 0x2606295897f8f46 0x25124c1c49508e9)) (q (w 0x2544065844d0ae2 0x2304418865f1136 0x232432d88c50cba 0x245c1e945cd8b9a) (w 0x25162d6866c9063 0x11ca4c2c4ef08e5 0x1a2435d4987892a 0x262e27d86bc9313)))) (q (q (q (w 0x11ca4c2c49f1309 0x1734489498d89e2 0x26462058502931f 0x1c944c9c8210f6d) (w 0x180c4cac063080a 0x159432c49978c12 0x266e2e6866e9333 0x15bc4cec2fb063d)) (q (w 0x197446485cd0d76 0x267e4608661118a 0x1b243efc9590fbd 0x65c24685070a56) (w 0x211c25f84e51186 0x31c06186c110be 0x25442b78607012e 0x1a24345831f1196))) (q (q (w 0x18bc316899f0ca2 0x123c32e88c90b9a 0x230433088c512ba 0x19b420088c712c2) (w 0x198446285cd128a 0x25764cd898f1182 0x103417d844f0cb1 0x23242f885f70aca)) (q (w 0x23142e6866d0cba 0x15964c788c10cc2 0x3c43d4881f0e61 0x484091804b07d6) (w 0x50c22d810b09aa 0x1f2439e87e50282 0x1c2c38687110e9e 0x1acc3ce879f0f46))))))) (q (q (q (q (q (q (w 0x127442380b1067e 0xdfc44484e51186 0xe0442f83751166 0x123c4ae83691156) (w 0x231433685b110ea 0x159435c84bf0cc2 0x230432e88c90b9a 0x126427f44d5931e)) (q (w 0x211a272c4090816 0x139424e84d5032a 0xe0442f83751166 0x17342b286b912ba) (w 0x263c460865d1192 0x139625188c289ab 0x15960ca819d108e 0x1a24465839112e9))) (q (q (w 0x16c443a82c709aa 0x18b44a2866d118e 0x198446285cd0c5e 0xda4455837f1112) (w 0x22cc1c0885f0aca 0x1974464895d06ea 0x19aa26ac98f1182 0x135433745658b5a)) (q (w 0x1bac46a44d58b9a 0x20743f746b3919a 0x1cc622680a08e17 0x1f9644d82191189) (w 0x1e723b8c8210ee1 0x257618887ef91d2 0x1fb24b0c5f90d75 0x30c190491b9236)))) (q (q (q (w 0xdd419049758602 0x1dd64138774931f 0x1ccc3a3c8210e8d 0x267e26d86a49337) (w 0x11ca4d0c4d70285 0xbfc18f49a38896 0x269e103831e934b 0x20343f6c8270fd9)) (q (w 0x26ae16f806a9353 0x26b614087751019 0x20ac3bcc8130ef1 0x1d563898754935f) (w 0x97a4d8c70f0f09 0x1aa4d9c2df046e 0x26de15689b582f2 0xcd24dcc7e71059))) (q (q (w 0x1aa4ddc237074e 0x23e42b043a38746 0x26fe1d586dc937b 0x270611983050665) (w 0x1a7a4e1c8131055 0x1a824d7c281135e 0x19f435049c58c82 0x19dc2f5869e938f)) (q (w 0x272e34a835a9393 0x27363318665119d 0xc7a4e7c6890d71 0x10a435c49d186fe) (w 0xeec19849d38856 0x14fc0bd81c293ab 0x1fbc18d41c38a72 0x209c3a749d787a6))))) (q (q (q (q (w 0x276610589d08e9f 0x1aa4edc7ef07a5 0x198445049dd8566 0x234a4e6c9cd113a) (w 0x275a4efc6650cbe 0x1b9433549e18cbe 0x279649b845e93c7 0xcc24f3c23700d5)) (q (w 0x133c29849e9873e 0x27b64ac882293d7 0x1a2c4f7c68d0819 0x27ce1da833093e3) (w 0x27724fac2db00d5 0x27761aa835902f2 0xe841d149f782ea 0x1a3c34a88e68747))) (q (q (w 0x13ec224847293f3 0x27f6139835893f7 0x1b9c4ffc5170dbd 0xf4c31a895c9403) (w 0x1b9435e495d93ae 0x1c46388875293af 0xd523a9c3b106a5 0x1edc2024a0386ca)) (q (w 0x281637489888f6f 0x188a503c5d10501 0x131c2304a098c0e 0x9c43a94a0b888a) (w 0x4c41d983548ea7 0x1a82506c75300d6 0x110c2434a0f8c86 0x1f2e40e87ca9423)))) (q (q (q (w 0xabc12f4a139052 0x23e41894a15856e 0x285e31f86430ac2 0x1b3a50cc6830689) (w 0x1482367c6d10c6e 0x156a25dc1810976 0x7322dcc5b70b72 0x20a20e3c1c700ca)) (q (w 0x249434f41cd903a 0x286e17883190da3 0x18aa50ec6770d3d 0x1bf250fc2d7087a) (w 0x15042ae4a219042 0x289617883129447 0x289e37d87b50809 0xabe04582af00d5))) (q (q (w 0x11c2514c5c90cb1 0x6241e64a2b8896 0x144c2278484945b 0x86c1f985788a27) (w 0x28c61f6840c945f 0x28ce238868b0d1a 0x11da51ac3750d79 0x193c5194a378896)) (q (w 0x28e6045806a9467 0x201c3ca4a3b82f6 0x28f6031839d0e52 0x1c8c37d87bf087d) (w 0xbf418f46fb80c6 0xf7a520c35d147f 0xc4a521c1bd05ce 0xe7c1aa4a458cbe)))))) (q (q (q (q (q (w 0x2dc18d4a478606 0x139c51b4a498cca 0x1ed440f871c946f 0x10e421e8405009e) (w 0x68c418869e8f6b 0x272632d89c89497 0x29362ae863f0d3d 0xcca527c9170795)) (q (w 0x6bc4984a5181f2 0x10ac01283f6835f 0x86c12e85770af2 0xbc44944931945e) (w 0x1a9431f855c94a7 0x1c3438788290fe2 0x1cf2386c7830f0a 0x42c1e48a559206))) (q (q (w 0xcbc076838b14af 0x1f9c3a04a598666 0x29760be813c94b7 0x1c0e20287030f75) (w 0x7c412647bb8faa 0x297e1f6857a83e3 0x15da530c233065d 0x45412c4a638bee)) (q (w 0x299605b845e822b 0x16742cc82b70c31 0xde437886c094cf 0x29ae251866e94d3) (w 0xcba536c4990cd5 0x16c43364a6f8716 0xe2c114832e94e3 0x29d63778a6a94e7)))) (q (q (q (w 0x19c253bc5e10ab9 0x27452e4a79893a 0x12440d1810a813b 0x29ee114824894bb) (w 0x1a2c344864d14cd 0x1f2649c87c894fb 0xf3249cc0670779 0x1ee42024a7f832a)) (q (w 0x19b435683208f73 0x240c3b44a818ca2 0x2a0e37788dc9207 0x1da24bfc97f0a61) (w 0x240c1264769903a 0x29de3228a769207 0x242c19982b50661 0x242e328800b012e))) (q (q (w 0x232a542c6f10cd9 0x8e41974a878d12 0x1c3e387876a9513 0x11c2545c05b0525) (w 0x2a36327853f0846 0xc82547c1a311b9 0x23e418c4a9181ba 0x2a562a085849527)) (q (w 0x157254bc0ed0661 0x1c940314a999526 0x2a6e24f866e8e4b 0x1cf2389c7130e85) (w 0x177434f473d903a 0x1d0240ec65b0e87 0xdc418f47419372 0x1fc64e187f0953b))))) (q (q (q (q (w 0xb6616c877d00c5 0x1df617282dd00d5 0x1a7c4e1c9790c55 0x2a8624c866e953f) (w 0x284c22e4aa38dea 0x2a9e32e86a5154b 0x11723b5c9b10ed5 0x2aa618b89b18c92)) (q (w 0x1172555c33b0635 0x133c22e4aad8c82 0x1fc42ae4aaf8cba 0x190c32386a51563) (w 0x1f8c2984ab38cb6 0xc8c32b8474956b 0x291e34b8a46956f 0xccc19882b51369))) (q (q (w 0x29963328a64936b 0x1e0608887810629 0x2ae617e83650649 0x1e0624880b70f01) (w 0x11d2507c635141d 0x1ef42024abb8892 0x2af626b86a08f7b 0x24dc22e4abf8cfa)) (q (w 0x1e02561c3151583 0xb841ed47818cca 0x122c2278520958b 0x206c38d4ac78912) (w 0x1eae40d87aa8e37 0x1be640f86f90009 0x2b2602a81b302b9 0xc62565c6770d99)))) (q (q (q (w 0x9cc0f04acd85e2 0x814139828c959f 0x1e0c0e686a095a3 0x2b0a3c1c315039b) (w 0x1402569c63d0c76 0x1162280c505080e 0x1a9a282c6a10c82 0x1aa3e6c7cd1372)) (q (w 0x185a4dcc3b90776 0x19442e4832f0472 0x26aa2e4c6e10dbe 0x7bc43d4ad585ce) (w 0xe9c0354ad783fa 0x12c424243a98752 0x180436544b38966 0x73633b81cc95b3))) (q (q (w 0x45a56dc237065d 0x3d44f34add81f2 0x9224f3c331065e 0x54a56fc3170ed6) (w 0x12dc1aa4ae180aa 0x7dc4474ae3896a 0xd5c328835095cb 0xd5e403872886a3)) (q (w 0x122a394c6770d41 0x1e0a573c0f70a32 0x1b723c1c65f017a 0x207c3ab4ae98c1e) (w 0x1b72575c0630e46 0xd4a576c6970b82 0xc0c577c69704ea 0x2bbe1b58aee95e3)))))))) (q (q (q (q (q (q (q (w 0x3e42454af38606 0x2a9655286a095eb 0x2bde35089250635 0x10c621784310521) (w 0x1b7a4d8c9b10629 0x3a257cc4b50962 0x194436f40e98012 0x2bf607f833095f7)) (q (w 0x4ac00286ff0e91 0x1d2634b83528dff 0xd2a57fc27306a5 0x20cc40a434b8256) (w 0x2c0607e8330902b 0x26da581c6470ab9 0x20cc3c649b78116 0x1e463d387908f1b))) (q (q (w 0x12582c03f04b1 0x264c3eb46fd8dfa 0x7d43804405880a 0x1b8a4c9c2f505e6) (w 0x136c3c14b078d2a 0x1451087328f07 0xd5e1ab80628e67 0x161a510caad0d41)) (q (w 0x2c2e3038b098a82 0x2c1a4ecc2ff13b1 0x19745054b07876a 0x1d4e18187529417) (w 0x271a586c65f1241 0x197c5664b0f8cbe 0x2c4632d8926959b 0x2a32589c3030661)))) (q (q (q (w 0x197c50d4a8d89da 0x285e3178a169437 0x2b4a386c65b0e19 0xc0c5064ad38c5a) (w 0x1c1e3838004941b 0x18a002c7050009 0x1c8c03147058e4e 0x1c8e397809480c7)) (q (w 0x75204ac72d0129 0x1f4c25741d58eba 0x12be3e884ae8e4f 0x16fa396c7ff0b7d) (w 0x1ff42df472f9002 0x1d7640b864a8b7f 0x252325c8190c95 0x20cc0ea40959066))) (q (q (w 0x12be41984ae83ab 0x1fea2dfc8330b7d 0x204c40847d19026 0x1cbe409872e8fa7) (w 0x1c9a391c7e70e45 0x209c39647278fce 0x1d76413875c8e5b 0x1db23bdc7a70ef5)) (q (w 0x207c3a2476d8f4e 0x1dbe40f876e8e8b 0x1c7a031c81f00c5 0x208437e471f9042) (w 0x1e9e41087b68dfb 0x1cd23d8c81b0f61 0x206c3b147359036 0x1ede40387c48ec7))))) (q (q (q (q (w 0x123d6c7db0f59 0x1e6439c40058fb6 0x1d363cc874c8e73 0x1e5a3c5c7990f15) (w 0x1e6438347978f32 0x1e6633e8a1a8e0f 0x10323e2c36b1419 0x4e400647db84ea)) (q (w 0x1f9c18583588fcf 0x11da3fdc699001a 0x193c23a47fd8cae 0x200618483588fff) (w 0x1fee25b86990ff6 0xe8c035813106a1 0x20462ee887a900f 0xd7c16e82e5100d))) (q (q (w 0x205e01f808e9027 0xed440cc69506a5 0xecc1a8481b8606 0x1f9c1aa481f8262) (w 0xbd438047e78d32 0xa1c018482185e6 0xc2400642898512 0xed44e548278616)) (q (w 0x152c32c48338606 0x12f634c84bc9397 0x1d2613987490819 0xf643be80f51625) (w 0x27d2506c39f06be 0x153c2e749f585c6 0x17544ca460f8c1e 0x193c2394a1b858a)))) (q (q (q (w 0xdac02a828c962b 0x135c0ce8140962f 0xba603282e89633 0x18aa52aca550221) (w 0x1cf455a4b1b8596 0x2c761328900956b 0x1a2c34685fd0819 0x284258fc6bd0d82)) (q (w 0x14ac22e80ed0a0e 0x230c24884d114ba 0x28460ca80b10b9a 0xf2a590c9590d95) (w 0xb4c1e84b23858e 0x2c96591888d0346 0x174429f84370c55 0x1dcc1364b278b46))) (q (q (w 0x10e44ca4773800a 0xc0406383209653 0x2764596c00d1657 0xc7a597c383113e) (w 0xc52598c2ff0416 0x1032599c665016e 0x2cde2fe8b358bea 0x117259cc37f163d)) (q (w 0x1241404b3b888e 0x6840884b3d8592 0x14344ca4b3f8072 0x17443604b418a12) (w 0x199c30386ca9687 0x17041118576968b 0x8fc30c8451001a 0x16742cc8659047a)))))) (q (q (q (q (q (w 0x152437282fb14fa 0x24fc5a24a7d8b5a 0x1a0c1c88b478796 0x130426687bc9693) (w 0x2d36063885e9697 0xf8c22d800d09a2 0x23c42ba80a3005a 0x1e7411e86a91502)) (q (w 0x11f41e883330cb2 0x12441c886710906 0x232c17d8a7d0346 0x1b94377889b1186) (w 0xcfc16985ad0a92 0xef415c859e88fb 0xccc19780ff0906 0x1e7c3b482490452))) (q (q (w 0xe442d5867107a2 0x232c46282fb0346 0xcfc169889b1186 0x29f619f83ca8d53) (w 0x3b419080a314b9 0x8a442f83330702 0x1da44be82491422 0x1e7c3d188f10e7a)) (q (w 0x68c1c883d10f3a 0x226c46188cb05f6 0x1bc435485a30cd2 0xcfc16986e50dde) (w 0x274444446a988fa 0x226c46282fb03e6 0x11f43548a1183c6 0x1b2c49f8a7c88fb)))) (q (q (q (w 0x199c30386830722 0xb4c37288c71196 0x29f63418b448d53 0x15da23ec47d0d51) (w 0x902354c5490b5a 0x11f44234a81856a 0x2c4268845c88fb 0x31c0064b4f8922)) (q (w 0x3fc290848496a3 0x2d564d4862496a7 0x11f6455847d0fed 0x2c940d18b2f10c5) (w 0x2c9619f83d114fe 0x230c19980ed14b9 0x1cf43b482490452 0x28c0158b250f3e))) (q (q (w 0xc840f184990b46 0xcfc4ce866f0cda 0x194454383911136 0x218a592c2d30d7a) (w 0x29da597c1a3032a 0x25145a788c51422 0x231c42f84d51112 0x1fb4478866d0b46)) (q (w 0x266435c4a118f3a 0x2d3c2d98a870886 0x217c26a857f1692 0x1e7447888c31422) (w 0x19b424c8b2f07a6 0xbec1bf83810cde 0x2c9444d833f05a6 0x28460f9855c9333))))) (q (q (q (q (w 0x211a53bc5f10819 0x68c1e949999332 0x26664cc88aa964b 0x38c199809d02b1) (w 0x89c219800b03ae 0x1a342b7802b0bfe 0x1af44ce83210d16 0x10ce33682fb0d82)) (q (w 0x2ce421983751165 0x10ce23e889b1332 0x11f62a085a70ab9 0xf2c1e98391151d) (w 0x266649088e90f3a 0x2a3e1c983950e09 0x221459cc1ef12b9 0xb4c4cc88aa96af))) (q (q (w 0x1bbc05b8665067a 0x2d4c2444b598dca 0x2d665ac87f696a7 0x24825adc7ef0799) (w 0x19344974b5d93b6 0x2d5c2fc86b912ba 0x1264461492f96ba 0x2d7e0d1866b16af)) (q (w 0x2dc332833d125e 0x2572497c2d316b2 0x2d7c5ae88af03ee 0x2dc332833d125e) (w 0x2c9a457c2d316b2 0x180436e89990932 0x2a1c35c85d10c4a 0x1e741e5838b0722)))) (q (q (q (w 0x24843c288e90fa6 0xb4c05b8665067a 0x2d6445788ab0b46 0x24be0f78ae4915f) (w 0x2d6a4ccc7ef0795 0x22ca572c9210722 0xea258fcb1f06f2 0x2c9e1f083dd05ca)) (q (w 0x1c8258fcb59163d 0x3bc3914b5b8f56 0x1c0438484470246 0x99413487b90f7a) (w 0x3be05b82f104ce 0x1c8e11480ed066d 0x1af42e88955150d 0x111432549558d82))) (q (q (w 0x3bc2c085830d0e 0xa0413e8625009a 0x29f22c0c2f10cca 0x1944543832f0716) (w 0x217c2c085d10d72 0xdc01c895506f6 0x93444488b3118e 0x256438787790fa6)) (q (w 0x1e1c3c287890452 0xbc45998adf0efe 0x22ac05b8665067a 0x160633685ad0b46) (w 0x22222c1ca7d1129 0x160a2c0c58103de 0x1dfc1c583ab12b2 0x22441788b3307be))))))) (q (q (q (q (q (q (w 0xaf41658887110a 0x19b419e85ad0b02 0xcca2c0cb59163e 0x168433785838906) (w 0x194431286010b66 0x1b0435e85d10c9a 0x132422e464b8b46 0x191433780ef091e)) (q (w 0x158c2ae827d07ca 0x2314444885f0bc2 0x248c2d180b70cca 0x8a4459864b06f6) (w 0x93401c80370492 0x22ac19e892f0b46 0x1de438787870cda 0xc6c3c287d311ee))) (q (q (w 0x22bc58f8581125e 0xcf433280b716b2 0xb2c44440ef908e 0x211c4578b1f01de) (w 0x9a4513871c81df 0x1326140827d009e 0x1af2077c0ef0865 0x180436e44338702)) (q (w 0x192e1c88a7e8b03 0x2302442c7ef0625 0x23cc31240ef81de 0x16a43038946910f) (w 0x23ce1cc86cc915f 0x251e22284c108b9 0x174e2e985430ab9 0x255630386670d91)))) (q (q (q (w 0x1d8c1184b1f8a0e 0x24841c8899896b3 0xcf4599499985a6 0x2a8446d4b5f85e2) (w 0x3be07788c896c3 0x29f25b1c379164d 0x2dc5724b658722 0x8741934b678cca)) (q (w 0x21d25b5c0d916d3 0xf943d340ef81de 0x1b2a5b6c5d30ac6 0xe5e34183970c16) (w 0x23ce341850d11e5 0x2dbe0b281670d99 0x1d82399c73301e1 0x1f542704b718dfa))) (q (q (w 0x106422f4b738e06 0x104422d441988ba 0xbec19044138826 0x2dde260852a96eb) (w 0x31c5bcc0d90019 0x2dce20c8b7296f7 0x9225bec19d0799 0x14c25bfc22903c6)) (q (w 0x79c2ae419b8336 0x2e0641087b883cf 0x161a5c1c2f11665 0x64c0884b858452) (w 0xb2412641938072 0x2e1e16983ca8593 0x68c1e64b898722 0x2e36401860c9717))))) (q (q (q (q (w 0x174c5b685df0f4d 0x1c8e391824a96db 0x1ef25bfcb7f0b35 0x190434286870832) (w 0xdc0fc824c971f 0x2e4e2a6857a9723 0x7c25cac19f0e09 0x180c2c241f1806e)) (q (w 0x2e660eb832e972f 0x215a0f3c54503cd 0x87c107800d018e 0xbec5ba831f0446) (w 0x13642f1869c9737 0x2e7e5bd8862973b 0x223226fc7bb09bd 0xf4a3ddc86306fa))) (q (q (w 0x2e8e1688ba1833e 0x2a725d2c3010019 0xaa44ca4a9d843e 0x19e433d84d9031e) (w 0x1a7c35383d30796 0x8f42cd4ba79746 0x1dc43924ba98aa2 0x1ee43d883fe9757)) (q (w 0xb041c983ca8f63 0x63c1ca83cc8583 0xd2a5d6c2c1132a 0x156a1a5c649088e) (w 0x5841a34baf8a86 0xbe4223875c9763 0xe3c5d883cc8ebb 0x58c0b8852a9763)))) (q (q (q (w 0x5c62a18a1082c7 0x18925d6cba31759 0x219a5d3c2d3174e 0x1f2c22d4bb396a2) (w 0x24543504bb59052 0xb4c41886a0976f 0x24625dcc67d0346 0x2aba48cc65d099e)) (q (w 0xea41ee4bbb8922 0xeac37683dc977b 0x15743228aae977f 0x267419081e30146) (w 0x2d425e0c65d05f6 0x2674190802b0416 0x1f2c3858bc096a3 0x1974267869d1052))) (q (q (w 0x19742678bb89783 0x10e44cb4bb9867e 0x265e3158625087a 0x62e090818b0281) (w 0xc8a4a9c2d312a5 0x2ed434e4bc385f6 0x2ed632e8491099e 0x2eca5e2cb7910bd)) (q (w 0x215a5d9c86701b2 0x88c1078b2d965a 0xb2c54f4bc7843e 0x82c5cf4bc98bca) (w 0x1eec446899d0642 0x191422c4bcb85f6 0x17ac50844598ab6 0x2d7c4928b0e979b)))))) (q (q (q (q (q (w 0x87c1be899c96bf 0x1a7c4928312979f 0x197c2ee81f717a3 0x1a7c4bc862297a7) (w 0x23dc415869e97ab 0x2f665e685eb17af 0x2e9a5a8c37d16a1 0x23b43e9879d1052)) (q (w 0x7dc524878511d2 0x2e9e19f865d0bba 0x28745edc9790c49 0x2f7e30886dc97bb) (w 0x1a9a42dc37310b5 0xc1c00648319062 0x17640b84be1860a 0x1ffc2148b1482e3))) (q (q (w 0x2c5601683f88fff 0xffa5f1c47108e6 0x161c2c2822d0e56 0x2f9638f87248e57) (w 0x5040a1816b00a2 0x2fa62bf85b297cf 0x27a24f2c9e5062d 0xbec19749e98606)) (q (w 0x2fb601580e297d7 0xc7a5f7c2111339 0x2fc610882fd06ca 0x2fce185813306a9) (w 0x3457fc30915fd 0x544f24bf597e6 0x7453249e58026 0x1cec47488f1062e)))) (q (q (q (w 0x279605989e50222 0x25741e9801314a9 0x1ebc1ff4a558166 0x18ec223858b0dfa) (w 0x2fde3758aa08b17 0x2fe615a82b70db9 0x2e0a49dc4951275 0x2fee19d83cd0fde)) (q (w 0xf3c5fec9170d3d 0x1e825ffc2cd0bca 0xcec3c04c018fa6 0x62408e47818346) (w 0x1a8c4bc86269807 0x301e1f9800c980b 0xf4a604c65708e5 0xbfc60349039206))) (q (q (w 0x301e1918ab70602 0x19ba605c6f10cdd 0x1ad43374c0d8dca 0x1b72607c2fb0642) (w 0x65c0854c118dca 0x305634486589827 0x24ea60bc48f0ce1 0x1f240854c198a0e)) (q (w 0x2a823e4c19508ba 0x1c3c53d4c1b8dde 0x307e4748b32983b 0xf82610c37516e9) (w 0xf6a611c1b905ce 0x2ef41d481ab1356 0x1c07549ab9846 0x68c4a640e581ca))))) (q (q (q (q (w 0x2536478845c81d7 0x2ef634684e70d79 0xc52611c5e10c49 0x168c3364c258fde) (w 0x30a62d7866c984f 0x30ae108837f1339 0x11f21fbc02f07ed 0x10f4594447d83ee)) (q (w 0x30b634086c89653 0x35423a80250231 0x1a06340899481ab 0x2d14367867f1681) (w 0x11242384c2f8c0e 0x30ce0d283d29863 0x1672340c67f0d01 0x30043134c358906))) (q (q (w 0x1c740274c0187a2 0xfdc2ba4c3780c6 0x274261cc6a907ef 0x61c57e4c3b8422) (w 0x122c2448ac70cae 0x30f66128b8a958f 0xf6a56cc95915b1 0x2bec1984c3f8efa)) (q (w 0x31061b8899c95f7 0x1a9a621c0d7156d 0x2f0c0f1855d0fe2 0x311e36c8486988b) (w 0x2a52585c5a51615 0x2a562d286670c0e 0x122c32b86d90661 0x2872624c0f912ca)))) (q (q (q (w 0x312e5a285dd13da 0xc4a626c4990ce1 0x313e3ce864311d2 0xef24a6c94d0fc1) (w 0x167a628c6d70572 0x65c495459f8b5e 0xa342e282789257 0x17161098059052a)) (q (w 0x314e2d8821504b5 0x3156010802b04b9 0x1a8262bc9591595 0x264c18a497792ee) (w 0x18144ca49938636 0x19e434f4c598c16 0xb1450d899518b7 0x316e2ea8c5a98bb))) (q (q (w 0x317e2d486090c51 0xe4c630c3951329 0x158c50b8bd698c7 0x2e9a50bc33903ee) (w 0x12041984ba78b56 0x2ccc3208ac098cb 0x2b0605b8a0f0d42 0x20a43c487cb1361)) (q (w 0x2b0605b8ac1105e 0x4424e1c9c30d4d 0x133c5604ab5956a 0x6ac1d48c3e9583) (w 0x5ec57d4c3f8372 0x7dc5114afb82ee 0x2c0c1894a238bba 0x208405383149607))))))))) (q (q (q (q (q (q (q (q (w 0x1c9438286fd18cf 0x31ae059882098d3 0x11ca636caab0626 0x19ba637c0a3097e) (w 0x1bb44884c718dda 0x30ce1688c3298e7 0x1ee263ac5ad0ce1 0x1a8434f841f0986)) (q (w 0x31e633d86a098ef 0x31ee0da80d1022d 0x2d1263ec5b10ce1 0x181c4434c7f92b2) (w 0x131c4ca4c81968a 0x221e44386ca9907 0x14aa642c0dd1319 0x14aa3efc6cd0fbe))) (q (q (w 0x68c643c491099e 0xc5463786a09913 0x322e37a8a6c98df 0x286e16b85e31435) (w 0x23c426789c51775 0x1fc450e49c5922a 0x323e2d28c80991b 0x1c0c648c7d90a21)) (q (w 0x19e42ed869e9927 0x261e2248986992b 0x325e03d80770a5d 0xf741ed8afb055d) (w 0x1ec3154c998756 0x6ac0354c9b80f2 0x7dc2b14c9d8372 0x32860f68700993f)))) (q (q (q (w 0x161a651c0ab0629 0x121214ec29d0532 0x1d8c3824ca58a2e 0x2040b98704994f) (w 0x32a614d85310a56 0x28c1f189bd0635 0x46a4dec47308e2 0x1ea41f44cab81ea)) (q (w 0x132c63c46f98df2 0x32b655889c898f3 0x125e07c849712e1 0xea403580f50669) (w 0x156a657c2e705be 0x175c34f4cb18c8a 0x29c18b45d78cf2 0x1a72659c1f705ea))) (q (q (w 0x19945614cb5955a 0x269610789a49587 0x32de15982b503c1 0x28e265cc6990819) (w 0x13bc5f1417582ea 0xf2a65dc4490926 0x19c265ec2d30672 0x190c3524cbf8b5e)) (q (w 0x197c47489150626 0x280e17e8a029983 0x330e37283b5070d 0x120c2cf86d71295) (w 0x8e417d8333065e 0x33162d786711852 0x60c15c803f00d5 0x1544199832f001a))))) (q (q (q (q (w 0x16bc2cf859d0caa 0x2bc18a4cc78472 0x211c5a7889d0676 0x23a447886cb0c76) (w 0xf3c3cd879d12b2 0x33264e688b3033a 0x233444f8b2f17f5 0x3322665c84b116e)) (q (w 0x2162664c8cb0d06 0x20ec42e88610f02 0xea415e8ccb1992 0x24c4011803f04b6) (w 0x3445586010dae 0xc14181838b0b36 0xccc19a865505de 0x8e40198cc70906))) (q (q (w 0x127424a8cc51852 0x21862d786710932 0x166c24186550665 0x167e11c85af0b3e) (w 0x153c19786d70c31 0x19417549318caa 0xf540068c510426 0xccc19a83050606)) (q (w 0x8e4498859d0906 0x218412e825f142a 0x19c42cf8c290472 0xc1c48448618b5e) (w 0x218611c88611213 0x27c4988a290c31 0xcbc15c86d70666 0xcec1e6409f860e)))) (q (q (q (w 0x28a633b8abc942b 0x2af661482391261 0x314605e80af1091 0x972662c0fd0019) (w 0x2882664c25b0112 0x1e1c47689231052 0x21d419c88b29443 0xce419e88449997)) (q (w 0x21cc19d883c908b 0xf045904ccd908a 0x181c50e8bdd1046 0x1002590c6770cce) (w 0x8408d4ccf8b2e 0x11c08d4021822e 0xc1411e833299a3 0x282429386c899a7))) (q (q (w 0x208c4ac85a50c0e 0x16fa293c82b0fa6 0x1c12594cb290c3e 0xd141e7829700e6) (w 0x1c043eb85110722 0x16942c342978dfa 0x208c48687d78a82 0xf7a66bc60719ab)) (q (w 0x199c66b4cd9838a 0xcec45e4cd78d3a 0x33763338b0a99b7 0x335e2ee867719ad) (w 0x15724a6c94d0a55 0x1b3266fc5410b4a 0x177466f4ce18a1a 0x1b943364ce38cb6)))))) (q (q (q (q (q (w 0x339e1cf83da99cb 0x9da674c33b1169 0x32c0064ceb8566 0x1bc44694ced88e6) (w 0xaec64e4cef916a 0x28845664cf187b2 0x32741ec4a218cbe 0x32346714cf386c2)) (q (w 0x20a465a4cf58bba 0x338c3f9870b1246 0xb344474cb58bba 0xb344484cf79172) (w 0xb344454cf99176 0x197455248b5916a 0xf0e1e18976954b 0xd5267dc217064d))) (q (q (w 0x33f634782fd06d2 0x33fe00680c710c9 0x340605884db1549 0x2c426d87cd08b9) (w 0xd9c19047cd8cba 0x25c661895a9a07 0x33d632d8cf49a0b 0x341e32d85dd17b9)) (q (w 0x269a67dc0d919f5 0x19f445549a785fe 0x81c10b8ba49a13 0x323a5d2c3270642) (w 0x2532647c6770bba 0x2aba4a6c19d09a2 0x199418786a71426 0x25e434e430f899e)))) (q (q (q (w 0x342e2ee84cf0c4a 0xcbc48682290fad 0x323c312838b1016 0x199c30385dd0b4a) (w 0x5f452382769a1b 0xb84173806b100e 0xcbc11b823319e6 0xc0c1cf83610662)) (q (w 0x228c19d88ba82fb 0x33a6674889c948f 0xcca679c5e51439 0x172c1ad4d0f8472) (w 0x1a9c31786a286b7 0x1a9e04b83308d47 0x28bc06d865308ed 0x29861828a609a23))) (q (q (w 0xb8c01f821304c1 0x345619d889a9a27 0x185c2e3c5c70cb1 0xcbc198823708fe) (w 0x1a541da8303160e 0x96c011825e88ff 0x17745eb8ce284bf 0x345668a88b2960f)) (q (w 0x10042464d178dda 0x31c4ad88610db2 0x256a68cc09b012e 0x3fc0354d1b9372) (w 0xe1c6898d1b1a3b 0x256a689c6ed0dca 0x346e1da847f0902 0x38c62a82371a25))))) (q (q (q (q (w 0xbec1918d19063e 0x8dc1dc832e98ab 0x96c66482ea9a27 0xbac1198b7a85d7) (w 0x346c62a837d1993 0xc8c18f8d130dda 0xbaa62ac67105f6 0xc7c11c886106fa)) (q (w 0x125462a42eb85f6 0x344c33886ed05d6 0x2c1c46342eb85f6 0x12323f2c4d50fca) (w 0x3f4228895b0db2 0x81c11c8401001a 0x33141994c55842e 0xbac103821718aa))) (q (q (w 0x209435142eb85f6 0x20960cb84d70a62 0x315618080c70645 0x19744f589c50fc1) (w 0xbac68b4d198346 0x232433e87e485d7 0x94419783b51156 0xc342d786e503c6)) (q (w 0x315468247e585f6 0x34165e1899d0dda 0x1fe411481eb0b15 0x27143e6832f196a) (w 0x135c4608cc30922 0x2f1400780df01b2 0x135405182fb001a 0x150437588c30dda)))) (q (q (q (w 0x2ffa2c5c8890bba 0xe2c1da87f99a12 0x2224682858b14c2 0x68c26a899d1786) (w 0x1bb445986eb1186 0x1441628be48b17 0x49420e801b132e 0x50c0c5855b143e)) (q (w 0x1d5438587d31632 0x135c41788291056 0xdf4455885f157e 0x17742c5827b17e2) (w 0x231c46281a30a82 0x1bb426a88b31186 0x2f0c051899d0dd6 0x16c42d186e51192))) (q (q (w 0x14617587e50b5e 0xfe2175ccdb1149 0x162e23a84730852 0x12fc2ad87f10d45) (w 0x1f9623a847307c6 0x1a7a028c0511a2d 0x13a42064abf9a12 0x34442a58be589f2)) (q (w 0x162a517ca2f07e6 0x125463e4cc3892a 0x20b44be89ea99b7 0x133c4e186a3078e) (w 0x23c448a8504878f 0x118c32b83228a0b 0x14442349eb889a 0x3416489884880a3))))))) (q (q (q (q (q (q (w 0x20a43e5870b08b1 0xa3c1c444598d4a 0xcd435c830304a2 0x120427f895b0662) (w 0x102c2e085cb092a 0x19b44df86170812 0xf6c2e48c290cde 0x194463243898756)) (q (w 0x2bec03580850712 0xeac2e4866f07be 0x1ac0c283348713 0xe242e5c2e704aa) (w 0xe261d5866d0b92 0x19c03482df19b1 0x1b7a1c4c3ab0712 0x26ec68986510902))) (q (q (w 0x172c1ef46a58756 0x19b45508389193a 0xeac33786a50b92 0x7f45498cde8713) (w 0x1441c445cb8bc2 0x172624085c88713 0x1a9617d8d1312b6 0x170c1c084ff0d71)) (q (w 0x9442aa899d0812 0x11ec19986590466 0x19b453884810a3a 0x126417d86891852) (w 0x13fa549c66f092a 0x170435c86bb0702 0x2bee30b84090816 0x126424a8a930db6)))) (q (q (q (w 0x211c68a82fb1a26 0x1a240288c290cde 0x1b6c15c8afa9527 0x232257dc6890dbe) (w 0x2afa549c3891526 0xed436e4abf86ce 0xc0c6324cd98d2a 0xa5a23fc47f076a)) (q (w 0x50c0c5858703a6 0x111c42f861f068a 0xdf41e786490c76 0x1d543e58aa7128e) (w 0x22243c6890d0f4a 0x20bc41480a307ce 0x11644bb8bff1046 0xe2c34f83c7188a))) (q (q (w 0x15040d184cf1782 0x230c45988c10d4a 0x22ac33e8d15118e 0x177424c849508fe) (w 0x168c61488470cb6 0x144337848f0cda 0x33fa14bc3891526 0x23121c4c86501b2)) (q (w 0x1460288a71052e 0xcba14bc6770d91 0x31da0c1c3330306 0x56a1e3c65b0bae) (w 0x19c222cc36b0266 0x3f4246447f8b3e 0x2edc41a459f88a2 0x2a4e20483f88d4b))))) (q (q (q (q (w 0x97611c8cc704b9 0x166e2a882350b35 0xa54147835f04f1 0x94022854b0106) (w 0x9842bb857d046e 0x16c4170821518a6 0x17742f288c51112 0x12c45f14aa78ba2)) (q (w 0x2ede49d8b53080e 0x12542d885af0802 0x2dc2632c9490892 0x804187822f088e) (w 0x32d4685829903a2 0x19dc2d285dd19ae 0xa6630384cf0cbe 0x1ac173803f04c1))) (q (q (w 0x15e432a832f046e 0x298407f800d0436 0xe2c221859f091a 0xa5c5a2845d0a0e) (w 0x208c41489590f96 0x19dc5da869d07c6 0x181c33384cf0922 0x8cc1708c528437)) (q (w 0x86c2f28aa71112 0x231c14c88c50b62 0x124432f82430802 0x148c63288c1016e) (w 0xcd210dc1010d86 0x97412d848307aa 0x27c4558a2103c6 0x30a4338847f02fa)))) (q (q (q (w 0x86c2d788610472 0x230424880b7099e 0x27e29186c318ca 0x1ebc37e81ed16d9) (w 0x251c54a83e707fe 0x1fb43ae87d108b6 0x29f441a883711e2 0xe2c1cf88ab0d06)) (q (w 0x5f62a086670cc6 0x2a6210dc3791589 0x86c44481fd0bc2 0x168c378832f05de) (w 0x16bc46385410cc6 0x97654285b1118a 0xa66378837b1355 0x17843eb890f0ab9))) (q (q (w 0x974444822903fa 0x2dc268817d0436 0x1bc4337848f0b46 0x150430386670cc6) (w 0x16c446285af118e 0x5f614c885f150a 0x198c0fe85e119bd 0x5f463288c084bb)) (q (w 0x345444d809f1192 0x226a04fc5230d86 0x12120bec875067a 0x5f214cc32f0cae) (w 0x13f4360409f813e 0x2e14197430f86f6 0x25c0064443921a 0x19562388473005a)))))) (q (q (q (q (q (w 0xc0c11b83b1065d 0xea457e806a8ebb 0x19c02289b2921f 0x10242e08c38808b) (w 0x16662a4859914ce 0x282213cc279051d 0xa3e2f0825d1352 0xb7c022802304b5)) (q (w 0x1232022c9b3046e 0x97a12dc6570656 0x1bc4489425f87aa 0x1a2c2f886ba9357) (w 0x28865f089409367 0x11c425c856707e6 0x1254224893b16a6 0x12c45a94a679292))) (q (q (w 0x299e49d8a671533 0x2c12553c5090f61 0xc0c1974ac58426 0x1f43134afd873e) (w 0x33ac1ac4b0580fe 0x2c003840b0fce 0xc6a09cc1390616 0x4ea188c3110c6a)) (q (w 0xd540478435028e 0x8c1428283050e 0x8e0298007005e 0x14e32f85dd142d) (w 0x32047c33f12a5 0x1994560414799f6 0x188459442838922 0xc6e276840c850b)))) (q (q (q (w 0xd62310c5f50d75 0x21c023427584ea 0x34c10b83228fcf 0xf4c0198c0292a7) (w 0x45c0db886a942f 0xc4a560c0a3017a 0x136c3e44b298ed6 0x1ef41ff8b968f93)) (q (w 0x7741204b718f66 0x111c3838b70970b 0x1a5c65c4b71888a 0x183e348860e972f) (w 0x175a4fbc06513ed 0xb8c56245d78cb6 0x4e634c8138958b 0x2e8a485c0071215))) (q (q (w 0x19745ce4ba3867e 0x2f3632d8bcc973b 0x32ca601c2c318bd 0xc243a44c39867a) (w 0x201e1b088068e93 0x2fd25b3c33b16cd 0x19744e24bf586d6 0x171600485c4938b)) (q (w 0x335a511c5a91445 0x19742824c538cb6 0x195632986548a0b 0x2e3a583c65b160d) (w 0x196c5ec4b8f8c5e 0x295619d8a5497b3 0x2792457c667115d 0xddc61f49e58cca))))) (q (q (q (q (w 0x317e2488d18987f 0x2db2554c6651551 0x19041a54b6d8cc2 0x30f619d8c3c8697) (w 0x31123e4c65d0f91 0x196c3f24c458cb6 0x2eb619f8bac8fcb 0x3172632c65f18dd)) (q (w 0x11244c24c5d85ae 0x31be19d8b82930b 0x30e223fc5af08fd 0x198c23e4c398cc6) (w 0x2e2619c8b8888fb 0xd2a511c65f1445 0x199c293434b888a 0x32ce3308d0a8a4f))) (q (q (w 0x1ae23e4c0b10f91 0x12f265aca8709ce 0x244c46944bd826e 0x15441028ace9973) (w 0x8740064acf8612 0x69a66bc20b198f 0x7943804aeb95d6 0xacc1de4ceb83ea)) (q (w 0xace0c1832f03c2 0x2aac1898c6b078d 0xf1e32d88e9122a 0x1a842f484c31329) (w 0x175e33b85d7143a 0x1e742f4c2d31649 0xf1e0fb833f078e 0x17a2635c4d30d45)))) (q (q (q (w 0x190c18988ed0f3e 0xf1c0fb865f067e 0x31b632f8c6c878f 0x315e5c58c570f35) (w 0xd5c39bc73701e1 0x342609b835499f7 0x2aa2400c6971001 0xaa43644d0b91e2)) (q (w 0x16414a4d118d9a 0x17ac0f989ae852b 0x133c5af4d158cb6 0x345e3038b5496bf) (w 0x8c240cc3a51031 0xb0c5a04d198ec2 0x2a459d42c385aa 0xb5605b845c8153))) (q (q (w 0x4dc34c882713f9 0x2e4410482786d6 0x264620489908173 0xc524fec2fd0641) (w 0x197c4748915141e 0x22fc37588b69677 0x18b431b869e916f 0x347e37588949a37)) (q (w 0x348635d842f0d79 0x2572691c6e50d12 0x201a692c0af032a 0x75c0ee823b162e) (w 0x201e2ee85628477 0x2c5e44d80531189 0x2c5c693c5ab1189 0x1df445988c910ea)))))))) (q (q (q (q (q (q (q (w 0xfb45458291040a 0x37423883e30856 0x1ffc27c805b0262 0x2bfc3a483510d1e) (w 0x9cc004882706d6 0x5641a786588fff 0x2a2c14881db136e 0xfe42158429085a)) (q (w 0x9cc1b583090012 0x524400840c9517 0x162c545847109f2 0x9cc004882706d6) (w 0x17cc20641498ffe 0x834238857b09f2 0x5fc4964a8b8a9a 0x10342f988010526))) (q (q (w 0x153465b8a8b07da 0xc243ff8149041a 0x9cc004882706d6 0x21ec2d2887c8293) (w 0x16ac2d488de87db 0x17ec20643ed87da 0x103434b87c48fff 0x24413805b00aa)) (q (w 0x1ffe2f987fe80ab 0x52622484950291 0x297a496c2d310f1 0x21ba2fdc20d0bf6) (w 0x19dc5a24a5f85a6 0x25643f68a2311c6 0x2a2e65e879b0f3a 0x2c5e10687ff0525)))) (q (q (q (w 0x21ec4408c8f10f9 0x220467a887c996f 0x22e2694c87b10fe 0x20d416987ed19c6) (w 0x34ae33b8b451902 0x229a4c5c68f1315 0x34ae69588bf1516 0xa342e881e30ab9)) (q (w 0x27d45684d2d8522 0x8d611a8ace95a3 0x1e743f689151499 0x2a3a567c5ab197a) (w 0x177c4774d2f96b2 0x30e45c886250a12 0x23a43b487d30d9e 0x1e743cf87a112b2))) (q (q (w 0x211c2d580eb0f36 0x21d444d88451186 0x1b5c52888c51196 0x16d42e786010d76) (w 0x73c27a84fd081a 0x75c0048827162e 0xe2c15e820b03b6 0xa4c102830906a6)) (q (w 0x15414888130d1e 0x1a3c35f836b04e6 0xa4440988b306d6 0x2324139805506d6) (w 0x186e40d861a840b 0x14ea36bc6f70cdd 0x345c23e453b8946 0x2cdc464447d8b56))))) (q (q (q (q (w 0x8160048827040a 0x157256ccad90efd 0x2f4c41486470e16 0xe2c57f86750d3e) (w 0x294442288b3159e 0x27342d585dd0612 0x9cc0f1820b162e 0x81414888131136)) (q (w 0x209c13980550416 0x30e60a4836b0012 0x20a4323870b1a59 0x2bfc33a869f17a6) (w 0x16ac1398acf0716 0x226c52888451166 0x17441b5830915fa 0x1e243e58aa8908b))) (q (q (w 0x124434e882f1052 0x2304554c0b7099e 0x34c64e6889b067a 0x34b416186390d91) (w 0x20a44ac870b0ba6 0x133c659869d1046 0x213442988490b56 0x78c14885d11a62)) (q (w 0x2aa2161c9cd051a 0x21bc440883d013e 0xa442e882c310ee 0x230c4e6828d03c6) (w 0x1d243008675081e 0x32741d082bb15fe 0x206410281bb036a 0x2c5c0a4823b0612)))) (q (q (q (w 0x8d402a828d0416 0x2441382731026 0x10c40ae41bb86d6 0xe7c506874901ce) (w 0x204c146820b0376 0x24413836b0016 0x6ee0a4805504e6 0xa4443a88451189)) (q (w 0x7840f1820b139a 0x9cc1848551047a 0x15458b823506d6 0x8140a48009104e) (w 0x32f211dc27306d6 0x231215dc67712e6 0x2c5c11a88751872 0xa2c004882700aa))) (q (q (w 0xc242a8823d03c2 0x8d61b582730476 0x23b447b88291499 0xaac176423b8f0a) (w 0x201a145c28d03c2 0x16ac32d81f907ce 0x237c56788a28587 0xe8640d8d2a85db)) (q (w 0x78c10589cd05da 0x17443a4838b0292 0x8d41f68205077e 0x20040988ad1162e) (w 0x9cc0048827081a 0xbb2218c36b00aa 0x228a176c3bf1a56 0x229a403c8df03ee)))))) (q (q (q (q (q (w 0x201c54588a1191e 0x26744e682ed108b 0x8d41f684311036 0xe2c0a48b1705a6) (w 0x20040988ad10e92 0x17441b5805504e6 0x8140048827081a 0xaf440d8cb68863)) (q (w 0x25ce1c58273051a 0x25cc0f1881b1a51 0x10c411a869b04e6 0x2b443a48b17040a) (w 0x15413988010262 0x24413840d06d6 0x25ce63f87ea8863 0x209c1b5839f0e91))) (q (q (w 0xe8445d4acf8012 0x15458b8acf046a 0x1d241c5820504e6 0x17441b58009104e) (w 0x7dc44c43a18862 0x78c14688131172 0x6ec45c4acf86d6 0x15458b83ed0b56)) (q (w 0xdac004882704e6 0x2c5c56783a09873 0x4c456884311872 0x24413840d1002) (w 0xe861b5805504e6 0x8f445f8d0d1175 0x81445c83091036 0xa3415e8431162e)))) (q (q (q (w 0x82c0f0836b00aa 0x209c20685530742 0x204c18482730012 0xdac1d0820b051a) (w 0x338a0f0c05504e6 0x21f40f1867712e6 0x20640dd828d1102 0x78443d88731026)) (q (w 0x81458b83090862 0x4c456887490716 0x24413840d1002 0x6ee1b5805504e6) (w 0x173c15682350c35 0x154c34b81bb0522 0x9cc02a840d0e92 0x6ee1b58009104e))) (q (q (w 0x2a2c17685dd11bd 0x11f20f0c24307da 0xaf465b42ad8bba 0xa340eb8cf08743) (w 0x9cc1b580551026 0x11f669588ba8863 0x11f2218c39f0861 0xfb434d8d2905da)) (q (w 0xe844228ace85db 0xdac0f1828d057a 0x17740f088a08743 0x323c45f41e1939a) (w 0xaf40f088b91176 0x34a417685d10522 0x1a6c1b589cd0742 0x2c5c30a84311662))))) (q (q (q (q (w 0x8140a48009104e 0x2b4440d81bb0812 0xdac02a8273103e 0xc245cc828c83c3) (w 0x9cc02a81e10716 0xab444c428d86d6 0xab645c88bb117e 0xbb646780b71099)) (q (w 0x17741d0cd1719bd 0xcba23ec8a3114e 0x22822e7c1750556 0x131c467447d88fa) (w 0x1dc15285dd132a 0x92434f86a118b6 0x23b43878829049a 0x278418881650f0a))) (q (q (w 0xe2c2e7815d0146 0xaf415689cd08fa 0x34a4156847d0672 0x273415e83ed0d36) (w 0x5744b680e6855b 0xa4c145842f0116 0x1934184800b03c6 0x10c40f0838b15fe)) (q (w 0xa340a484090c2a 0x206c40f8ad10376 0x9cc1b5800900aa 0x10bc5cc82928517) (w 0x524184828b055a 0x209c58b8ad1081e 0x2bfc33a83510012 0x10c414681e10716)))) (q (q (q (w 0x6ec40f84090c2a 0xdac139881b00aa 0x196c4674055840a 0x5bc08541bb8cba) (w 0xdac598805483c3 0x2722102c23500ab 0x20c2145c3cb122e 0x30a2146c65d099e)) (q (w 0x8244b142938dee 0x9742d28b548413 0x77c19742ad8bc2 0x1b6c23d866e83bf) (w 0x153410443518cb2 0x13f4275840c8413 0x11f647c8a248863 0x9f22e7c9171439))) (q (q (w 0x2dd230ac2c703de 0xdd430dc99d17da 0x84e10982948e93 0xc8214ac2c71649) (w 0xdbc360480186d2 0x7bc188481389ea 0x207e07983329033 0x2c1a413ca130d39)) (q (w 0x3e44ad484583c6 0x32453c38b1133 0x83c1118963889a 0x12844bd8c070ae2) (w 0x33ac3dc457181ae 0x27861148afc92e7 0x33ac41080ad0629 0x2b3e0678b749427))))))) (q (q (q (q (q (q (w 0xc42568cca70461 0x6d41ec40b98172 0x2c5e2f2869e95ff 0x1a8a5aac37d159d) (w 0x178c6354b998bc6 0x301e24c8c7c97db 0x2f72516c38b1459 0x80a61cc2cd0bca)) (q (w 0x31f2002c0050ebe 0x10f40cd4203893a 0x1d7e16b83d28337 0x1d8c54741a5834a) (w 0x2b3e1c08ace98d7 0xe7c542825507b5 0x956378836315fa 0x1aea63fc6ef0cdd))) (q (q (w 0x25ea647c6f106c6 0xc0c1994c9d8b5e 0x32de1c883cc9967 0x2f4a671c49513f5) (w 0xf4a678c6370c7a 0x221631e862d110a 0x14ac68bc6c507a1 0x1e1c476897d0f3e)) (q (w 0xcf416988849a57 0x1b1448e4d2d8346 0x18dc31689770d42 0x1ef42da88f49a63) (w 0x10e428488c91182 0x25f4298852b0e0e 0xf4c18a87a3014e 0x34ac698863d0c5a)))) (q (q (q (w 0x7d416981a3097e 0x1c1e19e8d2d03ca 0x44429582471a2d 0x1f2c3d287130fc6) (w 0x1c1c05b82d50f9e 0xcf431d862d097e 0xf4a383cd2d0346 0x1e723f1c1a3067a)) (q (w 0xcf431e87e3183e 0x1f8c12387808fc7 0xbb2123cd2d0c7a 0x2342176c0a3130e) (w 0x1a3451047e3930e 0x17c4445840d07e6 0x15e421588c90bf2 0x78c2d685490d52))) (q (q (w 0x34b40fb88c503de 0xfce33388c7048e 0x28c17686a90fc5 0x17443ce88e9062a) (w 0xb4c1f98a4b07a6 0x78c0fb8707048e 0x18dc31e862d1a5a 0x68c19e86670202)) (q (w 0x1b0c37b8564848f 0x91c2478523077e 0xbb633388c70d36 0xfce06480db0019) (w 0xbb617683c71189 0x231469381f71379 0xc0c34786590a92 0x231c4648ae51156))))) (q (q (q (q (w 0x18b422484730146 0xbb40d1833d0c72 0xf1e3338247091e 0x14b45d1841717cd) (w 0x1c444be879f0286 0x7bc0fa878711da 0x1b1469683150726 0x18f431680af187a)) (q (w 0x2322362c1a3067a 0x12fc362885f09f6 0x124446082ed078e 0xbb64618247848e) (w 0x18b40578c25011d 0x9321e3c33d0c7a 0x1b1631e862d1652 0x232427a83c710bd))) (q (q (w 0x29cc65e42ed85da 0x32449c81c289eb 0x19644c284230d1e 0x163c1fd83f9066e) (w 0x146453685650b2e 0x121c18380070dde 0x70e22880fd0912 0x261c1e380c910c5)) (q (w 0x1b0c08081c3119a 0x22b20e1c247077e 0x154432c868f1332 0x28c016800d060a) (w 0x18b44668449130e 0x3840a686c0866f 0xb421589d3151a 0x159446089851976)))) (q (q (q (w 0xc340e183370dde 0x386123833d0202 0x1a3c0c48b671155 0xfd421189d30a7e) (w 0x230c22986ef0aca 0x2cca070c24701c2 0x233453287cf0f12 0x3842478499092a)) (q (w 0xcf431d863d07c6 0x204c45540e1848e 0x1e7c2ae8b890ba2 0x217c3c288ed11ee) (w 0x230405b83c7062e 0x18e431e862d03ee 0x168c46286ef067a 0x30c43778a6d0aca))) (q (q (w 0x230c070824716ae 0xbb433388c7048e 0x131c5d640e19192 0x20a43948c5b173a) (w 0x18b459988ed0f3e 0x38419e86370c7a 0x17940a48888829b 0x20a45c48a1d1156)) (q (w 0xc5400688ed0f3e 0x261c05180c901b6 0x217c0a688c109e2 0xcf431e862d078e) (w 0x38612388c301c2 0x24c095899b01e1 0x17842d58a108127 0x70e1f18a64829b)))))) (q (q (q (q (q (w 0x532123c5ab0ab9 0xc5a0a6c6390c5a 0x248c5dd42ed926e 0xc5c46488c30f0e) (w 0x18ec31e862d016e 0xcca19bc1f7067a 0x3b44f443c7986a 0x2dc2678ad287eb)) (q (w 0x12f622784bc87f7 0x23822b2c0e11165 0xdec5a14337866e 0x231442f81f70aba) (w 0xcdc37886390c5a 0x2d3c16a84bf1a4e 0x1e1449188f71776 0x159431d862d0f0e))) (q (q (w 0xc542488523016e 0x2dc19e863d0c5a 0xcde55188c285ab 0x230a16ac2d50aca) (w 0xb542d685651916 0x22ac24189e88e0f 0x1bc44648b5f18ea 0x159436185990cda)) (q (w 0xb5616a85ad0e0e 0x28740f185d10d51 0x231c16a88c08acb 0x16b44a442d58cce) (w 0x166616a8667118e 0x2322383c3d70661 0x384388c8b31356 0x2f4c46240e185aa)))) (q (q (q (w 0x166407086370c7a 0x73418940e1867a 0x21d20e6c63d0c5a 0x231c33882d58b5e) (w 0x230a2ccc66701c2 0x209c5dd47e38922 0xb344ed8b329027 0x24de0708874904f)) (q (w 0xc0c3ae8abd078d 0x24e611c847f0b5e 0x18b41c88c3d1185 0x22ac45980b70c7a) (w 0x125454288c11272 0x24de2cc89370b5e 0x21dc05b84cf1549 0x18dc43c887f092a))) (q (q (w 0x166424780e10c76 0x97c00640e1926e 0xf1c2418305066a 0x1bdc02289310b3a) (w 0x30a423f82391212 0x24dc2cc86c30202 0x166424c80e10b5e 0x2c52022c667118e)) (q (w 0x386238847313a6 0x97e238802d08e5 0x29721e3c36f1315 0x10322ccc0b70676) (w 0xfbc23c493195c6 0x17742ae43ef81b6 0x12dc09e493783ee 0xc4a09ec15302ba))))) (q (q (q (w 0x17f41fc415391f6 0x13ec35f825f08e2 0x245463b44b78706 0x292c59285d50f3a) (w 0x18dc3168ceb05a6 0x24e625f898691f7 0x24be56b892f10d9 0x23a418a80a711f5)) (q (w 0x68c59288850f3a 0x23ee169863d0c5a 0x24f24c2c91518c9 0x346c3f2882f0146) (w 0x17441bc8a048fcb 0x23140a6855d1112 0x18e431688c91166 0x38627780e0927b))) (q (w 0x7dc18988f91279 0x23e631e862d118a 0xf4c0b7829b0e2d 0x29744f283cd034a) (w 0x18ec0d184910f02 0x1e7c3c38a5b016e 0x1e0631e8b3311da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15717659148632994053505028),(16,972865490711134341),(17,22838394147670992534588661047346903572227323732101),(34,69826974752793),(40,140199075184697),(41,37782769240625443418578985),(42,1035930730243580061),(49,213858098855952),(71,1441187617638162457),(73,405340461017030679),(74,124824616366432827151122451),(78,119859250946199),(79,810717758425079833),(84,102762974726248130400165907),(92,119997251043332070287114269),(98,990910679572750483),(106,7969952822022146015365),(112,633901773896604307323023433938),(114,954862087519273109),(116,7822230224806444441746),(117,96717644530288697490612249),(119,66498742336053757865033852),(138,53198971810228306418278551),(156,986391685037916307),(158,465521675725584822268471689356),(163,6936791016166950936722),(164,959369536578281629),(166,1603346895064113193),(169,2353026940507877404984060596863012),(177,12986944727638819987479),(184,107598678072269438676475945),(186,97318457319579),(190,98967321255961),(193,11946737823),(197,85837127659277656353087508),(201,693273020434064475570141560849),(205,12986944727638819971089),(210,1441205211435040785),(215,123706736386201),(221,125358553669749),(225,102765963080772023369506841),(227,1008911880453062808),(230,38388006994761840635322404),(234,124825206662251983023669283),(239,124807321895075),(240,693273020692386448246155976724),(243,107598678076773038303813667),(248,732891937394506636878170759173),(257,15369314457),(258,102815948365981),(260,129757741392035),(265,71333560125763489614766213),(269,9445872482560639344809),(282,1040434329870950557),(285,93394131773725468516982820),(291,107598678076771388835045412),(298,139101174456489),(301,122059079704743),(302,1603338098971156525),(303,990910679573217413),(314,75566534542408513138040986),(316,4787228078621724427735860405092492),(321,4612122914324245553177),(322,68623869979033494914289701468003188766),(324,71636086715060426458071173),(325,314474552636884617939814580269),(326,309517654397525855718364020768),(327,38387232159458100209164333),(329,9372081023559176552617),(330,96717644530285398754402329),(331,14093884498194169970782),(332,999917877821161638),(334,108203214755541699262816303),(342,4058747622506614882349),(343,131403519107230),(345,628941851350168897899961024675),(349,314474553264276580078841143337),(352,11806488200064675471401),(353,13134644785965663854597),(356,732891937394493123879929782280),(362,15638257704),(364,19344621101943065130811408),(372,797232803100295327),(373,9298023803242437615641),(374,103065206019002957306298388),(391,9445872506201146138781),(392,1387139475112755220),(397,1053966022695665877),(411,1581152),(421,777511577077821967731574161436),(422,584365431650461100515561529484),(424,9445881521099197137074),(427,220455168622608),(429,75566682328031935172329626),(452,8412530538214551486492),(459,1720444884563222575),(464,314471832812220564984580931620),(465,106115691405456),(468,12953575568),(481,20771662175342365051649850821608726585),(483,1153060607123480733),(502,126459139391593),(503,8117540287063461699717),(505,117108861280405),(506,12953542679),(507,71335183677961896250146981),(509,309520978943543317742592892953),(514,192971404951628),(521,12544182333624384331796),(524,102762974708232082422341652),(536,139103926198429),(537,9445872513898734067869),(545,1022595902993728177429224939618),(556,66497819940297229112336524),(557,12544200349672429617172),(561,99517145063570),(574,13171497718624746381348),(575,15973802153),(587,14295810201),(599,124826092304153396034289690),(601,121510733480134),(603,626473226154816525665526194333),(605,139653010940059),(606,999920078253678749),(612,408356786708674301568382375699105685045252),(618,1482869),(623,32040076413534074370097180),(626,14563876960),(634,11806717883645469990951),(640,1135030266232471708),(642,15385147558010628513860),(649,123709756735686),(659,943348697831724533325943808089),(669,8302034753246813487257),(690,114856476290545967455698981),(696,1157551012611268761),(704,1153061709118161007),(705,119310367735974),(709,8412688192243149996164),(716,84628386424216047893815318),(717,1071984270166532259),(719,14899789971),(732,107598678090285486655184964),(735,124826092376219787239112746),(738,465521676315952699018717667461),(739,1126031314254446770),(740,77380661272199443474882711),(741,35062649252996133012480020),(742,2105461),(743,1445725307763851372),(745,13134604256868827963428),(747,7707630123940825210188933957402640),(756,11806353092075854307353),(765,8449626716386507464867),(775,1148547663124029610),(778,90673421260580225223573545),(781,7822266263499068080274),(784,9445872513899740758189),(793,17114816716),(805,96718751334931471333040153),(810,8375812720143709257879),(832,4686026979260921790480),(849,208915598770268),(850,1724947384947867740),(851,104465551237267),(852,129757876101284),(857,1157541660923265108),(866,294661163487504539211285168136),(871,1720444884026638398),(872,1391681012522451052),(875,1144052858851360960),(892,3099395315890317836292),(893,3542139695506580029456),(894,216056316706820),(895,27202085455049552476389380),(896,218255339962372),(897,220459195646028),(898,217706389553168),(899,1157531219052994710),(900,224853215133712),(901,3449189),(902,93394131737694472273362980),(903,3481897),(904,14295203904),(905,3547417),(906,117110606307475),(907,1697280615260121800708),(909,3252489),(911,3219725),(913,6004063713696859037839148072493064),(914,215507366297616),(915,129661795582611912733114394),(916,1711437685778710620),(917,7261394825205866787612266485497872),(918,126035018195834416413818922),(919,128452869835063674763231274),(920,7859114700806403817619),(921,153138881548664836),(922,3252503),(923,219904339009554),(924,3350807),(926,3449113),(928,3121433),(929,1711436586065756261),(930,3186971),(931,3219739),(932,76472380379406792505098386),(934,3350811),(935,3416349),(937,1126003273486426285),(938,3547421),(942,12550791337),(943,1441187618644819985),(945,3252519),(948,3449129),(949,2531625),(950,3547433),(951,3186987),(952,3219755),(953,32038231518424479794610180),(954,3416365),(956,3481901),(957,3547437),(958,106114751766686),(960,294659048937285417479763722265),(961,37783433251347905049411613),(964,3547445),(965,3350841),(966,3383611),(968,3547451),(971,3350847),(972,4612172439626294001684),(978,3547457),(979,216061149134924),(981,3252549),(982,3318085),(984,58280156692551),(986,32040113293506471346151428),(987,3285329),(988,217710416576588),(989,8264992624863697272860),(990,224307486343244),(994,1126002722790940816),(996,2535519103596072255525511036608534),(997,3449173),(998,37782916756040584928665625),(1000,3481959),(1001,3481969),(1003,13208400242012121243686),(1005,981896881503576235),(1007,2576168112700238546999185020272672),(1009,123151275696153),(1010,19732647419188792722030744983912145997118650622002),(1011,92369782382724),(1014,3416421),(1015,2629941),(1016,3121509),(1019,17249050688),(1020,56219662820551979075739680),(1021,8154447272264659714180),(1022,990909029164671124),(1023,130307497607341),(1024,1139513522210095252),(1027,8486529193584326156325),(1032,1026913082406707240),(1033,20771662175345689708334253845969575956),(1034,124826092412252981700476978),(1035,62870636635070970534658181),(1036,11363446580124294914068),(1037,140200350539946),(1038,208915598884965),(1039,97867676197011),(1040,218256615301124),(1042,37782916796574630708224025),(1043,210469453789357438983471366169),(1048,309520072655024979795715162144),(1049,140200283291802),(1058,743162666180993125),(1069,7121294495048188510236),(1072,15503532188),(1090,35967941462495519601623072),(1091,314473646569911892749278756912),(1100,12752167065),(1107,12147957823),(1111,38387896264763852340985897),(1114,954868685662224433),(1115,1157530665806987328),(1140,3416373),(1141,1711436585663037499),(1142,3449141),(1143,3911115109376611991556),(1144,3416405),(1145,14093884494344469569567),(1146,139103926198485),(1147,3481957),(1148,5172578987070181293064499744907305),(1149,309520978943439719008043343897),(1150,147886595784708),(1151,386576056485746841128533113405176614617092),(1152,1697253593662491852804),(1153,257511175282179366483094929416),(1154,1053968771944571045),(1155,2097305),(1156,1360019),(1157,1130529961582698643),(1158,3383655),(1159,106114818883728),(1160,17181614233),(1161,2097365),(1162,3416445),(1163,3121473),(1164,309521885637894506920878211097),(1165,2924865),(1166,1715907196317270048),(1167,584378427639960483573290868876),(1168,11363716799401210322964),(1169,3514709),(1170,3121461),(1171,93091568209845899315527725),(1172,93091568007182266615046185),(1173,106390084249006641569308697),(1174,1008898681950707761),(1175,1026915284315185189),(1176,70730314827175176548343986),(1177,14020088513050675159069),(1178,9335178530960543547549),(1179,881451091183166767883662827561),(1180,14295400541),(1181,14899912902),(1183,3137857),(1184,1126024166355148978),(1185,71335257478450640177545429),(1186,17181761765),(1187,102762974748767778006278164),(1188,1900757),(1189,9371990951564884222121),(1190,2352999702804218903703022731501588),(1191,137454121820338),(1192,125906229436562),(1193,815249400431583365),(1194,1720444884832018526),(1195,1139534964633067698),(1196,3383679),(1197,12752167062),(1198,19647110842791150504640532),(1199,106115557138476),(1200,9445872513899338105005),(1201,117112149655684),(1202,118761350283417),(1203,125908578640025),(1204,17249050750),(1205,12752142489),(1206,12752216217),(1207,855768050363277375),(1208,118761551610006),(1209,32039854976023652339064850),(1210,103366240968851),(1211,309521886338924840862301749280),(1212,3121521),(1213,15571001497),(1214,3514721),(1215,11843246595068828188704),(1216,11843246596168608317472),(1217,117112082825364),(1218,69292256797301144608975804515884638258),(1219,14765695124),(1220,1153061709319864508),(1222,8302007727800892760212),(1223,1139516820744978580),(1224,1135036313747824796),(1225,119997251313549697331044372),(1226,3911115109377417396240),(1227,911156513748556168739032530974),(1228,314471831225597886820583284756),(1230,12617949348),(1231,114852565098911132447055901),(1232,85838345315523856779345932),(1233,990912329042010260),(1234,125906699329699),(1235,103366241099939),(1236,3023205),(1237,16980287681),(1238,13614183541548704366604),(1239,309521886338974355166280843276),(1240,6896781871368011104488712133058580),(1241,1153060608600219836),(1242,97867340628112),(1243,12819243169),(1244,17114325136),(1245,106114617516182),(1247,1153061709118554305),(1248,11342733462),(1249,37783211994028202860871728),(1250,15385147560759205765140),(1251,1711436585662906427),(1252,1711437685778587693),(1253,1126029114828538034),(1254,125358554120309),(1255,1153061709319864540),(1256,1139510223473844388),(1258,140199679221910),(1259,1148557009979408572),(1260,139100369035427),(1262,75564800543957035869487248),(1263,138552693137461),(1264,12953542695),(1265,140204712984792),(1267,855781797077917840),(1268,12953542806),(1269,959382731254734996),(1270,3137917),(1271,139105067155660),(1272,16980598988),(1273,140200283357334),(1274,97318390276254),(1275,9224218816401005355167),(1276,138001259675772),(1277,1139529467276009620),(1278,103366643851412),(1279,1153061709118447806),(1280,1148557009979449534),(1281,9224227823600461521050),(1283,11069113823728717037580),(1284,13577375654783514107984),(1285,12544348970109400285204),(1286,869297544030847129),(1287,208915598639155),(1288,881448370804924729788666847273),(1289,8052879218775897920103892253974532),(1290,11806208975238309609497),(1291,792346912782272820948733657097),(1292,11585127269531094761514),(1293,4612176960269157015582),(1294,1711437685778710636),(1295,13577290084191100739601),(1297,13134644787066249322537),(1298,11363716799401210322980),(1299,213862125879372),(1300,14020097521899197440029),(1301,990912329042010308),(1302,1441256894924070968),(1303,8560320691625230835845),(1304,1053968221517553861),(1305,9335183030712350212309),(1306,9445872513898734166197),(1307,1139531116543770772),(1308,97318457319582),(1309,122607426191521),(1310,4648863265240255807504),(1311,103366643851428),(1312,106115422920868),(1313,9445602264932320223377),(1314,11363757330148387864612),(1315,8486367063997740949529),(1316,11363577186163292930073),(1317,2535603292888878138209550868021273),(1318,940942028867043206284654190628),(1319,1715907196317270064),(1320,11946737817),(1321,93091568020694714965925929),(1322,26598766346968594762637317),(1323,1785012996066870552296478654775316),(1324,3610679932141806442193270882902036),(1325,3514649),(1326,693275741587177865995402526740),(1327,810740296265924657),(1328,12752068771),(1329,9335097462319832735908),(1330,102761941677051505598177305),(1331,76775239163239789651181766),(1332,1139540462862344365),(1333,17181712537),(1334,17181769953),(1335,11946737727),(1336,17181745321),(1338,16980385945),(1339,1139541013222342860),(1340,1900697),(1341,89466672332408328712167460),(1342,1720444883556614203),(1343,11806208975238510911513),(1344,1035932928931324066),(1345,1157564759190519904),(1346,16980443329),(1347,16980598910),(1348,127006345150633),(1349,628942453340841138439009509417),(1351,1783495275789672464),(1352,959370086871089309),(1353,129207918698628),(1354,1612358492500041798),(1355,12752142359),(1356,76775054691298201908691142),(1357,17181712597),(1358,1031430429688086701),(1359,37783433390988084223017008),(1360,2097377),(1362,37783433282890696774795284),(1363,4685950429615417294919),(1364,20771662175345689708302712703713312793),(1365,93091568047714662321692692),(1366,102763233088753752615854100),(1367,102763306790159455309414420),(1368,115154464449364470646194212),(1369,37782916828106975730884644),(1370,1967621539120760303886273182072840),(1371,7969952814327443783828),(1372,842272647731773588),(1373,118761551593620),(1374,1076487319769694377),(1375,114854926547887486413996140),(1376,5152289177632842347292056032288789),(1377,227807566732857310913233305620),(1378,779215655408902277),(1379,1144037465151553686),(1380,66497856833785376866992273),(1381,14093884498194169839678),(1382,11363757331797655191572),(1383,139100368904345),(1384,3763342978062366261264),(1385,35968937730808280716320788),(1386,106114751733918),(1388,11401164267690621059134),(1389,104465551450281),(1390,118757994471572),(1391,19275915448145364442792380209073258516),(1392,56825896815999337094086801),(1394,314471831225597886820583211028),(1395,1013428676703019161),(1396,9445881521098995851454),(1397,29015916919841163728584720),(1398,9445881513952169935035),(1399,8670825501388973645981),(1400,1058450378654703789),(1401,1058450378587480221),(1402,122060287819929),(1403,309521886338902301970826297364),(1404,1153061707172241598),(1405,633902378470203585729769668789),(1406,12953542822),(1407,7121298999746992775321),(1408,12752142483),(1409,7221300425027028199148616990236708),(1410,1657385143259897873),(1411,563017030543646756),(1412,108203214782563847118823462),(1413,13208440778806814089254),(1414,11363757331797856657428),(1415,1711436584052023349),(1416,93091900251239226087456813),(1417,12752216214),(1419,1711436586065756205),(1420,85838345315541998721253396),(1421,13577290084189959725097),(1422,146090526637718666236546646020),(1423,1720497661725851751),(1424,314474553190480618027976499257),(1425,11806208975238511042601),(1426,11806353092075854364697),(1427,1153027620096811168),(1429,103366241001619),(1430,56826192017950459277180956),(1431,1008892082800304153),(1432,103366241132707),(1433,11363577186163293044761),(1434,1139541012484030637),(1435,139104127500461),(1436,160949132024145109882421641236),(1437,15385147558008480768020),(1438,90673421170501635002310673),(1439,693275741697817789794676277265),(1440,38387305919409498479771664),(1442,1720444884832018494),(1443,38387896242224961335787568),(1444,4685936901221933056048),(1445,1837526928593756245),(1446,99515802738716),(1447,102762974748764479068282905),(1448,99517749108893),(1449,9371954915622247874758),(1450,99517413433497),(1451,1777760),(1452,1787985130246430754),(1453,2662669),(1454,287221736335744992917825257492),(1456,140754400804960),(1457,1153060605781188768),(1458,1720444883556638779),(1459,38386531012023421849829401),(1460,846776247359012997),(1461,846776247359086725),(1462,118790096327347690239860772),(1463,14093884496544901898271),(1464,59485346393230877836714255653695406084),(1465,3791295483080154831550815563234998074369867796),(1466,12617949332),(1467,106389051217826065685323808),(1468,815240603533222034),(1469,99516675235989),(1470,11806353092076257083421),(1471,49186263632001558428172425497808338985),(1472,3911115109377887330308),(1473,11363577187812761837593),(1474,1035923583283822759),(1475,1441187619047669801),(1476,11806488200064876847145),(1477,11806353092076257083417),(1478,14462814868371346866222),(1479,123322977940653436698058772),(1480,732891939054749633958316810245),(1481,1062975419295498403),(1482,14610114065644726239257),(1483,16845996219),(1484,208915598639181),(1485,1031427680907919388),(1486,1711436586065502285),(1487,8264956585624875040796),(1488,11806208971939439124497),(1489,1441187617638129681),(1490,103366241099924),(1491,37782658488101757050495001),(1492,130857454854307),(1493,164380075606032),(1495,107598678076774687773073476),(1496,792376530320781444725915140127),(1497,8486317514509389709340),(1498,309521886043776930733535469588),(1499,76775202269751642232078534),(1500,37782510914149167776735257),(1502,1153060607526346940),(1503,140200686092448),(1504,31240529326605670009394665098037624917),(1505,12148048020),(1506,815240602996326428),(1507,8449455562005795930140),(1508,37783433390985883588861993),(1509,1008905828776116252),(1510,107599010100150317097525289),(1511,125906229502109),(1512,309521886338974359564864340004),(1513,37783433323405499087339561),(1514,37783433390989184003276880),(1515,1607853794636234860),(1516,37783433336941040000933929),(1517,1715931938416295984),(1518,38388006981260940847939632),(1519,9445881521098995515567),(1520,1466500),(1521,8412706208291128754380),(1522,128657693253789),(1523,386576056485756745253679241136164585996292),(1524,128108406833255),(1525,12752167078),(1526,208915598680141),(1527,103366241132713),(1528,102816485318825),(1529,9224227824150619857043),(1530,9224227823599924519044),(1531,2089185),(1532,1153061709118038183),(1533,25692072022796068251238425),(1534,1445724208050897004),(1535,37783433390964441904160800),(1536,272379452591685075323450687520),(1537,1657381293090267177),(1538,37783433363966485653487664),(1539,15369773225),(1540,990910679572963476),(1541,16980312257),(1542,17114833112),(1543,1139532216256602260),(1544,1148557009979556030),(1545,693275741697817783197606526996),(1546,1148557008368713906),(1547,1900633),(1548,14295810143),(1549,2072801),(1550,128454530014980119596441636),(1551,15384967394231975297049),(1552,139101174407316),(1553,13577299091390623776813),(1555,2097257),(1556,17181761705),(1557,139100369035433),(1558,14093884494345342271579),(1559,945824577209269464632853381136),(1560,120960776315076),(1561,11806353092075854307345),(1563,22971287808256118655918084),(1564,38388006981260940579184685),(1565,1139510223473844393),(1566,287231407963689860433635909652),(1567,1153027619090079901),(1568,106115020202148),(1569,7969952814327443783833),(1570,448179029088805865161474457692),(1571,9482774990553039233174),(1572,1157565306463895705),(1573,38388007008285836811477054),(1574,1900769),(1575,11843363701851131650084),(1576,954846687443263509),(1577,4686036001307275001894),(1578,99516809453715),(1579,2576175540340474259265989263163417),(1580,4685972943763988004880),(1581,208915598835819),(1582,940872213068801956937927630878),(1583,37782510914157414516465684),(1584,314468809833462620075262853136),(1585,38387305887873854989656080),(1587,983017482760599120534841745412),(1588,51177630735898589064891827990170828804),(1589,1328631713425252368),(1590,983017483092681047909406638105),(1591,11363577191111498047513),(1592,17114529985),(1593,140202028310681),(1594,15504023768),(1595,119697676230361338971242593),(1596,1711436585662898205),(1597,7969952812676565639318),(1598,15369699497),(1599,16980386008),(1600,38387896264764402700894256),(1601,309517049787042101860742971408),(1602,8302007727800892956829),(1603,106390084249006641368006681),(1604,106390084249006641368277017),(1606,1607854894349189228),(1607,1139548160517480635),(1608,1801509126556827678),(1609,4649056940368151019550),(1610,1711436585663029293),(1611,12986944728738331500553),(1612,1153061708379988156),(1613,1657384043479703561),(1614,127007888580761),(1615,881448370804924729786653646889),(1616,14647169687227289714692),(1617,93091568007182266614915091),(1618,1148541614534836422),(1619,162181052350480),(1620,980554900165229994935591510048),(1621,972865491113812104),(1622,2576175539736417222884086184779812),(1623,869292046204321945),(1624,107598678076773038304157764),(1625,12550717590),(1626,9445872506202085826686),(1627,11806488200064876871712),(1628,140754400804948),(1630,1441187619047645225),(1631,15503917225),(1632,126035128867282859900444708),(1633,1026937827122905220),(1634,10872873092),(1635,815246651384152210),(1636,4705994451732586703593000288886933),(1637,105564391022645),(1638,864783497632882741),(1639,15637995687),(1640,65288193085858804929790084),(1641,15503483030),(1642,14056950469402760618022),(1643,99517413499026),(1644,140754603065531),(1645,15369674921),(1646,1612358492500041766),(1647,13134604257418516668452),(1648,115457101795695840645857311),(1649,139102516387988),(1650,17114833128),(1651,1153027620096925872),(1652,7822284277342989131801),(1653,1787958191875989522),(1654,66498890031626628634001540),(1655,1157541660788949056),(1656,4612222002312140726313),(1657,1711437685778710573),(1658,572025879065829412),(1659,1026926279700283441),(1660,1035933478955040817),(1661,207182077077110800),(1662,1139515171880214682),(1663,68915450169053607925415964),(1664,37783433264874648796110873),(1665,842272648067260564),(1666,140747689590808),(1667,4686036005155767099440),(1668,75565944255605904046964893),(1669,8458527403595487221965543755251732),(1670,6567612916119666204720),(1671,127005539770518),(1672,14093884496544902397999),(1673,140199679353001),(1674,37783433323401100503883788),(1676,1765467132109578274),(1678,11678179472),(1679,1157548810836099116),(1680,1153060609606656188),(1681,140204712763580),(1682,19647110842791150504615961),(1683,15301681193),(1684,76776087740495372103254052),(1687,314467599985247244518483574800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478315,get4 s2478315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c9249ecb590e41 0x1bac46d498b859a 0x2a0c473499b8dca 0x114465499b9336) (w 0x274e37288c8937b 0x23ec43a49db937a 0x1bb466689db1166 0x230a47dc101137a)) (q (w 0x23ec4de89e58dd6 0x1bd437688dc91f7 0x11242ee87e491bb 0x168c33485b1118a) (w 0x18e431e862d1292 0x23ec4de89db00a2 0xa0c46047e58202 0x26f402889db0fca))) (q (q (w 0x70a502c10111f6 0x31f42d8857d091e 0x177444688d7042a 0x20a434f85d10bca) (w 0x2ccc3c388ed1246 0x18b43f28a050d66 0x11431d86370c7a 0x23ec080805113b6)) (q (w 0x235a0e1c9bd0dd6 0x22da10ac8e30dd6 0x70c489457d91ba 0x2ccc3f78b248fcb) (w 0xcec43a88c105a6 0x22de0e189130c7a 0x1f9419d87811181 0x19bc5ab88b70486)))) (q (q (q (w 0x2f4c47c47818386 0x5f416a88cb118a 0x11418686370c7a 0x25142d787810b46) (w 0xc4a0bec1c30cda 0x14443a47e5925e 0x30fc59348b79196 0x23e664c89be91bb)) (q (w 0x194419782ab121d 0x2efc1ed808b11f2 0x1e04459408b8756 0x26fe1bd885e91f7) (w 0x2dc56984d10116 0x9024edc4951182 0xcc419a830517f2 0x19bc1d586df0902))) (q (q (w 0x70c0228a8702fa 0x22ca0bec8fb137a 0x1e04337848f13b6 0x4040be80510386) (w 0xfec460417d937a 0x19bc24784951192 0x22da0bec17d0386 0x404022817d067a)) (q (w 0x5f655088c2808b 0x92a022c0450386 0x126465241c38ed6 0x1dae267881287f7) (w 0x1e0634a83030cb1 0x27ca409c23b0625 0x13e41f748b78606 0x23ee2a6865887df))))) (q (q (q (q (w 0x24de31c862d126d 0x26f627b85f7139d 0x124e2498a311861 0x276e3498a310af1) (w 0x23e20b4c1690125 0xfa247cc6e90d12 0x2b467549f396b6 0x12de22484b6940b)) (q (w 0x28864298667109d 0x29ce07c8401158d 0x211a541ca21093a 0x2a8e24e8a8d808a) (w 0x1145418ad398ea 0x2b2656487c495af 0x3542cb8be114a1 0x1f9206ac449092e))) (q (q (w 0x56c3ce838311d2 0x4640c4801f196e 0x18f431680cd022e 0x72445988cb1996) (w 0x148403384b10042 0x121c25d8187077a 0x32cc32b8be11156 0x2b1c2cb8a51066a)) (q (w 0x2a3424e80f90ce2 0x16cc338401f95ae 0x7c510849d0977 0x7e37b804515ae) (w 0x7c3f2caa30cdd 0x2a8e678884c803f 0x7a56bc597158d 0x316c6304ae39836)))) (q (q (q (w 0x1e7c4148cbd0582 0x131c26c88ed00ee 0x73418988850d8a 0x1de169863d0c5a) (w 0x214424c8c751545 0x11441e8ccd1442 0x3e406a8948839b 0x8f411a82b281ab)) (q (w 0x30400683050aa2 0x24bc0db81170042 0x1e0c03b886503c6 0x35431b863d119e) (w 0x31d469380f91192 0x7c57181cd0946 0x21d457188c919e2 0x8141de42359996))) (q (q (w 0x7bc15a82411122 0x1dc528833110ce 0x234432b85190f06 0x100424b89650916) (w 0x21f419c86710b46 0x199c07c823511ca 0x73425186370c7a 0x70a03bc01f15c6)) (q (w 0x46c18a82290066 0x195c29a8ac114a2 0x125c4b2848b11aa 0x19c42d1840101f2) (w 0xb4c67888e318ea 0x1dc440899b0672 0x128c291863d0c5a 0x1de00f8ae3039a)))))) (q (q (q (q (q (w 0x349c2ee8bd7126d 0x199c45d8c751172 0x1dc45f8873117a 0x73425186370c5a) (w 0x128c337801f15c6 0x7e00f8ae3039a 0x19c403bc5af0801 0x127407c8ac70387)) (q (w 0x95c08d41cd951a 0x122c32b853514a2 0x19c4337840112ca 0x8d62518cbf01f2) (w 0x32fa0e6c1cd151a 0xac12c4257893a 0x1040108119136e 0x7e0e6801e8a6b))) (q (q (w 0x20f46668aa310a1 0x2f6c34f41cd808a 0x221653c8a8c8d8b 0x311a45dc6e50fc9) (w 0x165c52883350cae 0x19bc07c849d1892 0x16b445d81cd093a 0x30320e6c01f110a)) (q (w 0x10046244597893a 0x2216546849d0cde 0x19ba0e4c0670391 0x221245dc49d1892) (w 0x279a0e6c01f039a 0x70c45d48859372 0x7c0e68a8d093a 0x1a541b58ac8803f)))) (q (q (q (w 0x1a443498a30839b 0x266e3448c10925f 0x1aa4dbcb351119 0x127442341b38366) (w 0x24dc2ee8c8c93cf 0x288607c89e8926f 0x214c42689371079 0x8249bc0450c5a)) (q (w 0x294419a8be107ae 0x1bd407c8ac7199e 0x16bc46489370dda 0x1bb437886710b46) (w 0x1144f3801f15a6 0x239c33388e487af 0x1bb41eb8a82926f 0x7e00f80450dea))) (q (q (w 0x1f92022c9e70cdd 0x6b4035401f803e 0x2ac434f43d7837a 0x179c02682808fcb) (w 0x279e3488ae88bcf 0x28f2541c2390669 0xde44b04a8d8552 0x2a8e05e894c92c3)) (q (w 0x125a560c1330141 0x37c0064ac98802 0x2b5c4844ad38196 0x3744fd4ad781fa) (w 0xc8c10b858a93f7 0x2a3c2868aca95c7 0x2fc37e87010e4a 0xc4c188809105e6))))) (q (q (q (q (w 0x20bc3c4882312b2 0x24633b84cf0d42 0x204a574c2c71671 0x33400648138cbe) (w 0x8fc1974b158182 0xc0c3e2806b069e 0x1fbc51241318262 0x2ca619c8b89069f)) (q (w 0x248205cc0b90625 0x33ac05c4313940a 0x6340cc87048173 0xb461688a8e940b) (w 0x1aa59ac2c707a5 0x2e12570c13315c2 0xc0c1a9832f0562 0x23a447889b08563))) (q (q (w 0x199455149b18cca 0x32cc54083309547 0x6a40d94a818606 0x5e40e483bc8353) (w 0x7261a78cb68367 0x26d21a7c50916ed 0x2ce608c8117010e 0xda418f4b4381f2)) (q (w 0x15042d38bcc96b3 0x2d7e26b8b3a96b7 0x28141e682d107a5 0xbd465142d18582) (w 0xb4616880b98172 0x281607c8cd30019 0x2c8c5bbc7ef0621 0xb425c2c33903de)))) (q (q (q (w 0x32168c7a50f12 0x334c5c4c0c301a6 0x2eee07c8bad9686 0x8140064bbf85f6) (w 0x2f5e07c8ac6979b 0x28b25edc2d31691 0x141c36688390f4a 0x195c45584870d06)) (q (w 0xcd41998cb30716 0x2f5c5028ccf0042 0x19c424e80f915ae 0x226a243c49d14e6) (w 0x121e2438a058672 0x19c424382d514e5 0x2c0744487893a 0x28b61698d0c81d3))) (q (q (w 0x289256bc6f7120d 0x121c4594bd78cc6 0x121c5df8a72890f 0x11c08e4487893a) (w 0xcbc1de81b300ce 0x113400681d70306 0xc8c23c8473005e 0xbec06b8c0f1002)) (q (w 0x258c2c54183959e 0x29ce10e820b0367 0x198c321863f02a5 0xb4619c82d082a7) (w 0x136c168882f0e51 0x30c0798118959f 0x161c31f895497f3 0x32607c90d12b2))))))) (q (q (q (q (q (q (w 0x35c1918953040e 0x81c10c81b29823 0x10602080d70646 0xbec0208bf91821) (w 0x6ce24388ca8083 0x121e2c5802f08e9 0x282228c4511581 0x2b060998bf30c9e)) (q (w 0x255a2b0c3e70ac1 0x15bc35d4bf985fa 0x114618584508adf 0x304633b8b9d18b1) (w 0xfe2612c2fd1001 0x247439440298052 0x28c61243f98cba 0x2536341894d1156))) (q (q (w 0x158261ac07b0a61 0x111c56141f983f2 0x30fe17e8d028ac3 0x1a945654c47819e) (w 0xf0e33b83c30cee 0x1e243828a130121 0x1a8441787a50582 0x1a9633b865d099e)) (q (w 0xc2c09982750819 0x237c33b8bd28267 0x34c5b4427591ca 0x5fe0bf813a9427) (w 0x1a0662c86810d95 0x1f7c31786411299 0x29f24a6c4d1033a 0x303a49fcb7d127e)))) (q (q (q (w 0xc244ab4b698c0e 0x10ae21585fe8613 0x5fe1a9817f06b1 0x1f6a1acc663193d) (w 0x1134006835307de 0xdac32b864f0896 0x254419141498292 0x158a1f7c657089a)) (q (w 0x24ea2afc55f0c62 0x158e4c384011532 0x16ac34e87f1193d 0xc9a3edc65f0bba) (w 0x181c1564a99998e 0x15860568560855b 0x148420384e717c5 0x24ec4b88c7d030a))) (q (q (w 0x2b8a607c1c30892 0x244a571c3230432 0x1e244c24c498dee 0x318605e8aea930b) (w 0x3182632c9750019 0x1e441e683151762 0xb5c16287a50f12 0x1a0c5b28b491072)) (q (w 0x1ce40784bb18cca 0xbd42b047399696 0xea5a5c0f10ac3 0x342a38cc6fd0e32) (w 0x31643654c6191d2 0x32362fe86be9917 0x152c2bb4c9989fa 0x327e32183188a97))))) (q (q (q (q (w 0x3162651c1b3108d 0x14946004ca58a1a 0x181c61786cf058a 0x133421c85308d9f) (w 0x143400e8732985f 0x1b345328a4914ba 0x256447488f10e7a 0x190c32482f305ea)) (q (w 0x30f43cd879d0f3e 0x2dc19d8665142a 0x328c61ec1a30922 0x1cb6302872c996f) (w 0x2c4a65dca9714b9 0x2c4e39d8a5d01da 0x74410872d0f71 0xd4c53285d104c6))) (q (q (w 0x190c32386490d7e 0x251c25f84cd05de 0x23c44d88b331492 0x124405b866511d2) (w 0x13445a5472d8d1e 0xcec3968b129697 0x68c5b388ab016e 0x1cb665b838b1946)) (q (w 0x262c3cf873d1975 0x2ccc26882ef10ae 0x2dc19d88e91362 0x1cd45a54b138922) (w 0x262c52e8a8f10ae 0x2c4c3ce873b034a 0xe2c24880b70676 0x1cb41b6836f072a)))) (q (q (q (w 0x68c5b388ab196e 0x1f74287472d9946 0x1cb44614b138e12 0x2d2e2fb840c8e5b) (w 0x138254bca970215 0x4aa20cc4190952 0x2aaa254c445088e 0xb1c0f783c90fde)) (q (w 0x1cb446044e18676 0x213c23f883c8e5b 0x1b2c5a28cbd0c02 0x208c41789590f4a) (w 0x214433b84cf0e52 0x15945244aab9096 0x181c474891511b2 0x2e9c15d879d11ae))) (q (q (w 0x23622b2c33b197a 0x29c461488d71896 0x236c2b288790cee 0x30f40d98aab0dee) (w 0x1cb44ef81b31556 0x1a960fa86a48acb 0xcbc427822918a5 0x2e9e5388c29109a)) (q (w 0x33340d286a50121 0x20bc3d28ba7107a 0x214426783030e52 0x24637b81b31096) (w 0x16643eb87d10e7d 0x1a9607682290c0e 0x23a439e8b3f18d1 0x29543ce879f03ca)))))) (q (q (q (q (q (w 0xcec1698b2512ba 0x1a94472473f8346 0x30a44708331065e 0xc0c39f887f14e2) (w 0xcec37b82830922 0xe541c98091016e 0x1cb44ef85650716 0x2e7462d8c828d4b)) (q (w 0x23b40cf88290e52 0x2dc19d8a4912ba 0x131c5c0473f8cee 0x1f5e4748b3b062a) (w 0x23b426388290e51 0x1e745d18c69132a 0xcec2f185d50fae 0x2e8c634484b816e))) (q (q (w 0x287441787a50f12 0x1cfc0f281f51096 0xcec43c892d1703 0x181c66a8a1c925b) (w 0x23642ee8229174f 0x29c461488d7065e 0x1bdc46d8303125a 0xe541c986a50122)) (q (w 0x1cb44ef85650716 0x2e7426386808123 0x25644148b0f072e 0x63c3bf88ed11b6) (w 0x2d9c6378c3d033e 0x22ac34183911556 0x1cb44ef81b30122 0x159626d83f88123)))) (q (q (q (w 0x177446886a9119d 0x78c2e88677168a 0x16dc20f87b918da 0x24543658a1d0e52) (w 0x1e74284895911d2 0x19dc5c58c570f36 0x24546368c768d03 0x292c3ce85d511d2)) (q (w 0x20a42eb46a5964a 0x29c463688cf11da 0xb4c16b8877151e 0xe4c1ca86770d4a) (w 0x31dc6338cea8baf 0x1e742ea88e9122a 0xb4c0fa8b251496 0x17745d388d08d4b))) (q (q (w 0xcbc4678c290452 0x175c352887714e2 0xc0c1c586770dee 0x234c34083911156) (w 0x2124466830d19d2 0x24439689df0366 0x1b2c65286cc8123 0x24604888b28baf)) (q (w 0x161a340c30306a9 0x1e741e546a5854a 0xe044d38b7a8e5b 0x277e015800c925b) (w 0xc7c555c09703ae 0x256c19783691002 0xe44455880185f6 0x24b45d24b7b8716))))) (q (q (q (q (w 0x24444d492d8702 0x12f627584bc974f 0x30da556c62f1559 0x28c5ba4c3d8022) (w 0x2ab420985d69897 0xd3c6258c538922 0x44262bc4910a62 0x14c462b807b1896)) (q (w 0x2564478873d12fa 0x1e6c3ce879f0f46 0x315e0d1849107a2 0x1e744ac88f118a5) (w 0x1244298834f0f36 0x312c0d18b8b18a7 0x1fa43d28b8a98cf 0x23c45564c6798ce))) (q (q (w 0x20403c8ab49907 0x124462b8c4b18ce 0xac5964ab58346 0x2e944d3899d1856) (w 0x10f44bf83d0965b 0x30d4088497f85ae 0x1e7c3d1873d12fa 0x30d66258ba69857)) (q (w 0x215443680c71799 0x9242d58cfe98af 0x3b4199822903ae 0x1e7c39e87690216) (w 0x2f1c62b82d307a2 0x2dd44ce8b2d0056 0x13440d1849105fa 0x23cc6454bc79156)))) (q (q (q (w 0x1a0c5c5879b12b2 0x13042668c35178e 0x13066518ba7156a 0x2cfc266cb2d10e9) (w 0xf443cf873d1896 0x13440d1849105ae 0x328c5d38ab50982 0xac0ec800c8983)) (q (w 0x33f45ba8099133a 0x22ac17e868f06a6 0x130455ac38b0722 0x68c62944c1974e) (w 0x1032596c7a312fa 0x342f885f70272 0xccc01581d7044e 0x3b409cc2fd133a))) (q (q (w 0x2f1e34784bf0d7e 0x1b3c19982391765 0x1afc2e88bc7134e 0xbf43478b2d097e) (w 0x25f4617879b12b2 0x1cf408580ed0f46 0x68c24880a30f3e 0x2ecc11c8cb28d9f)) (q (w 0x30043038139134e 0x10f425f86bf0ba2 0x42c07686cf12fe 0xb341e8879f0e7a) (w 0x1a3c13d81a30922 0x117209ccb750146 0x192417c82690e72 0x24c1a383490c6a)))))))) (q (q (q (q (q (q (q (w 0xd3c5ba80a30216 0x23c439e897d11e6 0x1e7c3d1878d12b2 0x1a0c1e6879b0f3a) (w 0x68c24881391156 0x2df46158b2c8127 0x124404980b109a2 0x2e9c2608ab50346)) (q (w 0x2d3400640939946 0xc7c0158875134e 0x21d209ccc2505fa 0x11fc5d942f9867e) (w 0x1b2c30082f9134e 0xf3c3cd895916ca 0x1a0c5ba81a3059a 0x133409c88ab0722))) (q (q (w 0x10042cf4139867e 0xd2609f887510c2 0x50c61780490bad 0x1e8c4ac874f12fa) (w 0xb341e7879b0f3a 0x1a0c24881a309a2 0x2534283834887a3 0x38c04b895b0716)) (q (w 0x26740158139027e 0x6cc049833f16ea 0x24e6518491174e 0x222209cc38110bd) (w 0x1f7c1a4c50907a2 0xe4409c80b109a2 0xdfc1b488ab0d06 0x328c24881a30126)))) (q (q (q (w 0x2dcc5564093974e 0x269c5cf832087a3 0x24c461445d85f6 0x211c33b89188127) (w 0x130636183bf0366 0x133635089171649 0x19743f089150e51 0x1a9c00645d7899e)) (q (w 0xac10586358716 0xbf41b28321063e 0x1a9e44483911156 0xac1058cc50661) (w 0xbf41b2831f0642 0x43c05a803a8d9f 0x1cd4078873994ba 0x2a41638a8f0e36))) (q (q (w 0x1e9438987cb164a 0x1a9c350882f1052 0x68c1ca86770cba 0x1332078c491099e) (w 0x175c29880f10102 0x24444d81a30922 0x130426786770cba 0x211c36183bf08a6)) (q (w 0x3c636183bf0366 0x179431286f7184d 0x1b3c41587d31112 0xe4436388ab0d42) (w 0x1974361838b0782 0x13061df84cf0cee 0x1b2c1e7861f0a61 0x25643d2897d099b))))) (q (q (q (q (w 0x1a84411882f105a 0x68c24883c30982 0x114c04880931136 0x19dc32e86c3077e) (w 0xc7a078c0f1099e 0x211a30fc365043e 0x1b0c1df81b301e2 0xefc22980931192)) (q (w 0x1b0c65140938d86 0x20d426640f1877e 0x28c4e2879d0fc2 0x12441e184c11786) (w 0x24c0f180f10346 0x133c33b865d0d36 0x29740408cfa8787 0x1e7439d8447164a))) (q (q (w 0x14c405189c5154a 0x22ac17e85d70646 0x19dc1c88393072a 0x246424881a3099e) (w 0x24c0f183c301e2 0x152415843c38cee 0xf0c44d44c18c9a 0x1b0c1df84530122)) (q (w 0xc7c1b488c88787 0x22ac266c2fd03c6 0xbf45ac45d78722 0xf0c2eb80928d4f) (w 0xf0c26680928baf 0x1cd65bc8868899b 0x274409c83491299 0x26745e180a31192)))) (q (q (q (w 0x78c078849105f6 0x22ac2eb83c30126 0x269c39a4093899a 0x3c64348c55064e) (w 0x1b0c1df8453174d 0x2aac19740938126 0x26744ad8b750693 0x1e7448a8b168787)) (q (w 0x67c39244cd9646 0x24542f28abe8baf 0x230a39ac3cb0f3a 0x335c43640938126) (w 0x111c09647df88c6 0x229c423412d895a 0x15042d38a10895b 0x21c41b388548b4f))) (q (q (w 0x3434603884c90e3 0xc0c1978239109e 0xefc4208843199a 0xf041c8838b0126) (w 0x181c5ee44ad895a 0xe2c4b748f38bca 0x169468344ad895a 0x306c428494d8c0e)) (q (w 0xe2c181896b0126 0x12b625683911156 0x25be30f85e5107d 0x1a9c612809b13bd) (w 0x131c350497f97f2 0x277e24c8cbe93a3 0xef2508c5dd1641 0x256c42b82b50c3e)))))) (q (q (q (q (q (w 0x294407c8519019e 0x136c0c4853b1686 0xefc35083cf097e 0x24c25182fb0d86) (w 0x20e43d286770cba 0x179421b8835122a 0x19c42d18c810c52 0x1f4c30380930946)) (q (w 0x146633b8b45106e 0xd04263878b0f79 0x197416986a118b6 0x14642d94341973a) (w 0x24c25186710afe 0x2d1441a89150682 0x19dc2568847061a 0x14662838af48683))) (q (q (w 0x14ee25189591596 0x146604984a30a31 0x128c63f83411191 0x24c11a8093108e) (w 0x19744994341908e 0x24ce24d8af48f17 0x2e22552c0c30019 0x126c07c8b431382)) (q (w 0x2eec2d94aab85f6 0xbec04984a30ce2 0x2b2c4f6878a956b 0x2bd4067850710ce) (w 0x128c63a84011686 0x27b633b82fb0126 0x2eec4724abf956a 0x2cb617d84a318fe)))) (q (q (q (w 0x24c5558abf0126 0xbec24d8bba957f 0x211c1a08abe96b3 0x128c63a4341895a) (w 0x2dce25184ba895b 0xd061a08a0510e9 0x211c5c4c2350125 0x128c65f43418682)) (q (w 0x2eee1668c22974f 0x31d25e3ccb108c1 0x169450844998932 0x284460388c49423) (w 0x277c46388c909aa 0x306c1a0809305f2 0x301c4504c018126 0xcfc43780931422))) (q (q (w 0x3004523865d0676 0x24c4ef83bf0682 0xd0419f833b10de 0x306c1754a119802) (w 0x24c1df8c011422 0x4bc05042eb8682 0x28b442640fb81f6 0x20f4097c851109e)) (q (w 0xd0617d84bb0946 0x181c421896f17b9 0x197416985a917b6 0x23ca4b7c851109e) (w 0x128c33885a3058e 0x14ea479c65d0126 0x24c3c58823114e 0x187c455453b8cee))))) (q (q (q (q (w 0x23cc29d885717b6 0x23ce06782fb05d6 0x100447988a7157d 0x1e6c28c8b6891e7) (w 0xb4c44c838b0796 0x8a420088f311ca 0x25bc25186710b46 0x146604982eb05f6)) (q (w 0x21fc067853b10a9 0xd042008519107a 0x29444b745198126 0x20f229dc2fb05d6) (w 0xd0428c853b14a2 0x2d1a28cc2fb0126 0xd04049453b85a6 0x19dc453853a8683))) (q (q (w 0xe2c079895a914f 0xbac45389ed001a 0x3cc54088aa914f 0x229c472800d17b6) (w 0x83c17d82eb12de 0x14645e183410446 0xe2c4b5434190ea 0x34344508a8b0a33)) (q (w 0x2d244558303025e 0xd0417586c305a6 0x8ec22b8310825f 0x14c13a85dd1566) (w 0x4bc45188df100e 0x114c1a089cd05d6 0x13d4585405387da 0x1dfc476890d0f3e)))) (q (q (q (w 0xc0c05181f70622 0x2ca445583031686 0x239447084a303ee 0x24c0298851114a) (w 0x114c1a089cd05d6 0x4be635822e80a7 0x24344ac8b0b168a 0x287416b82c51046)) (q (w 0x19dc408894d03da 0x21fc43e887b1a52 0x114c4e6805310de 0x15ea029c3410d86) (w 0xdac016802b0982 0x25c41f80e501ce 0xcc407c83030662 0x2f741c585d10bca))) (q (q (w 0x197417584530a76 0x181c2d482d30cee 0x22ac02983410606 0x14e17582d31692) (w 0xa44073c05b0819 0xac413882ab0d32 0xdac13acaf30482 0x1794197883f040a)) (q (w 0x20ec5ee838b0ba2 0x19744208acf0576 0x2d0a148c30305a6 0xc0c02982910946) (w 0x16a43038b491156 0xd04175809305a6 0xcbc60e878480a7 0x2e140f7838b0622))))))) (q (q (q (q (q (q (w 0x26644554291858e 0xc141488891040a 0x28c06680c1001a 0x219c2d181b715ba) (w 0x228c2518acf0ce2 0x24c32e8053109e 0x2a02029c34105d6 0x30622980f901d2)) (q (w 0x2c5410282911125 0x229417580a30182 0xe5457540c18606 0xb4c1608cbd07a6) (w 0xc0c0608b4281d3 0xb4c2d48b491156 0x14c42888e50946 0x14e1a082eb0126))) (q (q (w 0x2cec41a8b1f1265 0x2ec2060c67709b6 0x302148c2f10722 0x3e454040c1817a) (w 0x22ac060885500aa 0x100461c886d0522 0x199430386710b46 0x21bc43f887d0946)) (q (w 0x148c1a08053107a 0x1e2a029c2eb0126 0xb0604780c1922e 0xd9c02a838916e9) (w 0x2e6a1a0c865111e 0xd0430f885706ce 0x79442543418606 0xe4c1ca873f03ea)))) (q (q (q (w 0x21641c4c2bb17ba 0x19dc160865d05a6 0xe2c13a832e87db 0xb4c5ee853b0ba2) (w 0xdac02a86770606 0x16a43038c391106 0xd041f683890cba 0x19dc68682c11872)) (q (w 0x16a416982eb0cba 0x22ac46483030c0e 0x14c17582d31692 0x1560ca856480a7) (w 0x2244197838b0515 0x83c10581d711be 0xbec4ce8b751766 0x2c8c48b8cf284eb))) (q (q (w 0xdf445588910722 0x219c169827506ce 0x245462d87d684eb 0x14c463428b8cba) (w 0xd063a0810a80a7 0x2de2029c05310e9 0x1f7c18f832705fe 0xe26436837d1656)) (q (w 0x4ce09986970819 0x2e021f6c0390df5 0xb4c32e8393072a 0x1e740fa87d688af) (w 0x130632e83d312ba 0x2ccc505801d1041 0x20bc41487890f96 0x2dc32e84c70d42))))) (q (q (q (q (w 0x159621f862689eb 0x175462d882b0fa6 0x1c243e384f518c6 0x1cfc3038677151e) (w 0x1bee1ca865d0726 0x131c3818737020d 0x1cf462d80010026 0x1e7c48a828b1676)) (q (w 0x1bec0cf83d30f3a 0x19741c9873f016e 0x2c4c4aa4013872a 0x2cec60288350876) (w 0x4c20184d90bc6 0xe4c05b86070cee 0x24941884013872a 0x131c27a8af68517))) (q (q (w 0x2cca201c0b70cba 0x16fc3c4826b05e6 0x1e9c411882f0a8e 0x1dc4166865d18ba) (w 0x9ae50d82d70e4a 0x208c4ac850f12a9 0x1f742018a1b143a 0x4c16b8a8f0e12)) (q (w 0x19dc32e8393072a 0xb140c7826a8027 0x41a135cb9d098e 0x1e7c39e87690e46) (w 0x100e0cf8ba30072 0x10ee5cb8d090819 0x210227ac899108d 0xe2c19884f501f2)))) (q (q (q (w 0x13d61c888ab0606 0x1a8462d84c718c5 0x19dc074879d122a 0x20c2074c65d159e) (w 0x3a457584d90bc6 0x3d4035806d159e 0xcc4197823f108e 0xe2c169865d0a46)) (q (w 0x22ac18183950726 0xbac04984f50722 0x2dfc35440e980a6 0x213427ac5ad0a92) (w 0x18042e885dd0c3a 0x24543b486cb143a 0x1e6c3ce879f12b2 0x143e16986770796))) (q (q (w 0x22844328b55111d 0x28c5a145bf895a 0xbac3848b6f0982 0x39c0ac44c18cee) (w 0x1f1409886990d2e 0xc0c1b584c100da 0x2ca2073c093036e 0x128c07341318626)) (q (w 0x16fc09888ab0126 0x219444787bd0f72 0x187425f84c709ea 0x180430585d10bba) (w 0x2e7450e86a118b6 0x1da43658cf30f16 0x1e7c4ac88e9122a 0x24c1e5879b0f3a)))))) (q (q (q (q (q (w 0xb4c33b865d05d6 0x14c17580e90a1e 0x20843c140e78cba 0x34c066886f10aa) (w 0x1b401e8a8f023a 0x3403581af001e 0x3d4079823f047a 0x22ac1818331065e)) (q (w 0x128c33b838b0722 0x21bc2568ab4819b 0x7448040e98126 0xf2c1888461058a) (w 0x6343ce87890f96 0xbd441788290332 0xfe459d864905e6 0x2f426d87830f16))) (q (q (w 0x2baa098c6770cba 0xf34305816705ae 0x1e943658acb0796 0x19dc411882f12b2) (w 0x2874256881082b3 0x334074813102b2 0x24c29180e7107a 0x33632e805305d6)) (q (w 0x414081841307d9 0x39c697824a81cf 0xe4c2d581e7153e 0x1c2c3e5876d072a) (w 0x1e941e98ba31052 0x19dc32e869f105e 0x36431a40e785a6 0xd9c1978321047a)))) (q (q (q (w 0xc0c1c588a110ca 0x39e2ee80e681d3 0x19dc160849901d1 0x15fc07383911156) (w 0x14c049852305d6 0x82c67f40e7819a 0xdf44ce8b75043a 0x228444780e990ca)) (q (w 0x18742e885dd09ea 0x1b2c6798a1d0c02 0x1e7c4ac89150ed2 0xbac1e5879b0f3a) (w 0x19dc16082d30cba 0x22245958bcc8207 0x26745ba802b10be 0x3340738102820b))) (q (q (w 0xbd44b9405380a6 0x2ccc5248b9d098e 0x1e7447489151676 0x115c15d8cbd0c0a) (w 0x19dc1758053016e 0x14e4648875019a 0x1e2a066c18f1729 0x39e0ca80b10682)) (q (w 0x14a081c21d1571 0x24a029c0931836 0x2f6c43341319836 0x6365ed889082b3) (w 0x231444482cd1299 0x2aac42341999192 0x237a0d7c0530126 0x2fc40cc41b7974e))))) (q (q (q (q (w 0x8fe4ef88c68333 0x8fa125c9df11c9 0xdf407841998332 0x1d0c44988690422) (w 0x24543e9864b1776 0x20e441a88370f4a 0x1a0c3038b650b4a 0x277c67c40f19156)) (q (w 0x31540a3423f877e 0x217c2d7859b06fa 0x180411f8211118e 0x25643d286cb0796) (w 0x1543a18823105e 0x1a0c02982eb0126 0x92c33088ab0722 0xbac049866101e2))) (q (q (w 0x3a467b40f180a6 0xe4402a83bf1692 0x3a64ef88de80ab 0x22ac07888e100aa) (w 0x14c17580930332 0x7440974055835e 0x24344ac8b0b0d96 0x253441182d7058a)) (q (w 0x177433b8a1d19ea 0x4be12180f18c0e 0x14c0498235109d 0x4bc029809313be) (w 0x2e24029414780a6 0x14a0a3c14710a2 0x3343af412f825e 0x8040f6882118d2)))) (q (q (q (w 0x277c4518a491666 0x6661c98395019b 0xf3430581670199 0x1e240cc86cb1596) (w 0x208c41789590f4a 0x14c1758093143a 0x33609785dd0cee 0x63c2eb412f828e)) (q (w 0x4be09788c8828f 0x14c04982351099 0x148c00980e88333 0xf2c13583cc8027) (w 0x20d43d289151676 0x19dc3038b451072 0x66400980e9016e 0xd0c09788e11142))) (q (q (w 0x273402982eb0126 0x228a009c45300aa 0x1d5a074c841174e 0x69c255812b0e8a) (w 0xbc405680bd068e 0x59c16b80e9161a 0x1e2456583cb079a 0x20bc3c689590f4a)) (q (w 0x1774078869f1046 0x90c17580930a46 0x4ae1c8868300a6 0x128c1488cbf11c9) (w 0x148c0958851114a 0x4ae02982eb0126 0x1dfc4ac8b650495 0x4ac06688a51706))))))))) (q (q (q (q (q (q (q (q (w 0x33602982eb0126 0x148c4268291036d 0x2b2c2558c108257 0x256441483470d96) (w 0x67c3bf88ed0f1a 0x4ac5b38b83031e 0x33447088a105e2 0x4c45586830722)) (q (w 0x273402982eb0126 0x1552009c45300aa 0x4c400940558b86 0x16c462680928027) (w 0xf42009c0530026 0x293c67940538c82 0x105421f4093859a 0xd6a066c6250c52))) (q (q (w 0xbd418a412b8276 0x1914230412f815a 0x4ee02182588263 0x323a014c42d0051) (w 0xdd44d341678d1e 0x6be24d8ae68333 0xa0a0dbc54d0bf5 0x197c50e41d18676)) (q (w 0x4ce1b5813283db 0x3ea11fc3831931 0x199409740fb860e 0x35624e80d4825f) (w 0x2cd2125c30b1581 0x19840fc426b8672 0xa4617d83c283f3 0x8ea147c5a5051d)))) (q (q (q (w 0xdac570423b8cb6 0xb160378c3c8577 0x293216bc495181d 0xcec63642eb8cb6) (w 0xc4e2d283a085eb 0x2aa2159c3050565 0x19401143418cca 0x14e31780528047)) (q (w 0x187a1adc63b16e1 0xcec69243a185fa 0xf4619c8ae88787 0x29ca011c4070045) (w 0xdb442b43ed843e 0x177c5e343f986de 0x1114393441587ca 0xe2c4b68846885b))) (q (q (w 0xa4a22bc3911156 0x84552429393be 0x3e424e8cd3022e 0x20bc3d283cf0312) (w 0x1b5a24cc6370f16 0xefc24c849d165a 0x126e16988c70933 0x219c07c849d1759)) (q (w 0xbf4623849b0983 0x6ba24dc01f1136 0x19bc1de86f70802 0x25ac528849d056a) (w 0x12b437b41af85f6 0x12745a142b5928a 0xbec24c84c1019e 0x6be16983bf035e))))) (q (q (q (q (w 0x584136807f1755 0xd1c50c83cf03ce 0x182c3c687a50e16 0x208c41788290c0a) (w 0x1d0c5ec8d07153e 0xad445085dd0b56 0x22ac0d788a51146 0x1b0c1df82d30936)) (q (w 0x18e431b863d0c5a 0x115c0098667003e 0x8d456b4161908e 0x2d6456b41af90fa) (w 0x95c45141af835e 0x5840d7801f10de 0x199c36183bf108e 0x2efc20041618026))) (q (q (w 0x29d407c849d158e 0x584423801f1136 0x9d20b0c0130d86 0x18b436189370582) (w 0xcfc00986670c6e 0xb0446441af82c2 0x4c31b885f04eb 0x2de45ba42b582c2)) (q (w 0x3f411e82b506ce 0xbec1c58331065e 0xd9408241af835e 0x18b4434809310ae) (w 0x18dc0d78275067e 0x2222082c1610026 0x3404982b5840a 0x2cac5ba80d91192)))) (q (q (q (w 0x18b40d7810506ce 0x3660b0833f0026 0x23245a880931111 0x22ac1c8827510be) (w 0x18b40b0833f01b2 0x36600982fb0c6e 0x4160098667118d 0x364082829310e9)) (q (w 0x114206cc6c3077e 0x7c44d410581fa 0x36600980d9035f 0x3b454081d70665) (w 0x23640d1849114ae 0x1a3c1588c1b0716 0x1da453d833284eb 0x3ac52b879f01da))) (q (q (w 0x349c46181a30922 0x25fa149c33f05a6 0xe2c1498549134a 0x28c13a8c1b1002) (w 0xda43538c2503c6 0xbec19f82d30486 0x28c0b48a5684eb 0x217c1c08b75068e)) (q (w 0x23c44be8b4f069e 0x1e6c3ce87a30f1a 0x230c0d1849101d6 0x9d445583911836) (w 0x18f431b863b0cce 0xb4c06c80130c5a 0x21d2075c161067e 0x2eca0b0c8c710c2)))))) (q (q (q (q (q (w 0x252a0b4c87d134e 0x16bc11c8cbf0b06 0xe045ba816910ea 0x4c3338161027e) (w 0xbec07580d90d86 0xcfc19d886e81b3 0x3640d7801281d7 0x58607c885081b3)) (q (w 0x221c405838b0885 0x30e42f286310c4a 0x5a630386670cee 0x5a20d7cc191595) (w 0x2d0a13ac2c70b52 0xbec25188c101ae 0xefc56b884701b2 0xa4e423869b0d86))) (q (q (w 0x2b4a160c49f18fd 0x15c425d41db83b6 0x29ac2518a7511a6 0xefc2bf86670366) (w 0x23921a7c2430d86 0xd3c469836981aa 0xef606c8293108e 0x110e468849d177d)) (q (w 0x29d422184a10305 0x1b0c1df834f077a 0x211c149824301b2 0x3c633380f0869f) (w 0x32fc42743bd8cb6 0x125463e884d077a 0xb0416b4443907a 0x20f4221885108a3)))) (q (q (q (w 0xd3c06c86c31092 0x35c2508b428887 0x234433381b288af 0x21dc469825714ea) (w 0xb040c144998d86 0x1264250804110fe 0x36436183bf0526 0xc8a020c443069e)) (q (w 0x13a4099418387da 0x2cdc35f429389f2 0x2c8c48d855e8583 0xd3e2d581f30bc2) (w 0x17743238ab103d9 0x19dc19c85ab17a6 0x36444e43ed8cbe 0xfb224cc0410887))) (q (q (w 0x4c46043ed83ee 0x17440f6449b803e 0x126624d84988947 0x253424dc0d51145) (w 0x3c407444c194be 0x3a632d84c10486 0x2442078c6670935 0x6cc07488a50dde)) (q (w 0x228436183bf01e2 0xefc5b981b281d3 0x15fc074801f0d86 0x126e02088470932) (w 0x21f2260c3ed01d1 0x126424d84c101aa 0x12ea260c041108e 0x237a25dc49d0afe))))) (q (q (q (q (w 0x126426084bb01aa 0x8d40d944bb908e 0x8d600f86c3077e 0x126407484bb108e) (w 0xda225dc041108e 0xefc0d989110dde 0x12ec24d801f0d86 0x104423849901d2)) (q (w 0x211c24c80e9046a 0x15fc56440e98082 0x8d425688a2846b 0xefc36180f10366) (w 0x1a64518847081e3 0x196211ac64f0d2e 0x2b221b4c4710ace 0x1b0c1df81b3095a))) (q (q (w 0x10442380f1003e 0x32020c0e90932 0x1e7c65e40e9805e 0x16dc3dc80b911da) (w 0x1a8463c86cb083e 0xb44417883903da 0x2302078c677003e 0x17ac65640d981b2)) (q (w 0x11245db42d18cb6 0x173c047441f892a 0x321442f865b0bba 0xefc24a84491892) (w 0x226c06c80410d86 0x156c31c8aca8933 0x29844ac870b0716 0x341f188231052)))) (q (q (q (w 0x177406f8c31143a 0x3f42838ae30a66 0x24ec17d89130b46 0x1004451867112e2) (w 0x112424a865b10fa 0x24ec299825e8937 0x3f411e8ccf001a 0xbec224895b065e)) (q (w 0x12b648984950ce2 0x8f44ce83650565 0x32c00687df0aa2 0x1254436818301be) (w 0x65442a44bb85f6 0xe2c25d8c8517fe 0x126c4ef886f095a 0x196c33b86c3077e))) (q (q (w 0xef46248449092a 0x36402086c3077e 0xdf45d244998932 0xbf41b38a908937) (w 0x97c064800c895b 0x1306278898d0977 0x130227ac25f19d9 0x1264462450f840a)) (q (w 0x14ce66b88928933 0xf3224cc4991191 0xcec0ca80af16ee 0x143e0a4850e8acf) (w 0x21d465f83bd118d 0x160e3ce8b8a877b 0x12641f684950779 0x5721dec8c501b2))))))) (q (q (q (q (q (q (w 0x12ec23943ed81b6 0xef61de88c888e7 0x264a24cc22919b9 0xbd617a8ceb014e) (w 0x1e943c48ba3151e 0x7c04844bb8676 0x21b416681688b37 0xe842d1816990fa)) (q (w 0xcfc075867118ea 0x9d444445b78606 0x9d61d08303118e 0x24c4ac862d035d) (w 0x14ec1e588910f36 0x24e200867705a6 0xe842d1827502d1 0x127c181867118ea))) (q (q (w 0x179460c88ae84eb 0x30644aa43a18cee 0x2164047879b12b2 0x228c1d088830a1e) (w 0xe8624f86770802 0x1a5c34c831b0469 0xe841c5853a8637 0x253a1d0c6771146)) (q (w 0x297c18d83a10a92 0x16dc181827510de 0x3641de8041093e 0x256433381ae84eb) (w 0xe4413d8092835f 0x6bc3cd4093867e 0xe44020833f14fe 0x6345e78159118e)))) (q (q (q (w 0x364020833f0126 0xef463a84011156 0xd1c0908a1a8127 0x18c43238b2118f2) (w 0x153415982290b0e 0x654006864b079e 0x1e943c889150fa2 0x20dc42a80df0196)) (q (w 0x87c0c18839106a 0x199c3038b45179e 0x168c049887d02d2 0xefc33882fb18ea) (w 0x19dc1de80410d86 0x226c455839101b2 0x31f413a80d9093e 0x24e06c849f077a))) (q (q (w 0x20e439484a712a9 0x175425d8c63105e 0xb4c5d18bdd0bc6 0x566303865f0cee) (w 0x2cec63c84dd18b9 0x141c4aa8835122a 0x65405783d31276 0xcec33b815910aa)) (q (w 0x8ba0acc3950cbe 0x191c17985870172 0x137c3b180af062a 0x316c2f184a70f72) (w 0x24544aa81ed0e52 0x1e74486895911d2 0x19dc30381590f36 0x197c19d801f08a6))))) (q (q (q (q (w 0x23a405c41598726 0x23c201879d151e 0x21f443382d3015e 0x100432f833b02b2) (w 0x16a443a40b98716 0x124a0b4c8c702b3 0x60e22485131396 0x2e40c6c4f1046a)) (q (w 0xc0c24f85230082 0x285205cc1690802 0x215441c81950f4a 0xcec33b853b168a) (w 0x21f4078886682d3 0x3c632f833b02d2 0x10424f80b9031a 0x196205cc4010606))) (q (q (w 0x2e42a484490636 0x3641de849f0606 0x11244c240b98126 0x19dc5b28839106a) (w 0x1bfa0b4c2f10676 0x2c340b684ab014e 0x256447483471596 0x1e740f281f50f1a)) (q (w 0x21f465e8b290f36 0x19dc078813f02d2 0xe4432f833b003e 0x1aa2078c49f05e2) (w 0x1e740f189150946 0xe4432f8cbd1652 0x6540578ae482d3 0x2b64586418d8676)))) (q (q (q (w 0x261c26080a31752 0x5a442a84f10892 0xe4400f849f0cee 0x63419d80f10b5a) (w 0x10405c88ab0cbe 0x31f404980d9077a 0x24e06c83bd093e 0x2e632f833b05e9)) (q (w 0x32078c49501b1 0x1a6412f86590a9a 0x24ec5a980970962 0xc0c200856312e2) (w 0x112453341698892 0x1b0c1df86d6831b 0x24e464809301e2 0x1ef2078c1fd05a1))) (q (q (w 0x217a0d7c5ef0bb6 0x154c21541ed8786 0x11cc35f8c310612 0x1bbc070423586de) (w 0x13ec25b823481c3 0x7b211ac4490d1e 0x230424a823505a6 0x231400f81f70026)) (q (w 0x4e5bd88751136 0x110c00f8c1b0121 0xf0a048c6c3077e 0xb5a0f6c2cd03fa) (w 0x24424a844901c2 0x1a3c361801316f6 0x5a427781828027 0xc0c4ab85490802)))))) (q (q (q (q (q (w 0x24422484950d1e 0xe44455801316f6 0x4e04980410d86 0x231442f81f70acd) (w 0x198c0e440919136 0x7dc5eb40e18346 0x60e60d809282d3 0x2fe435381db090d)) (q (w 0x72606c84950892 0x36424a82350121 0xd3c44440918392 0x30c427a83e313b2) (w 0x244c2c786590d56 0x112417d841f0ce2 0x24fc4638495118a 0x12544fd88c310be))) (q (q (w 0x72619f86c301b2 0x231446181f701c1 0x24445581c91136 0xcfc00980930306) (w 0x1002009c8750082 0x3860c6809198ea 0x3643618c1b092a 0x362009c0130126)) (q (w 0x24c361801308a2 0xd9c1b288568027 0x21641b588828127 0x19dc40e40d98126) (w 0x6363f7826a8307 0x197c51480af0515 0x76e05e83108393 0x1c0441081e91489)))) (q (q (q (w 0x2fc0fd8310846b 0x15da135c235017f 0x16c099427587ee 0x99c50c405b88b2) (w 0x19ec4e8413385ee 0xace26c8b988517 0x1c0a145c65d0515 0x1a8c28286790836)) (q (w 0x2454145865d0d42 0xb5e0498b7485a3 0xbd633d84c70859 0x321a184c6eb13fd) (w 0x2672188c9c50fc2 0xe2c16b895b0692 0x1f2216bc09305fa 0x2f9a073c0e70c82))) (q (q (w 0x50c03c80110842 0x1f3c38987550222 0x2c43c586a3155a 0x10745f3431b89b6) (w 0x50c22d80790022 0x1c4c3aa87cb0222 0x2c418d882f1052 0x2ab43c5401189b6)) (q (w 0xf4c3ce88f1122a 0x4626d80b10022 0xc6e4468d1f13fd 0x47c33a8a03112a) (w 0x1d3c48a81410f16 0x5401d434989b6 0xe7402e816f020e 0x1c0c3dc87950e36))))) (q (q (q (q (w 0x5043a887cb08c2 0x222450182b3023e 0x2c41a1865d0716 0x19e416984db0516) (w 0x1cec3c586750c82 0x12441a4879d07a6 0xe2c16b80b10022 0x1cc51e403b8026)) (q (w 0x1d540a0814302d6 0x1e741e9803b105e 0x4c00884910692 0xb5c26d80b10716) (w 0x27141a4403b8686 0xf4a02ec0b10026 0x1743ce803b0536 0x21b201dc38b05ae))) (q (q (w 0xcfc367889500a2 0xe2c00981010076 0x1a5461f886a8077 0x41e2f786a280bb) (w 0x218a16bc2cd0075 0xa441b3886b0612 0x17c1ce43498716 0x19d40098348869f)) (q (w 0x24542f2828d0d3e 0x197416b83d30f3a 0x1794418428d8076 0x136c01d865d05ae) (w 0x29845bc428d851a 0x174440886b018e 0xaa42b2405d8d2a 0x144435405f80be)))) (q (q (q (w 0x31e1a1836710e2 0x774006802b1339 0xd4c4fe832f0132 0xbf402e80c706aa) (w 0x17c3db874a80bb 0x20ac3e987cd025a 0x305c0b584db0d46 0x28f415486250b46)) (q (w 0x50c0b58049009a 0x20ac3aa87d30282 0xd0c2f286a3105e 0x1741e084db0162) (w 0xe2c01d828d067e 0x1012024c1010026 0x1f2c39785110826 0x20ac3208645088a))) (q (q (w 0x2c435187cd1052 0x1d340d7404d89b6 0x2c645578947025a 0x20bc41487550f96) (w 0xa2c64940998cba 0x1342f785db0132 0xc4424880b10026 0x2c44e287e10a62)) (q (w 0xaa415084db0922 0x3b4084807b147a 0x1f840b985310662 0x12444e283110e76) (w 0x17405884db0092 0x40401d828d067e 0xbf41a1838b0026 0x1c7c3e0805e8077)))))))) (q (q (q (q (q (q (w 0x189c00c8417009e 0x1dec3e9827f04fa 0xaa42f2882f1056 0x6402740498542) (w 0x17a00cc27f04fa 0x1c7400c8775101a 0xacc3d38a270f82 0xa84024828b192a)) (q (w 0x17941a1865d147a 0x67c0c781950026 0x12601d83c50346 0xe2c02480930521) (w 0x41a01dc03b032a 0x38c5e1404989b2 0x17619f8294809b 0x256c36f84810cdd))) (q (q (w 0x2de410b8bc280f7 0x3f443a8a61001a 0xe1c30d409392b6 0xefc08080fd0126) (w 0x24e4ad869b08a6 0x1104213840904f1 0x344c68e82e3102e 0x1c5c08440998012)) (q (w 0x271462f873b087a 0x9c04c88790922 0x38c59781c7001e 0x26745e1837d0146) (w 0xefc08080fd0fbe 0x256c07682fb08a6 0x9e184809304f6 0x9c049cbb91185)))) (q (q (q (w 0xe3c1c6838b0612 0x232a013c03b1156 0x9e01380c78026 0xacc4ca8c5d1741) (w 0x1724337410798b6 0x271439d8a5c8213 0x2f0c07380a3173e 0x1b4c2428463091e)) (q (w 0x3f402884010212 0x2984544864f0202 0x194419880ed1a26 0x9e013838b17ee) (w 0x9c5fb809310e9 0x9e063803b1156 0x2a243a98af10c2d 0xb3452f888301b2))) (q (q (w 0xa6c16680110606 0xc22008c0270716 0x164c200403b8716 0x145c53683fb0dc2) (w 0xec32780938dd6 0x144075403b8716 0x3ae0b281e081cf 0x19743cf8829020d)) (q (w 0x2f32083c28b0676 0x220c06c85d10426 0x1a8c08282bd14be 0x245442c8b251316) (w 0x1f8405180b10f4a 0x68c64483110fd2 0xa2c6484105899e 0xf4c3ce891505a2))))) (q (q (q (q (w 0x141c0b986e30022 0x68c1c58013020a 0xec44f84cf0922 0x1ce2008c8ab004e) (w 0x2a46548cfb0e36 0x1f2c4be8b25034a 0x20a441687a50e26 0xe3c5dc86a1105e)) (q (w 0x1974008867d071a 0x227c26784910346 0x40407380270076 0x109c40b4011804e) (w 0x15e02b89f50426 0x44082c1d11185 0x20a408340118076 0x2ee438b410791da))) (q (q (w 0x33ec085810f016a 0x12440d183d30102 0x39e08080e68213 0x25f405485310212) (w 0x20b43d287130f96 0xe3c350882f1052 0x68c24884cf071a 0xec32e889f112e)) (q (w 0x9c00886950cea 0xe341c78106804f 0x74405b88ad1242 0x4434a80270676) (w 0x46063865d0076 0x9e34486951161 0xa1201dc4d10281 0x5422f86410c8a)))) (q (q (q (w 0x444288852f0e2e 0x2a61ab87d9128e 0x1032083c1cb0279 0x42669186bb15da) (w 0x236a087c51d0979 0x44464413d8612 0x2a1c372807a82d7 0x7cc124407b8026)) (q (w 0x2be427f41af8b56 0x1ea0e3ca011a42 0x1ee0b5889b0716 0x10320b5c23f0819) (w 0x34840e8c6bb0b82 0x1b7435e8af903bb 0x1b9469181d083c3 0x9e638b811083a3))) (q (q (w 0x21fa0e3c1c70d79 0xb4c054428580a2 0x199405b833b0026 0x25f44918a5b0efe) (w 0x4f2054c1a30f0e 0xe2c54b428d8922 0x15a148c0b70676 0xd5421d8289028a)) (q (w 0xf8c01f821306a6 0x2fd457887c502be 0x28f4532887f06d6 0x192415e82d31126) (w 0x2ccc1e9898b034a 0x1cf447488f10f3e 0x4c1a182910e76 0x68c008833b0716)))))) (q (q (q (q (w 0x1e1c52d8a96807f 0x2dc19d838b18de 0x42c179873280af 0x23a439e812f1666) (w 0x29541e9879d0f3e 0x2dc19d80610536 0x1cec26889b080c3 0x18401f829110d2)) (q (w 0x2dc19d80571162 0x4f40d1828d00f6 0x307a01fc38b0022 0xb4c13c40619042) (w 0x1e7c09e8b25034a 0x1e1c52d80eb11da 0xe2c14682ef1666 0xe3403d833b016e))) (q (q (w 0x3400783031162 0xfc0088305060e 0x3c0d1813c801f 0x15a007c0110716) (w 0x1ec00780270ca2 0x24c46d40278022 0x68c2488026807f 0x44327838b007e)) (q (w 0x1843ce400f801e 0xe740d280350f26 0x4619d8013147a 0x111c13685bd1029) (w 0x2a45c787710006 0x248c392870919f6 0x1dfc3c3882700f2 0x4463782f116ba)))) (q (q (w 0x42c0758665003e 0xe05b833b0222 0x2cbc087836f0211 0x21e2008c6e51402) (w 0x7f40f788d714e2 0xd607688b6804f 0xfe5438a011185 0x15e009838b001e)) (q (w 0x215201ac0350b31 0x7f4551886514e2 0xf44413895d0c92 0x1ec05b833b059a) (w 0xdbc00886df0a0e 0x4c54386e503c2 0x15c248800f0716 0xc3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,46524947464106748749918594744306630681),(2,15717659148632994053505028),(7,9408974431431575461913),(8,631425893817862389086529265689),(9,1040449),(12,6085386449600359341903236829511696),(15,974901),(16,972865490711134341),(17,340316931007193313763440874919893052563589),(19,9445741824835936690213),(20,15302434957),(26,693323497920332566018231017497),(29,85837312243812533516058644),(31,1148557005952106592),(32,8523358232),(34,2097176),(36,1711436583582408749),(38,64079746899606140114583684),(40,140199075184697),(41,56494705144215067146147939322301743124),(42,1067479570826682530),(43,9408271869889705664537),(45,66498963701488990584733843),(46,11806353092075116109849),(47,911225422667816618447591571503),(48,77075920465557883942445081),(49,213858098855952),(59,15637995689),(61,9408222319298554003481),(69,140754602696892),(71,1441187617638162457),(72,15369699527),(74,124824616366432827151122451),(76,347125236416208155602557136918079840813189),(78,119859250946199),(79,810717758425079833),(92,119997251354087041779703833),(95,11363577186163293003781),(96,1445724208050642973),(98,990910679572750483),(99,2080833),(102,111233572112016556949897232),(106,15503892633),(108,851283137400242204),(112,1144040214467641557),(114,954862087519273109),(115,1148516865388519449),(116,108312969625746),(117,84628054283738580041015316),(119,66498742336053757865033852),(120,38388006927212796845662253),(125,945843343459516563),(129,842272647731642501),(130,8264704341708907126809),(131,304924906046613268183624377838170981662860),(138,53198971810228306418278551),(149,41543222946071605709378039526515245202),(150,10404346509174138716187),(151,1387155418232823827),(152,102762974757775526815367188),(153,11585127269531094720547),(156,139100905971740),(157,6494015113553259995281),(163,1765446791144415257),(164,65289853522529363233710237),(166,1603346895064113193),(169,37178453918299658727628836),(172,11275149415),(176,138548599554072),(177,12986944727638819987479),(179,139104060186811),(180,11363649245406799765545),(181,9335178529861367341213),(184,107598678072269438676475945),(186,97318457319579),(190,2097248),(191,619035913036677177452637946002),(193,208915733127269),(197,85837127659277656353087508),(198,11400380600668360351776),(201,693273020434064475570141560849),(204,1139516820744904867),(205,12986944727638819971089),(210,1441205211435040785),(212,95668317429913),(215,89464237146013418689732646),(217,1144037463540572278),(219,1031441426414936227),(221,125358553669749),(225,14497145001),(227,633902378470293651123099631772),(228,314474552489270128004347174937),(230,77077138410093290701660308),(232,9408979025752590336188),(234,124825206662251983023669283),(237,11363577186163292930077),(238,9445872513900009439420),(239,124807321895075),(240,9445881522749269590204),(243,107598678076773038303813667),(246,3726535066005186781209),(248,732891937394506636878170759173),(252,107598235323386772274356229),(257,15369314457),(258,102815948365981),(260,129757741392035),(266,1157550457016320096),(269,9445872482560639344809),(282,983017483092640513862955843588),(285,11400650846886532259876),(287,1139548158436941981),(291,107598678076771388835045412),(293,57430913249726052638556307),(298,139101174456489),(299,15503532185),(301,122059079704743),(302,1603338098971156525),(303,990910679573217413),(309,983017483092771119901954121746),(314,8707908163813708038348),(321,4612122914324245553177),(322,9408974468269174366248),(324,71636086715060426458071173),(325,208915598630997),(327,4685936921014551617581),(329,8154420250116200046739),(331,14093884498194169970782),(332,999917877821161638),(334,108203214755541699262816303),(342,4685936921012739637293),(343,131403519107230),(344,9224407969235293659304),(345,208915598581837),(346,102815277228076),(349,463042169349179571497212215443),(352,9335178522164786069677),(353,13134644785965663854597),(354,2804112281281264459785),(356,732891937394493123879929782280),(362,15638257704),(364,19344621101943065130811408),(372,797232803100295327),(373,114861087508179586827198500),(374,103065206019002957306298388),(378,15827869416879370706970),(380,92363339276313),(391,9445872506201146138781),(393,38387674903834968296128548),(397,77078245228247960320213036),(411,1581152),(416,2535603290470620616562527376277529),(421,777511577077821967731574161436),(422,584365431650461100515561529484),(423,11732696719070832345105),(424,9445881521099197137074),(427,220455168622608),(428,107598382910851808959569961),(429,7261360160768925170637046458630148),(436,619040448021282386037536604338),(452,815243902067245096),(459,1720444884563222575),(465,106115691405456),(468,12953575568),(481,2398315446753187569689),(483,1153060607123480733),(488,2398315445104255696916),(491,106114550341785),(502,66498779238544706290942085),(503,1031441426817654932),(505,117108861280405),(506,12953542679),(508,1139514622123278364),(522,7221379653189394876017876119691284),(524,3880792469168727834830343107793970354310045716),(536,139103926198429),(537,9445872513898734067869),(541,70729687574825176061591709),(555,117110136520857),(557,12544200349672429617172),(558,8264988121268969275420),(569,8117540287063797285021),(574,13171497718624746381348),(575,15973802153),(579,8412688192243150135444),(587,14295810201),(588,1612380484343226469),(589,815246651652546708),(596,10404346509172259651611),(598,117110539198621),(599,124826092304153396034289690),(601,121510733480134),(612,408356786708674301568382375699105685045252),(614,309521886338780708079623577641),(618,1482869),(624,2352920464969006630196708823474196),(626,14563876960),(634,8117540287063797440674),(640,1135030266232471708),(642,15385147558010628513860),(649,123709756735686),(652,11946631231),(659,943348697831724533325943808089),(665,9297974255401676275756),(666,65289041676625739242455173),(677,1062978720246833316),(687,13134568226422339960868),(688,3394597273062768812051),(691,2398355981898612973593),(695,77380587633865579531042981),(696,1157551012611268761),(702,141295700672576),(704,1153061709118161007),(705,15348127954228490993689),(709,8412688192243149996164),(715,17114833049),(717,9371954912322101698613),(719,14899789971),(723,107598678076772488548032553),(732,107598678090285486655184964),(738,465521676315952699018717667461),(739,1126031314254446770),(741,35062649252996133012480020),(742,2105461),(745,13134604256868827963428),(755,11068393247788337758237),(756,11806353092075854307353),(775,1148547663124029610),(778,90673421260580225223573545),(784,9445872513899740758189),(793,17114816716),(810,8375812720143709257879),(832,1126004373065261210),(849,208915598770268),(850,886400735498763035597200678959),(857,1157541660923265108),(866,37783433390989184003276848),(872,1391681012522451052),(892,3099395315890317836292),(894,216056316706820),(896,218255339962372),(897,220459195646028),(898,217706389553168),(899,1157531219052994710),(900,224853215133712),(901,3449189),(902,93394131737694472273362980),(903,3481897),(904,14295203904),(905,3547417),(906,117110606307475),(908,1475892658180773191684),(914,215507366297616),(917,7261394825205866787612266485497872),(918,1873533183275237424),(920,7859114700806403817619),(922,31406682905307853997108932896654491693),(926,3449113),(930,3186971),(931,3219739),(932,76472380379406792505098386),(935,3416349),(938,3547421),(942,12550791337),(948,3449129),(949,2535603292888878138220547728941076),(950,3547433),(951,3186987),(952,3219755),(953,32038231518424479794610180),(954,3416365),(956,3481901),(957,3547437),(958,106114751766686),(960,140202900865211),(964,3547445),(966,3383611),(971,3350847),(972,4612172439626294001684),(978,3547457),(979,216061149134924),(981,3252549),(982,3318085),(984,58280156692551),(986,32040113293506471346151428),(988,217710416576588),(989,8264992624863697272860),(994,1126002722790940816),(997,3449173),(1001,3481969),(1005,37783433323425291303297065),(1009,123151275696153),(1010,309521886338974385956365025316),(1011,92369782382724),(1014,3416421),(1016,3121509),(1019,17249050688),(1020,56219662820551979075739680),(1021,8154447272264659714180),(1022,990909029164671124),(1023,130307497607341),(1033,309517654655852325396332036132),(1036,11363446580124294914068),(1037,140200350539946),(1038,208915598884965),(1039,97867676197011),(1042,37782916796574630708224025),(1048,309520072655024979795715162144),(1049,140200283291802),(1058,743162666180993125),(1069,7121294495048188510236),(1072,15503532188),(1090,1148515772857000080),(1100,12752167065),(1114,954868685662224433),(1115,17114292374),(1117,17114382489),(1134,1153027620096811165),(1140,3416373),(1141,1711436585663037499),(1142,3449141),(1143,3911115109376611991556),(1144,3416405),(1146,139103926198485),(1147,3481957),(1148,140204712665276),(1149,1126025815018324131),(1150,147886595784708),(1151,386576056485746841128533113405176614617092),(1152,1697253593662491852804),(1153,257511175282179366483094929416),(1154,1053968771944571045),(1155,2097305),(1156,1360019),(1157,1130529961582698643),(1158,3383655),(1159,106114818883728),(1160,17181614233),(1161,2097365),(1162,3416445),(1163,3121473),(1164,309521885637894506920878211097),(1166,1715907196317270048),(1167,584378427639960483573290868876),(1169,3514709),(1170,3121461),(1171,93091568209845899315527725),(1172,93091568007182266615046185),(1173,106390084249006641569308697),(1174,139100369002653),(1175,1148555909058437317),(1176,70730314827175176548343986),(1178,9335178530960543547549),(1180,14295400541),(1181,14899912902),(1182,1211524377943007266),(1184,1126024166355148978),(1185,71335257478450640177545429),(1186,17181761765),(1187,102762974748767778006278164),(1188,1900757),(1190,572025879065829424),(1191,137454121820338),(1192,125906229436562),(1193,815249400431583365),(1194,1720444884832018526),(1196,3383679),(1197,12752167062),(1198,19647110842791150504640532),(1199,106115557138476),(1200,9445872513899338145965),(1201,117112149655684),(1202,118761350283417),(1203,125908578640025),(1204,17249050750),(1205,12752142489),(1208,118761551610006),(1210,103366240968851),(1211,309521886338924840862301749280),(1212,3121521),(1213,15571001497),(1214,3514721),(1216,11843246596168608317472),(1217,117112082825364),(1219,14765695124),(1220,1153061709319864508),(1221,11806353092075854340121),(1223,1139516820744978580),(1224,1135036313747824796),(1226,3911115109377417396240),(1227,911156513748556168739032530974),(1229,140204713033918),(1230,12617949348),(1231,114852565098911132447055901),(1232,85838345315523856779345932),(1233,990912329042010260),(1234,125906699329699),(1235,103366241099939),(1236,3023205),(1237,16980287681),(1238,13614183541548704366604),(1239,309521886338974355166280843276),(1240,126033911292098154231930900),(1241,1153060608600219836),(1242,97867340628112),(1243,76473302856242410617045036),(1244,17114325136),(1245,106114617516182),(1246,9445881522747860492493),(1247,139101174472732),(1248,11342733462),(1249,37783211994028202860871728),(1250,15385147560759205765140),(1251,1711436585662906427),(1252,1711437685778587693),(1253,1126029114828538034),(1254,125358554120309),(1255,1153061709319864540),(1257,17249067132),(1258,140199679221910),(1259,1148557009979408572),(1260,139100369035427),(1261,631425288764845945698136006820),(1262,75564800543957035869487248),(1264,12953542695),(1265,140204712984792),(1266,17249067104),(1267,1153061708111863998),(1268,12953542806),(1269,959382731254734996),(1271,139105067155660),(1272,16980598988),(1273,1211514484351868932),(1275,9224218816401005355167),(1276,138001259675772),(1278,103366643851412),(1280,1148557009979449534),(1282,98960409042985),(1283,11069113823728717037580),(1284,13577375654783514107984),(1286,869297544030847129),(1287,208915598639155),(1289,846776247359053957),(1290,11806208975238309609497),(1291,792346912782272820948733657097),(1292,11585127269531094761514),(1294,1711437685778710636),(1295,13577290084191100739601),(1296,12953542809),(1297,13134644787066249322537),(1298,11363716799401210322980),(1299,213862125879372),(1300,14020097521899197440029),(1301,990912329042010308),(1303,8560320691625230835845),(1304,1053968221517553861),(1305,9335183030712350212309),(1306,9445872513898734166197),(1307,1139531116543770772),(1308,97318457319582),(1309,122607426191521),(1310,4648863265240255807504),(1311,103366643851428),(1312,106115422920868),(1313,9445602264932320223377),(1316,11363577186163292930073),(1317,2535603292888878138209550868021273),(1320,11946737817),(1321,93091568020694714965925929),(1324,3610679932141806442193270882902036),(1325,3514649),(1326,693275741587177865995402526740),(1328,12752068771),(1329,9335097462319832735908),(1332,1139540462862344365),(1335,11946737727),(1336,17181745321),(1338,16980385945),(1339,1139541013222342860),(1340,1900697),(1342,1720444883556614203),(1345,127006345076886),(1346,16980443329),(1347,16980598910),(1348,127006345150633),(1350,4649079440771953967120),(1353,129207918698628),(1354,1612358492500041798),(1356,6936791018365974118546),(1357,17181712597),(1358,1031430429688086701),(1359,37783433390988084223017008),(1360,2097377),(1363,4685950429615417294919),(1366,12544339963460102823956),(1369,37782916828106975730884644),(1371,7969952814327443783828),(1372,842272647731773588),(1373,118761551593620),(1374,1076487319769694377),(1377,227807566732857310913233305620),(1378,779215655408902277),(1382,11363757331797655191572),(1384,3763342978062366261264),(1385,117110136389781),(1386,106114751733918),(1389,104465551450281),(1390,118757994471572),(1391,19275915448145364442792380209073258516),(1393,65289853518020815200002196),(1397,29015916919841163728584720),(1399,8670825501388973645981),(1400,1058450378654703789),(1401,1058450378587480221),(1402,122060287819929),(1405,633902378470203585729769668789),(1406,12953542822),(1407,7121298999746992775321),(1408,12752142483),(1409,7221300425027028199148616990236708),(1410,1657385143259897873),(1411,563017030543646756),(1412,108203214782563847118823462),(1414,11363757331797856657428),(1415,1711436584052023349),(1416,93091900251239226087456813),(1418,89070979195029),(1419,1711436586065756205),(1421,13577290084189959725097),(1422,146090526637718666236546646020),(1426,11806353092075854364697),(1427,1153027620096811168),(1429,103366241001619),(1431,1008892082800304153),(1432,103366241132707),(1436,972875386315784340),(1437,15385147558008480768020),(1438,90673421170501635002310673),(1439,693275741697817789794676277265),(1440,38387305919409498479771664),(1442,1720444884832018494),(1445,1139541013557977306),(1446,99515802738716),(1447,102762974748764479068282905),(1451,1777760),(1453,13134644787066249257001),(1454,287221736335744992917825257492),(1455,126035128817723472588546068),(1456,140754400804960),(1457,1153060605781188768),(1461,846776247359086725),(1462,118790096327347690239860772),(1463,14093884496544901898271),(1466,12617949332),(1468,815240603533222034),(1470,11806353092076257083421),(1475,1441187619047669801),(1477,11806353092076257083417),(1478,14462814868371346866222),(1480,732891939054749633958316810245),(1481,1062975419295498403),(1489,1441187617638129681),(1490,103366241099924),(1495,107598678076774687773073476),(1498,309521886043776930733535469588),(1501,13577299091390623916077),(1502,1153060607526346940),(1504,31240529326605670009394665098037624917),(1505,12148048020),(1506,815240602996326428),(1508,37783433390985883588861993),(1509,1008905828776116252),(1512,309521886338974359564864340004),(1513,37783433323405499087339561),(1514,37783433390989184003276880),(1516,37783433336941040000933929),(1518,38388006981260940847939632),(1519,9445881521098995515567),(1520,1466500),(1521,8412706208291128754380),(1522,128657693253789),(1524,128108406833255),(1525,12752167078),(1526,208915598680141),(1527,103366241132713),(1529,9224227824150619857043),(1531,2089185),(1533,25692072022796068251238425),(1534,1445724208050897004),(1537,1657381293090267177),(1540,990910679572963476),(1541,16980312257),(1542,17114833112),(1545,693275741697817783197606526996),(1546,1148557008368713906),(1549,2072801),(1552,139101174407316),(1553,13577299091390623776813),(1555,2097257),(1556,17181761705),(1558,14093884494345342271579),(1559,12986944725439595782176),(1560,120960776315076),(1561,11806353092075854307345),(1563,22971287808256118655918084),(1565,1139510223473844393),(1568,106115020202148),(1569,7969952814327443783833),(1570,448179029088805865161474457692),(1575,11843363701851131650084),(1576,954846687443263509),(1580,4685972943763988004880),(1581,208915598835819),(1584,1032469801304868079467978063892),(1586,846776246620856452),(1591,11363577191111498047513),(1592,17114529985),(1593,140202028310681),(1594,15504023768),(1595,119697676230361338971242593),(1597,7969952812676565639318),(1598,15369699497),(1601,15385138550811373772820),(1606,9335178522163913654445),(1610,1711436585663029293),(1611,12986944728738331500553),(1613,1657384043479703561),(1614,127007888580761),(1615,11363748355934481842196),(1616,14647169687227289714692),(1619,162181052350480),(1621,972865491113812104),(1623,869292046204321945),(1626,9445872506202085826686),(1628,140754400804948),(1630,1441187619047645225),(1631,15503917225),(1632,126035128867282859900444708),(1633,1026937827122905220),(1635,815246651384152210),(1636,4705994451732586703593000288886933),(1637,105564391022645),(1638,864783497632882741),(1640,65288193085858804929790084),(1641,15503483030),(1644,140754603065531),(1645,15369674921),(1646,1612358492500041766),(1647,13134604257418516668452),(1648,115457101795695840645857311),(1649,139102516387988),(1650,17114833128),(1651,1153027620096925872),(1655,1157541660788949056),(1658,572025879065829412),(1661,207182077077110800),(1664,37783433264874648796110873),(1666,140747689590808),(1671,127005539770518),(1672,14093884496544902397999),(1673,140199679353001),(1674,37783433323401100503883788),(1676,1765467132109578274),(1678,11678179472),(1680,1153060609606656188),(1681,140204712763580),(1683,15301681193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13444d887e10a55 0x15c248806107f2 0x1b940f086df0a0e 0x2dc0078a870022) (w 0x4c1c5807b0676 0xb1450389ce8023 0x15e09f840f09fa 0x1b4030c56119f5)) (q (w 0x184435c806b097e 0x4c01f406d8b82 0xfc2488002807f 0x296c1c6838b001e) (w 0x444558c6f0f0e 0x30dc140400380f6 0x273c67d85d10002 0x103c02b84fd021a))) (q (q (w 0x5413389008003 0x1584561845b0696 0x1b435c810d097e 0x2dc000840d0b82) (w 0x168c066400185e2 0x9c000848f13c6 0xe0c3a387bf0636 0x2cbc0e8814700c6)) (q (w 0xcec500851d0a3e 0x4c54386e50dbe 0x1dfc3c6899b0c02 0x1de43c3892314b6) (w 0x65463787850fa6 0xc1e281a3033e 0x44455838d071e 0x31c1c5800f00f6)))) (q (q (q (w 0xe22e88788003 0x160a007c91d0d3d 0x2fdc0518003138a 0x1cd2001c00116ea) (w 0x24645fb87bb059a 0xc1b388ab0cfa 0xe42f865d0002 0x26745ba81d916f1)) (q (w 0xed41b3835317e6 0x2f2a008c2fb0d2a 0x22ac33e8919099a 0x19740008bf70022) (w 0x179406c8b74804f 0x22ac4e288310146 0xf3433e879d05a6 0x218c59784cf1232))) (q (q (w 0x1974001802717ee 0xe464830d0002 0x289c3d485dd07d5 0x141435180b50836) (w 0x19ec3ce8915138a 0x133c48c83cd0cf2 0x444f81a30922 0x9e0018bf7020a)) (q (w 0x1e7c455873d0069 0x236c0d183cd17f6 0xc01388a517ee 0x170c1a840038002) (w 0x3484275840d03ba 0x4c54384330d76 0xc37282fb0702 0x22aa013c89b10be))))) (q (q (q (q (w 0x285201ac00117f6 0x1a1c029403f8346 0x106456140538d0a 0xd5c3a587d50952) (w 0x14c1a2834704ca 0x782029c2f10cca 0x14a02bc36f076a 0xf240c7819f0fc6)) (q (w 0x1dfc3c680b7059a 0x1e7c01f87871246 0x14e0008c6f11da 0x1aec35e84eb136d) (w 0x14c4468383047e 0x31bc476879f007e 0x1a6c00080571156 0x9c0098003150e))) (q (q (w 0x138438c405397ee 0xfe40fd81e9192e 0x4bc52481110a0e 0x1cf44be86df038e) (w 0x1e7c3d183b511d2 0x124401f80350f3a 0x2fdc0298863165e 0xc543800108a6)) (q (w 0x9c33280b70026 0x1fe2001c0030dca 0xe2400880278346 0x144073885510f2) (w 0x4080865d1542 0x196201ac003067e 0x7742e186db08f6 0x13f427586bb081a)))) (q (q (q (w 0x215417d84330702 0x2a1c02880e7181a 0x4c0808035050a 0x9a01ac003067e) (w 0x21e41c480110cba 0x1bac073828510aa 0xcfc01a86e500a2 0xe00081010006)) (q (w 0x1e72013c0c10799 0x136c1e680271906 0x240eb804c804f 0xccc1dc82410016) (w 0xf32004c2fb12b6 0x2fdc46140359302 0x1362ee8830807f 0x155435c840909fd))) (q (q (w 0x11ec4e08c1500aa 0x2a1c57d851d0902 0x114c3378a711192 0x4c4e982fb027e) (w 0x2fdc01f8491004e 0x400181950162 0x1cf43cf83cc80a7 0x14c00480ed14ba)) (q (w 0x42298101007e 0xc0588195027e 0x1e744d8889a8013 0x2c40ca8001079a) (w 0xfc029c4d10922 0x1b6a004c0030012 0xd452c85070b2a 0x2324543887505a6)))))) (q (q (q (q (q (w 0x1f8c01382fb0cda 0x134400081950162 0x2409f88611186 0x274c0018bf70026) (w 0x65400087e3004e 0x60018bf70162 0xc00080531185 0x14417c400197ee)) (q (w 0x606381010002 0x1a74001c63f048d 0x56c04281568013 0xd61008ca0804f) (w 0x8d2029c6eb1535 0x1563dc8315014e 0x292c47486431621 0x197c4c582cd0f3a))) (q (q (w 0x134c02a406d8bd6 0x325434f86a30c86 0x24b443b40558cbe 0x15203cc43309f6) (w 0x23a448a83150166 0x292c3ce86430cf6 0x1562f282cd1316 0x1ee3dc867b18ed)) (q (w 0x8646898cc91785 0x152049c5b105f6 0x24c44e80558cbe 0x1b0c1df8a710d66) (w 0x4445540a98002 0x1b4525889d0cfa 0xefc45a8bf7119a 0x2a40dd8001119e)))) (q (q (q (w 0x9a008c00111a6 0x28c409a8833070a 0x9dc5f2844d08ee 0x3ec4e58d1300d6) (w 0xfcc006844d060e 0x27ac24a8ae28167 0x230a060c0dd016b 0x302066c01100a6)) (q (w 0x2312060c01105f6 0x30444d88c900da 0x460088cdb019a 0x1b600080a911a5) (w 0x250a054c3bf0165 0x2a432686930d22 0x24c104806d145e 0x1b62e883bf0b62))) (q (q (w 0x1b42f285e111c1 0x15ac23b40118022 0x37419183ef0cb2 0x24bc23b406d85f6) (w 0x21bc06e83ef00da 0x245435184bf00aa 0x2fdc43c898b0f3a 0x1b62f2800110ee)) (q (w 0x19f443c82cd1495 0x21dc25688ab00a6 0x21ec32d85eb0002 0x15443c406d80da) (w 0x21fc036886f17ee 0x972008c8890022 0x234402ac1fd08fa 0x1b6467889d139a))))) (q (q (q (q (w 0x236402ac66300a9 0x231a049c8d7113e 0x1e743f688c504ba 0x14c049898b1136) (w 0x1b94614800100da 0x1b4489888a80db 0x15c455800114e2 0x1e443a86890dca)) (q (w 0x400886890dca 0x15e32689da8023 0x1a8a036c5a31291 0x1e62f2898b122e) (w 0x2c32049c0011181 0x2ce58780a9924a 0x24a060c4d700f1 0x30446440cd9226))) (q (q (w 0x39e0f6889e81b3 0x3ee17d8ad315c5 0x222406c80e70429 0x1b6453080fb10be) (w 0x1254224893b18fa 0x100437586e50d86 0x44066809310c2 0x21fc060887881b3)) (q (w 0x1bac06c885510da 0x4600880cd0dca 0x36603382e30b89 0x2c02073c2111785) (w 0x100412d4105860e 0x3fc4ea83350472 0x2fdc06c81070a3e 0x226a06cc059020a)))) (q (q (q (w 0x24ec36c8a6101f6 0x1124489894900ee 0x152a07dc093092a 0x2bcc4c840ff8be6) (w 0x31f43c086550aaa 0x22dc02984950892 0xed453083031512 0x3472082c0930022)) (q (w 0xcac562825905b6 0x9406c81510132 0x121c23a858b0052 0x11cc25f80b30146) (w 0x25c42248c7d00a6 0x24ec36c8a61092a 0x14e489894900ee 0x26625f825f0019))) (q (q (w 0x26405980af10bd 0x441df810100a6 0x25c407e84491156 0x24ec36c8a61092a) (w 0x2324489894900ee 0x4607d81050126 0x2bcc23984f91261 0x14e181820506d6)) (q (w 0x332008c01110e9 0x932008c0110dca 0x4c45e409983ee 0x3361da839f11ce) (w 0x1cc206cc0dd16e9 0xbc4c140fb81fa 0x19642a9800d1786 0x3ec17d840d0d22))))))) (q (q (q (q (q (q (w 0x13e427482fb01ba 0x261c22480d90296 0x17ac175402f81ba 0xe2c283829881b3) (w 0x2d144aa822907fa 0x24344ac8cdd152a 0x41616581ae81f7 0x17fa083c4951861)) (q (w 0x6ca084c4070816 0x2f4a085ca750d12 0x8ec64f410d8cfa 0x139c53b410f960e) (w 0x4d635e86bb1a42 0x4c46a800110a5 0x5160ce83d2827b 0x1b320a3c2f1124d))) (q (q (w 0x52e1cc834702da 0x46a0a8c205107d 0x1eac3e1415f893a 0x63e2f286a282db) (w 0x21720cfc5711221 0x166c45f41af86ce 0x7460288ccc838f 0x20b4058892308b5)) (q (w 0x71a0ecc4db0d3a 0x9220e3c6ef0dca 0x3e445b41dd83de 0x1adc515840c83c3) (w 0x3820f4c5f10ada 0x17dc0f440e1981a 0x1bbc51986b9026a 0x38633880e109de)))) (q (q (q (w 0x4d6304822d0b19 0x204c0a986470fc9 0x1eb43b241e98cb6 0x157a0f6c23107d2) (w 0x7ee2f68281083a 0x1b72100c69117bd 0x275a104c6910b8e 0x8466842138d12)) (q (w 0x4840918b1c842b 0x8b634183471432 0xf841ed81bd0745 0x63e26b818e837b) (w 0x1214289851d0365 0x1ee20d9c01f089e 0x12664a80490516 0x24543f681f301b1))) (q (q (w 0x8fe3ff8b9281b3 0xfb2028c0510021 0x4ec442425b80b2 0xf3a09dc3050466) (w 0x8ce41787a50a32 0x44e08989c10019 0xc9a12fc5dd1781 0x16cc336426d81be)) (q (w 0x9e62fb89f084ef 0x2c6a142c2cb03e1 0xe7c57f428d8bca 0x1bc435e429186c2) (w 0x196214ac68f06c6 0xe8a14cc54d060a 0xaf61f083dd05ca 0x1c144ca80350ba5))))) (q (q (q (q (w 0x5ac2fa893485a3 0x133c4e3416b8706 0xb6e1bc862085af 0x22172c9231559) (w 0x2b72004c82d0fe6 0x19f458b42eb893a 0x8560c2821485df 0x231a179c7f11039)) (q (w 0x15fc20042f9928a 0xc462a488c68613 0x241218dc54f118d 0x164446343438afe) (w 0xd2e2ce88c68693 0x185a1a8c5a1118d 0x15fc12043558afe 0xd5e2d788c68483))) (q (q (w 0x231a1b7c5ad118d 0x154446342398472 0xe0e30988c686fb 0x242a11ec23d118d) (w 0x183c46343858afe 0xe3663a88c6870f 0x231a1c8cc29118d 0x2af4463439388fe)) (q (w 0xe6665f88c6872b 0x231a1cecc9d118d 0x35446342d585aa 0xe864f388c681ab) (w 0x231a1d1ca83118d 0x15fc15843bd99a6 0xf0654488c68563 0x231a1e2cd0f118d)))) (q (q (q (w 0x15fc13b425784ae 0xf260578c1284ef 0xf362868b6f0a55 0xfb6188836f0af1) (w 0xfbe5f080f90041 0x2c139820502fd 0x6f40d6877c82ff 0x5dc51c41bd857a)) (q (w 0x339c102c3dd0556 0x1dc4b842ab873e 0x14a15ec4951292 0xc2449d40538292) (w 0x77616581dc8293 0xf7a1fbc3a907bd 0x46a1fcc3d90d6a 0x4cc11643fb8086))) (q (q (w 0x14612180508267 0x2722200c46d0645 0x100e5ad870b1052 0x11d2202c49d0719) (w 0xc9c32b82ff01d2 0x25d406b84a10642 0x103e38683188813 0x267a209c30912c9)) (q (w 0x136c35144198cbe 0x107e32f88ea8837 0x24624e80911175 0x10441f4816d087d) (w 0xc1e183881e82db 0x9e01389dd02ad 0xf5c11b81151375 0x55e1ab8948822b)))))) (q (q (q (q (q (w 0x33d2207cab3081d 0x7dc0f4441183ee 0x40a210c5dd0b56 0x1fb4001410381be) (w 0x6f61af81bc8007 0x22ca075c0eb19c1 0x101c5f14427818e 0x5a443f44078896)) (q (w 0x230a215c8e11162 0x2a14213442d9836 0xf1c455443399ca 0x10fe37988c2878f) (w 0x230a220c6ef1185 0x1bd44614443893e 0x116637388c288a3 0x230a22dc4ef1185))) (q (q (w 0x13cc461445d89e2 0x118e27688c288bf 0x230a236c5171185 0x146c461447b8a2a) (w 0x11fe29b88c288fb 0x230a243c4e31185 0x70446141b18362 0x6fe0df88c28383)) (q (w 0x230a249c53f1185 0x14f4461449f8a72 0x129e29185008947 0x13fa254c5230a41) (w 0x148c28144ab8a46 0x72e29181ca895b 0x1bda0e2c5230389 0xce40b444b78a46)))) (q (q (q (w 0x51e331814682d3 0x22a028c10100a1 0x16a409a408b8dda 0x12ee37282f8826b) (w 0x52a25ec33f0bd1 0x1774004414b8d06 0x17e14d805e8013 0x2672260c6f105f1)) (q (w 0x110c33744c786ea 0x136622f86c0899b 0x1376251808d093d 0x2f0226fc65d0ed5) (w 0x23d408344e18b56 0x138e346868b1462 0x38a034c06905d1 0x15ec085840d07e2))) (q (q (w 0x1ac41ba8381070a 0x1a2c326899d1786 0x2a1c33384e30d1a 0x38c35682f881c7) (w 0x298a071c89b133a 0x38c085c40d0b62 0x38e346868b0c9a 0x1a34345864d0215)) (q (w 0xe453781328217 0x1c3c114824d03e2 0x1dfc3c28adf0f1a 0xb2c4238319067a) (w 0x222405e890703de 0x21d41bd837910be 0x4c32886651166 0x22ac07182f1150e))))) (q (q (q (q (w 0x168c356810b0d1e 0x230432686b10aee 0x1bc40e3410b89c6 0x1b04214840c8267) (w 0x1a34345864d0af6 0x4c07181330216 0x1a2c5a584e3150e 0x7041d440e38d1a)) (q (w 0x71e21f84d88217 0x1e003800b0449 0x2a1c005c0131165 0xba61c5822c844b) (w 0xba21bdc33d0089 0xb2c0c9832f03e2 0x19bc336848f0b46 0xdec48388470327))) (q (q (w 0x1e143c68a5b0e1e 0x2f418c877f0f0e 0x1944112830f10be 0x1a34206827903c6) (w 0x1a3c45582f10d16 0x138c54380130266 0x38c0eb81cf0cca 0x64a0ebc8751112)) (q (w 0x217c0ee82290456 0x1e3452d870f1112 0xc5c3bf87870f0a 0x199417880b7067a) (w 0x19441878875008a 0x22ac13c80e303c6 0x2a1c00981330d1e 0x8941b785a309c6)))) (q (q (q (w 0x19340eb80e90aea 0x38c206800704f2 0x1e44d868b0d1a 0x167c05081810951) (w 0x117c4f840a181fa 0x10c407280a081fb 0xc2407e8907001a 0x1a2c327865106de)) (q (w 0x83427186890d1a 0x29a437880e30442 0x9d2050c00704f2 0x193405085750852) (w 0x1c13c8a6909c6 0x1e27188c1044a 0x61c034817b07f1 0x71c04b848d0952))) (q (q (w 0xc242068375001a 0x263c1ba82f90d82 0x1a2c32786510de2 0x88c13c86890d1a) (w 0x38c003820f043e 0x1e54380131166 0x1c034c5b10865 0xfa43d587b8800f)) (q (w 0x38e17d86588143 0x502072c3731655 0x12a207ec123014a 0x4dc01340f781ee) (w 0xaac4f440278d32 0x4de19c84208267 0xe3c2648127068d 0x5413282c500de)))))))) (q (q (q (q (q (q (q (w 0x9f4140835903f6 0x1c3c3bc88f70132 0xbc43bf87850f1a 0x7dc19c815302d2) (w 0x1be34a87c4802b 0x237204cc46d0dbd 0x704035412786ee 0x284c63241818362)) (q (w 0xdfc4c4419386e2 0xeec23e86de8363 0x17fc20584aa8383 0x48c09288ee838f) (w 0x132c36384ae83af 0x316461b822d03ae 0x1d41cb801b0296 0x157c5ee86470c8a))) (q (q (w 0x5340b881e703f6 0x16ac5e48bd91a2a 0x19dc2f081f30596 0x18aa0a6c9590f1a) (w 0x1f4c47b855f02da 0x5c622d86b882db 0x2f0a0f8c12f04d5 0x9b4006420d81ae)) (q (w 0x8962f586a28443 0x8ae1d48adb121d 0x7a2116c57d02f9 0x258c239426b83fa) (w 0x24172834084db 0x2dc32f81f70bba 0x2619e8491099e 0xd0432182ed1559)))) (q (q (q (w 0x124426780b70cbe 0xf9c09881f884eb 0x8e457e40bb8176 0x3de0d980f68263) (w 0x14a20d9c5eb04d5 0xf5a03fc52b00fe 0x216c45441f985be 0x9ac1ae81ae84d7)) (q (w 0x20ec0a883f2835f 0x26e436f41519086 0x24540f8804884d7 0x6540578b5c8093) (w 0x45424e83ee832b 0x7c41298cae83e3 0x7c424e8caa83e3 0x2f8213ccad5035a))) (q (q (w 0x19a408d402d805a 0x454195832907be 0x7c413c825904c2 0x96626b86a283e3) (w 0x98213cc1f112d5 0xea41ea80430cd2 0x7c4528426184f2 0x3e41fd822a84f3)) (q (w 0x98413c823707ae 0x7e408a41f183e2 0xcb4521806a822b 0x9e411b81f101ea) (w 0x10c12983f681eb 0x57c13c811503e2 0xcd207ac0f5022a 0x3d412780430752))))) (q (q (q (q (w 0x3d41eb815e81eb 0x172a07ac0f91376 0xbcc2ad411585e2 0x150432d85dd0cfa) (w 0x3d4459415f8b4a 0xe8c32b841283e3 0x7e624e80f912d6 0x14d40df83291369)) (q (w 0x13940fc80f90042 0x10c0df811a8457 0x93e1848af4837f 0x6fc0c3c06b030e) (w 0x2f8452882370472 0x7e407c84e50456 0x8dc0c38238837f 0x840218be114a2))) (q (q (w 0x860fc80f90236 0x3e4194853517c1 0x22ec254404383f2 0x6fc0e18965089e) (w 0x93c0fc802102f2 0x860218a510472 0x82021c2fb0789 0x4844ca4021893a)) (q (w 0x26a45dd411b824a 0x2ce2090c5e119be 0x198c08a417985f6 0x1dec385814c822b) (w 0x60c411882f1052 0x10bc0e3414d8cb6 0x19ba0c3c29502ce 0x15bc26341c788a2)))) (q (q (q (w 0x12f20fcc00706ea 0x27c141422b8f4a 0x93e4f488aa846f 0x94e1148b090471) (w 0x9861e08499065d 0xf6a040c08105b1 0x2043114205840a 0x150430640818c4a)) (q (w 0xc9213cc55b175e 0x11644de42ab92a2 0xb9622e849285bf 0xc6c35d8d210bfd) (w 0x7f42af42e98c9a 0xbce1ab843285db 0x45e08b87e70231 0x30b217cc2a90d49))) (q (q (w 0x125c43b430f8a12 0x23e44654317907a 0x15041f2835a8637 0xcae1bc88888653) (w 0x202196cbef1111 0x329c11740818c0e 0xd0622884cc845f 0xd4a1adc19d1061)) (q (w 0x135c1ad4379876e 0x1940d6821486b7 0x8565f480d4835b 0x9aa1afc35f1111) (w 0x11ec243826b89ba 0x14e1da805286f7 0xe06267865d0d39 0x2222093c1271111)))))) (q (q (q (q (q (w 0x1fc392438596c6 0x11fc593407f9a22 0xe8e22883710cde 0x2a621dbc371164d) (w 0xdc459880e5029e 0x53c25383a2829f 0x320a7c3b71226 0x2cc425380e516d6)) (q (w 0x1c5411043a386e2 0x11441d18715198e 0x53e1b88b31029e 0x330a110c7150019) (w 0x88418e800d089a 0x87c105821d063b 0xe8e0a788b286e3 0x2b4c13987fb02fd))) (q (q (w 0xd9455c81030d2a 0x37424d410385fa 0x12b428e893a82ff 0xe7462183090852) (w 0x1440bf88470942 0x5020bfc3710746 0x1d5400e80050246 0xb54417815f160e)) (q (w 0x160ce867d103a 0x21ec14c8693047d 0x3433881cf000a 0x32c237846708d6) (w 0x12fc5e180a301be 0x40c455830d04f6 0xe8c0bf885510fe 0x5fc13d838906e2)))) (q (q (q (w 0x9e41518344800b 0x1e9c37188030716 0x191c25284b50962 0x10a42dc855b095a) (w 0x20ea00ec60107c6 0xf3c0ce815f9886 0x1c24404417f85a6 0x6c47f423f84f2)) (q (w 0x67455b80a30286 0xaa41c7823f02be 0x1c2c0f3801d02fe 0x10f43c687a50eaa) (w 0x208c41788290872 0x196c40e89c30d8a 0x4c25f85dd0b56 0x213200ec67d05a6))) (q (q (w 0x214200ec01d041a 0x76455801d041a 0x7600e84a1108d 0x119c14c81b70c65) (w 0x9ec00e8bc315a6 0x141b883a30206 0x1734350401d805e 0x19f425e879d122a)) (q (w 0x1400e88c9097e 0xe8c1b881031156 0xa344bc86a2800b 0x1dc4a4401d8bca) (w 0x230426788c8805f 0x1e245298a3c80ef 0xf4c0c88c330796 0x32081c2c70f4a))))) (q (q (q (q (w 0x4426415f86fa 0x16002888882ff 0x22e20dbc5e517a1 0x27f2106c8e30026) (w 0x4d20d7c8ab035e 0x1cac2a38b41154e 0x181c21e84390a1a 0x1ec42c241358b52)) (q (w 0x4d4364863f0cfe 0x10e44868959061e 0x222209ac5a90c0e 0x87c444423f93b2) (w 0x9ce1d483da843f 0x222213cc2cb1845 0xadc120428d86fe 0x562f080148483))) (q (q (w 0x17f414387fb0955 0x61c0b38295043a 0x1f42964167947e 0x222203ec43d0c52) (w 0x1c4b0418784e2 0xa1e27281c684e3 0x128a14aca211155 0xd5214cc44308da)) (q (w 0xe416442b78572 0x27a41ae82048593 0x222217ec39f15fa 0xddc444430d86d6) (w 0x846108888886ab 0x2222171c2e31111 0x82c444421d843a 0xd961b288888417)))) (q (q (q (w 0x22221b5c36d1111 0xd34444436d8bf2 0xdc62fe8888869b 0x89a1bbc91f1111) (w 0xb84444422784f6 0x16602c888885c3 0x22221bec27b0bfd 0xb74444437f8bea)) (q (w 0xe26534888885bb 0x22221d1caf11111 0x1df444443a9941a 0xa261448888876f) (w 0x22221ddca9d1111 0x30ec44443c5964e 0x86e10d888887ab 0x22221efcc411111))) (q (q (w 0x73444440238046 0xaee15d8888839b 0x222207fc0ff1111 0x39c44442938526) (w 0xb06160888881cf 0x222212dc25b1111 0x2cc444442db85b6 0xfc6577888887df)) (q (w 0x22220b5c16b1111 0x1bc44441bd837a 0x16e02d888880df 0x22220c9c1931111) (w 0x6c444443f3991a 0xba613d82e88363 0x2222084c27b0211 0x53c444405380a6))))))) (q (q (q (q (q (q (w 0x9c61388888829f 0x9ee46584510015 0x16a074c20b01d1 0xdfc4f74027804e) (w 0x16e1c48a3506e2 0x5f216dc68b05b5 0x5fc45c427b84f6 0xfe01f827a82ff)) (q (w 0x250213dc0d70645 0xdbc07f8a3100ae 0x13202bc31107da 0x15a026c65b05a6) (w 0x1b544894057843e 0x3411e832f129e 0x2f0c06f80cb02be 0x82c18e40cb85f6))) (q (q (w 0xbec02b80cb043a 0x874549834280af 0x194c23b8323043e 0x77c36c81488197) (w 0x1b9400280cb15a6 0x32e4898057007e 0x348c273837f0819 0xa3437281b10426)) (q (w 0x526349894081ff 0x19c42388a3117d1 0x874105896282bf 0x1964348815e8363) (w 0x52402b8449092a 0x3fc48980050196 0x1444234057807e 0x3a423c405180ae)))) (q (q (q (w 0x35c250827b018a 0x3fc489800500a2 0x1606382fb007e 0xc7a028c49509e9) (w 0xbfc459805792be 0x2b4c5e140c5800a 0xd944ce40c5818a 0xfc25b89128197)) (q (w 0x3a40a7805081d3 0x146062820b0362 0x88406f821d064d 0x146028828d047e) (w 0x1424a8c711165 0xf9c194400580a2 0x316073887480a3 0x45a06fc001108d))) (q (q (w 0x90c00680f3093a 0x37c5e1821d0416 0x2302062c8b3018a 0xc3ce40e7800a) (w 0xcfc16984bd1496 0x31606280e68007 0x2dd2073c17f119d 0x2322062c0c512be)) (q (w 0x3fe45980e98de2 0x45e4af83ef0325 0x217c161819d11fd 0x31406780a310ea) (w 0x105450f803f099e 0x133c24e86710b46 0x73c06280a3007e 0x1f2c41787550bba))))) (q (q (q (q (w 0x20ac3e988290e16 0x32c455867d103a 0x52600288c10416 0xb5c169819d0465) (w 0x524467887b10ca 0xfc10580cb1156 0x140dd80c5019e 0x30c069800d0122)) (q (w 0x45c45980c7018a 0x180c0eb411785f6 0x16240a080bb082a 0x24343a788f10fda) (w 0xff41e7879b0f3a 0x22ec2a0838b0452 0x5841de83310666 0x198416981cf0202))) (q (q (w 0x67426880a30b56 0x2ec04888e08177 0x32c45988ab018e 0x14cc434887f07be) (w 0xfc08b88d3001a 0xbec06180cf000a 0x109a05dc0c501a6 0x2ee05d86f10dca)) (q (w 0x2214171813b0019 0x15c45980131196 0x30c17d80bb0422 0x24a02bc0c501a6) (w 0x1bb44598847000a 0x15c423409380ae 0x21d433b84e08177 0x124446285dd1196)))) (q (q (q (w 0x27a438380ee818f 0x874063800d012e 0xbec1ef832d0776 0x15c04980c5007e) (w 0x257c1f7814f0176 0x1446086f1000a 0x15c049813d1166 0x211c4838057800a)) (q (w 0x24e00288c10002 0x22ca05dc0df1181 0x3945bc40938126 0x257c04588ca818f) (w 0x87c1ef408b8126 0x97a065c8c50126 0x12444af88c90cee 0x168c06580051182))) (q (q (w 0xfc02b80930cda 0xd24071408b8116 0x2141bb89090d5e 0xb6c1db81c500ce) (w 0x31c0b3810100b6 0xfc002895f07de 0xf545f480c50136 0x24c336808b0602)) (q (w 0x16e065855700ae 0x25c02d80651369 0x4043a480c50602 0x257c06283ef018e) (w 0xf1400280930116 0x211c02b809312be 0x234a002c057120e 0x2d7a02bc8510002)))))) (q (q (q (q (q (w 0xad4006405b815e 0x19e150861480cb 0x15e2042c0051135 0x7cc001408b8802) (w 0x12a2001c65b0bba 0x1224245844f035a 0x108204bc0f90127 0xb741ed409b867a)) (q (w 0xcac1c283d7074e 0x31e22c8170818b 0x156c0ff81eb0df1 0xbfc47d40cb8aba) (w 0x22ac0fb8a2481a7 0x13140c5826e81c7 0x2843b78063014a 0x74c2dd87a90df2))) (q (q (w 0x9f459e83e9054e 0x7ec2af810504f2 0x7cc2d585e11722 0x1fb43ba874f0002) (w 0x1f4c3cf87690f3a 0xb2c19f81450f42 0xb2c0f785e68143 0x3960ce83d0814b)) (q (w 0x197c26d80bd081d 0x316c5f6807a81df 0x1e7447489150172 0x197c1698339164a) (w 0xbc433e81b680f7 0x1b4418a40b98cbe 0x3e632f86490c82 0x16942ee865f021d)))) (q (q (q (w 0x45e02c8030821f 0x4ee0d08c9b0221 0x217a09ec35510bd 0xbc49d414581a2) (w 0x554148809c805f 0x9402380890106 0x6d463d811d1346 0x96068847901a2)) (q (w 0x24540128a2910bd 0x255425488350966 0x24ec32f8507035a 0xe340cf83091136) (w 0x85407a88cb0cee 0x1a6c25b894901ea 0x11e10a897a804b 0x71c33780251181))) (q (q (w 0x21fa012c49d084e 0x10241ba808381ea 0x226009889b1166 0x128460580250105) (w 0x27622089108107 0x27415e80f7005d 0x20c45e88730386 0x232c00984a10112)) (q (w 0x33bc483402f804a 0x232c009802f0107 0x4c041402f804a 0x832041c0251196) (w 0x232c00988bd01c2 0x944b388e08113 0x22460580830942 0x9604184a1004a))))) (q (q (q (q (w 0x20c0178243008d 0x24a012c0250aae 0xc24080820302c2 0x232c00988bd080a) (w 0x4c45e88e1050e 0x302c213402f9196 0x80c04b402f805e 0x2312023c309118a)) (q (w 0x19ba023c047080a 0xbc34d8047096e 0x4c0e388b2805f 0xbe24e802f1196) (w 0x3ec16a814d0529 0x127400988b30ce2 0x232433b83811046 0x22cc14380050bc2))) (q (q (w 0x71c45e40478026 0x232c27280130107 0xd840998afc8113 0x3bc0a6885f1156) (w 0x114433985a305aa 0x22cc2f081fd19ea 0x11c44d84e50026 0xbc4658089004a)) (q (w 0x21cc66584208113 0x11c44d8013037e 0x24e4658025005e 0x3bc0fb808105a9) (w 0x2062d185dd0026 0x20404bc12710bd 0x1f4c2728673004a 0x25640a583971056)))) (q (q (q (w 0x107c411878d003e 0xbc4465802f0bba 0x24c22881bd1156 0x9401780471136) (w 0x139404180891196 0x2b72040c8cb0026 0x217c0da840f0146 0xb5445981f701de)) (q (w 0x133c33080130b46 0x226c53c849d0bba 0xbc4648025008e 0xb62041c8cb0102) (w 0x1434044c2f9087a 0x25545a28a090c4a 0x1694303825d1446 0x1c2c3e980830a82))) (q (q (w 0x20a4415890d12b2 0x19dc2ee83811046 0x226c00f80811192 0x944658013008e) (w 0xa6c3124025805e 0x943fb8906805f 0x9a012c8cb0026 0x37442f40278526)) (q (w 0x2060c68928808f 0x1dec08180670795 0x1a8c660882f0f3a 0x17941668665099e) (w 0x1c44d6406783de 0x20e0b28aeb160a 0x2041e9864317f9 0x199447480488127))))))))) (q (q (q (q (q (q (q (q (w 0x1e541a781a68093 0x106c38184cf0eb6 0x1a8c17782b30516 0x19942f2801318b6) (w 0x1e741e583d302ca 0x29c204ec2cd0092 0xa040fe80e713ca 0x114c00988cb00e2)) (q (w 0x1243ce83d30bca 0x274417877b059a 0x9fc20e805e80e3 0x314415080f908c2) (w 0x1c40d3870509b6 0x20342f2866508a6 0x1e741e583d302ca 0x1f2c3bd82cd0092))) (q (q (w 0x8d43e187591052 0x20bc3c480bf025e 0x10e4313405f813a 0x1c1415082a90032) (w 0x1c8402f835b034a 0x1dec05f812f046a 0x59404e882f0f12 0x1e7440683cb07a6)) (q (w 0x179416686650092 0x232c41e81d110a2 0x180404140198026 0x76c30a86dd0542) (w 0xf2c3c4877b0716 0x27943ce882f0d2a 0x12404e80b91156 0xce40f780670126)))) (q (q (q (w 0x199416685e50032 0x6642880131196 0x46a024c0bb1165 0x17e1a2834704ca) (w 0x19e2a185d90ab9 0x121c23d869304d5 0x20e22182e480e3 0x80202bc0571179)) (q (w 0x13ac42f409d8772 0x3462d5884c817f 0x1cb206ec15d10bd 0x9f2070c2c701b2) (w 0xbdc0f381d5048a 0x39e0f9854504ce 0x5616985ab0029 0x232a07bc0af1031))) (q (q (w 0xed41d140f98b2e 0x46e0c383788207 0x232a08ec0170f69 0xd9c42f41278122) (w 0x4ce186885e825f 0xec41d981a90575 0x3ce18680f30496 0x50e05881970285)) (q (w 0xbec5f582050661 0x9e18580268293 0x109401184290061 0x206c1da803d0876) (w 0x232c4fc806f039a 0x3cc00680590606 0x217c00982b5162a 0x4c08188ca8047))))) (q (q (q (q (w 0x1be27b83f2807b 0xdac037803d0819 0x1be0098968807b 0xcec00882d30329) (w 0x1caa079c0131196 0x24343e9897d00fa 0x16a43cd87a10f46 0xcec008801f097a)) (q (w 0x141c30080131196 0xe3c1d086df0dba 0x1f600988cb0716 0x1dcc0eb84391805) (w 0xd1c1318123070e 0x1e843c687d3068a 0x2df40f281f50f36 0xbc41bf85b50ace))) (q (q (w 0x4c465833b0022 0x1f6037807c8247 0x232c25f86e50d71 0x18bc091807d0026) (w 0x232c06380f30c62 0x217c423837f0026 0xf601e816b1156 0xdc427b806f0d71)) (q (w 0x5b201ec03d081a 0xb4c25e85ab1722 0x23b43cf8ba30e1e 0x114c0b481f70f0a) (w 0xcec00988cb0022 0x110c1bd406f8ba2 0x211c03788c480fb 0xdac109406f86da)))) (q (q (q (w 0xf4273806f1156 0x32d2037c0131196 0x4c465806f0dca 0x23040808689007a) (w 0x11a42bd403d8002 0x117414c406f8ca6 0x257442f81890346 0x230416980a30786)) (q (w 0x4c46580110002 0x160431440f38676 0x20c23884370c9e 0xe2c42f818908ba) (w 0x12f45c3808f07a6 0x1e1447687d30f3e 0x230433585a305a6 0x16c04c40838002))) (q (q (w 0x14c42f808f0f3a 0x2c344558695076a 0x4407981ef0106 0x2304051833b1196) (w 0x9b2029c0130002 0x12fc42f80db056a 0x1e744558b3b00b6 0x68c59283d116ba)) (q (w 0x28c32f805313ca 0x4c465801105a6 0x14e00088c10676 0x217c06d80c900c9) (w 0x2d743ce88ab00b6 0x110c0d18b2507a2 0x197c00088c100a6 0x232c00882d30146)))))) (q (q (q (q (q (w 0x45a029c33b0026 0x9c088800d0066 0x11e418682b5091e 0x16c39e84bf10be) (w 0x1e743cf81e31676 0x230416984bd12ba 0x441e880530002 0x68c19d80131196)) (q (w 0x4ac20640279156 0x11341da81c119b2 0x1c422e84630cae 0x110c4f2847908ea) (w 0x9c032c8cb0d2a 0x14c00980011182 0x19446040279156 0x22ac02980130002))) (q (q (w 0xb1c2f2809280cb 0xcec00988cb0022 0x1032038c1a30cbe 0x20e1a6843507e2) (w 0xe2c5c58c4f001d 0x20c2e8828906a6 0x21c046803103c6 0x56c0ba89f70396)) (q (w 0x112c4b1805904b6 0x197c19d8101077e 0xc3408d82b50346 0x1ff434a80af10be) (w 0x1c400988cb1156 0x19400088c100a6 0x44608477004e 0x2454507400f80a6)))) (q (q (q (w 0xc3408140318f3a 0x13e420680131196 0x16600088c109d2 0x16402e80310101) (w 0x1940d1800f097e 0x22ac01380af10be 0xcec00988cb0022 0x8ac417400f8cbe)) (q (w 0xcec00988cb0022 0x2c3c25f8106804f 0x4460800f004e 0x2aec00088c10886) (w 0x3e00088c100a6 0x127a013c69300f9 0x1372018c42308da 0x274035844308da))) (q (q (w 0x446086910382 0x14e00988cb13ca 0x22ac1da83030411 0x117442f80af0166) (w 0x3c02984bf08ca 0x232c4f280011182 0xc2029c33b0026 0x9c029840d0852)) (q (w 0x4460844313ca 0x232400780131196 0x232c03d8010801f 0x2324007833b0026) (w 0x217c05780e4801f 0x232c008800f007a 0x2304671833b0026 0x7bc4ae80a30002))))) (q (q (q (q (w 0xf419d8011058e 0x68c00988cb001e 0x79c14f81ec8063 0x18540fd85a706b2) (w 0x1de447b8b910492 0xf416381ef0e1e 0x168c34480c70ba2 0x4460844313c6)) (q (w 0x232c0088031001e 0x14e331833b0026 0x3dc0b483c710bd 0x446080530f0a) (w 0x116401e833b0022 0x3c00988cb0062 0x9c2064011918a 0x116400882df0be2))) (q (q (w 0x3c3448031018e 0x446080131196 0x49a008c847001f 0x46008800f0082) (w 0xf02013cc730049 0x784012403185f6 0x1060488024807b 0x3da012c4bb0049)) (q (w 0x195c1554053867a 0x1762d5827880b3 0x50a032c66301c5 0xbc4086407189a2) (w 0x1f632e81d880f7 0x2c0a040c663081d 0x169409040838cc6 0x2363338134810f)))) (q (q (q (w 0xb4203fc3cd00fd 0x1a54465408f8cc6 0x24e37688ca8123 0x232a04cc6e91195) (w 0xeac465409d876a 0x3261d288ca818f 0x232a06dc3831195 0xebc46540e3875a)) (q (w 0x3ce4f288ca81cb 0x232a07bc6e11195 0x1b7c46541018dba 0x41e36d88ca8207) (w 0x12a2086c6c30c31 0x33c42f41118d86 0x45e1b9885e819f 0x217a08dc36110bd))) (q (q (w 0x6d442f412189f6 0x49e0dc885e8247 0x12aa095c1ab10bd 0xadc0814135827e) (w 0x12040814107820e 0x180407b413f8662 0x12240c2811081ef 0x9bc3b88b8c8223)) (q (w 0x63c02381ae8287 0x274080414b85de 0x53e30086070122 0x40a0aac0c70201) (w 0x38c035415b818e 0x1c2c04140e381ca 0x20bc41487890107 0x20e476808282bb))))))) (q (q (q (q (q (q (w 0x57e17d800f1135 0x1aea05fc0bf0819 0x42409a416592d2 0xf7416e81808213) (w 0x49c035416787b6 0x49c1db827280d7 0x5220b4c3c50256 0x141c07b416b818e)) (q (w 0xf14085816681ef 0x59e06481008217 0xf620b6ca3b07b5 0x3941db417185c2) (w 0x4f409183e107ba 0x24c0b440e58126 0x24c4894169827a 0x5fe1df822c82eb))) (q (q (w 0x2120c0cd2710e9 0x5f20c2c8b30672 0x2ac04a40f381e6 0x2ae09b889a812b) (w 0x3ba0bec11702d5 0x3be0fb85ab0bba 0xd14052826900bd 0x20c0a9878f0eee)) (q (w 0xdf202fc5e103e6 0x54e35d8d210b82 0xa0206dc0db0201 0x9343bd82a5058a) (w 0x20bc0c88439020a 0x1341ad801d0ece 0x133c06c80e1044a 0x7cc2f085ab0cc2)))) (q (q (q (w 0xcd200ec2d3000a 0x32f4114838b02c2 0x23b4387879f0492 0xb4c01e842b0f0a) (w 0x7dc09b80570b56 0x232201ec8b3118a 0x231401e889b003a 0x21d445988c101e6)) (q (w 0xf604e8898803b 0x1c24094850b05e9 0x200c404870116da 0x287c02e860d100a) (w 0x20b40c0804d8586 0x39c2d3882b0fa6 0x20a438588230cc2 0x1dec13e826504d2))) (q (q (w 0xb1c2678225105e 0x23140f980f30bd6 0x20b42d5804c80af 0x39c2d3882b0fa6) (w 0x20a438588230cc2 0x1dec13e826504d2 0xb1c2678225105e 0x22aa026c1f30bd6)) (q (w 0x50a01ec03d00ae 0x1340f380670546 0x169c01e80d100ba 0x1dec38587d304fa) (w 0x89441788291056 0x198407984cf0bd6 0x7cc1638a051182 0x231400e88b3030a))))) (q (q (q (q (w 0x231200ec8751192 0x7201ec8b30156 0x211c01e82fb08ae 0x4cc1d18022807b) (w 0x285c1264023819a 0x1e14476870f0f3e 0x7dc0a280230856 0xb4c46285ab0942)) (q (w 0xcc0b081188047 0x6744ae89030146 0xb4c2d581f710a2 0x1740c88a8c8067) (w 0x203c6198cbd07a6 0x178400a80830f3e 0x16ac16980330046 0x7dc50288510942))) (q (q (w 0x5646280f3114a 0x35c250816102f1 0x214400e88b3002a 0xc2406a4015807a) (w 0x5441e8453062e 0x3c0424015803a 0x3cc4628003003b 0x2292001c0151166)) (q (w 0x8e45e800f000a 0x157c0fd89f3009d 0xdc3ba87ed0502 0x12f4481879d0072) (w 0x68c00085ab0bc2 0x8c0f982c7067e 0x5445e80f3118a 0x8c00a40338006)))) (q (q (q (w 0x22f401980a10006 0x5407988c50006 0x2d345e2400390ea 0x1aec08486bc802b) (w 0x25a402240239a42 0x25a448940338006 0x22cc00080379182 0x211a000c0330006)) (q (w 0x74001c0010042 0x2a1c0b2401d9166 0x3c01080188067 0x7444d88c11166) (w 0x47431540198002 0x1dec407867b0502 0x1c2c3018b07021e 0x97404388c90fea))) (q (q (w 0xb342f0839d0b4a 0x6442381fd0cc6 0x3cc462889b001e 0x66459801d0002) (w 0x19f45e1884504ad 0x2dd409788ab1192 0x6400088c5019e 0xe2c58380308073)) (q (w 0x68c5e183cf03c6 0x19f441787a5108e 0xb342f0865b11d6 0x21440af80b4807b) (w 0x2e9409788ab007a 0x6401c80bb008e 0x7400080f3118a 0x211c07c80199166)))))) (q (q (q (q (q (w 0xe6459889b001e 0x4e45d289a70029 0x5600c80010072 0xe44d800f0005) (w 0x32007c0c30225 0x2f0c1038251060e 0x19bc17d8953001e 0xc00089690cda)) (q (w 0x3c06f8036801f 0x16945698c44801f 0xe2c0188a610a82 0x135c41787a5079e) (w 0x37c46088c904b2 0x3c2f082cd0042 0x3cc0ce8001118a 0x60018015003a))) (q (q (w 0x22ca001c051169d 0x3e07a80018002 0x5604c837502d5 0x9da007c00f10e9) (w 0x3c12180010126 0x44df831a8033 0x2bc08a88aa803b 0x7442382550043)) (q (w 0x226c00c8001118a 0xf6c0bd82ae803b 0x46c0b3810307ba 0x32e2018c0910192) (w 0x107c08a8851016e 0x1c2c41480311156 0x226c04985e104ba 0x2bf40a78252806f)))) (q (q (q (w 0x214405781151156 0x1c2c4868829031e 0x24c2d2825d0fd6 0x4079801d006e) (w 0x231444d801f0032 0x26fc1b18020803b 0x20f4543815502a6 0x7400080930032)) (q (w 0xac2010c89b118a 0x19d406480378236 0x63c20f881d1156 0x1c2c414802110fe) (w 0x3cc00e85e104ba 0x76462889b0002 0x2644df815302a9 0x211a010ca870002))) (q (q (w 0x9743fa878900a6 0x226c00c88c50042 0xc44554039803a 0x24c428841f007b) (w 0x4144f088aa808b 0x20a4022833d00aa 0x9743fa870b0eda 0x63c42840458bc2)) (q (w 0x1c2c3c4882900a6 0xe4022825d0fea 0x3cc462889b003a 0x38a00ec0190002) (w 0x540004039824e 0xe41f04015803a 0xf7201cc11707b6 0xb9c56a80e30256))))) (q (q (q (q (w 0x21d404981170072 0x156c00180ca8073 0x1d543e5870b01fa 0x20a421c81eb121a) (w 0x20945838823105e 0x196c0c784d70cfa 0x22ac337848f1192 0x16942f0854106ba)) (q (w 0x5ac01c8847032e 0x90c13b40038126 0x6400e80150006 0x24c46280f30002) (w 0x26448340038002 0xb5433640158002 0x404983908033 0x23f200ec8750006))) (q (q (w 0x10e4460804f015a 0x2a7c2a28017087a 0x19f43cc8bd9135e 0x22ac2f082cb1192) (w 0x24c01380310302 0x7f4331800101e6 0x7412188c51136 0x24f402740178042)) (q (w 0x41414282c904ca 0x39c140827d03f6 0x1e143bb870f11ee 0xcf40a380830efe) (w 0x17840fe866310a2 0x211a018c5ab0596 0xc403d8039867a 0x226c00e8021002e)))) (q (q (q (w 0x24c01e88c50006 0x54c0b340178002 0x4543809906c6 0x1d8404a86fc8043) (w 0x75c568823102de 0x414123864500be 0x1dfc3c2870f11ee 0xbc4133826904ca)) (q (w 0x12c01088ab00ca 0x29459e828104fa 0xb2c2d580830eee 0x7f433180030bc2) (w 0x226c00b801d118a 0x7444d80150072 0x230407788c8802b 0x864628001004e))) (q (q (w 0x7f40ae818f1191 0x8401c85ab0bc2 0x226c00e8017002a 0x21da00ac0f3118a) (w 0x5f400a401781ea 0x8a010c0010126 0x40798a8706ea 0x404988c9002a)) (q (w 0x404989130042 0x12bc285839a802b 0x1e5c1378125068e 0x200c40487710f4e) (w 0xa8c31f86450c1a 0x9f412385d303ce 0x1e343bd870b00ba 0x20bc414880d0872)))))))) (q (q (q (q (q (q (w 0x36455989c31046 0x196c01084d7031e 0x41df80f3002a 0x16ac2f081f30006) (w 0xe00e82cb118a 0x5600180e50001 0x7600181690001 0x8609a84b1020d)) (q (w 0xf140ad80db02d9 0x8435e4023818e 0x2a1c019837106fe 0xc000832b0132) (w 0x2a1c04c802301e6 0x7400180010656 0x8e049866c8043 0x2010c0211191))) (q (q (w 0x211a010c02102ea 0x9c460400f801e 0x84000801501de 0x341200ac8c51136) (w 0x54049816901de 0x8400180011136 0xb62007c00f118a 0x15044cb829d00e6)) (q (w 0x208c48683bf0032 0x1774351882b0fa6 0x62c0928c2709ae 0x1d544d08141003e) (w 0x1a8c41780af032e 0x1a0200ac4d70bba 0x54455809106be 0x50408f8093018e)))) (q (q (q (w 0x1774351882f0eaa 0x26c057819709ae 0x407988c5003a 0x226c00780210006) (w 0x32000c003000a 0x14344aa40039212 0x1ecc3d387090cfe 0x2a5418783ff0f5e)) (q (w 0x1fac15f890d12b2 0x337c156843d0872 0x42f0828f0c0e 0x226c0fe801f139a) (w 0xa9c68c400f918a 0x7740f3805d16da 0x1c3c47b87d3128e 0x17843c387851246))) (q (q (w 0x208c50e401583fa 0x2314000865b0bc2 0xae4345810c803b 0x2302010c00102a6) (w 0x2322018c8c50cc2 0x3c1c8403385e6 0x400980ff10ea 0x22cc2288b60801f)) (q (w 0x3c21680010026 0x400988b31356 0x8dc423400f9192 0x21d446080f5007b) (w 0x3c00080131166 0x2e445540459136 0x21d44238131013e 0x9c44d80131166))))) (q (q (q (q (w 0x2c1c00988b3008a 0x3c33b889b03fa 0x62022c8c50002 0x11422881fd160e) (w 0x231444d800f0cee 0x3e00080131166 0x267410b82510005 0x3fc1ba81990cda)) (q (w 0x21d400988b31192 0xd2a001c001001e 0x8e41c98483072a 0x2d141cc83570086) (w 0xbec130838b074e 0xe04411890d12b2 0x22cc46285e11182 0x19dc00788750026))) (q (q (w 0x55a021c0010006 0xbec130838b168a 0x25640008677118a 0x10c0a58823121a) (w 0x196c00788750026 0x3e0008003118a 0x25340f582cf045d 0x255417c8173160e)) (q (w 0x24344ac8cdd168a 0x15042d28667003a 0x19dc00784510722 0x22cc46288750006) (w 0x2922001c0010026 0x211c04f80b7002a 0x2304337848f120e 0x16ac0f9801301fe)))) (q (q (q (w 0x444d82ad0cc6 0x1c4400182cb118a 0xd42007c0010026 0x89c11e83bd0906) (w 0xba40a4802b0042 0xdd460584c71842 0xc418988c901fe 0x23140f982430bc2)) (q (w 0x4c45980030596 0x4c388800f0002 0x4c45983370002 0x115403f400f8002) (w 0x9bc46080770ee2 0x9f4176814d004e 0x1dec38588471682 0x1d43f088350c16))) (q (q (w 0xc644178829082e 0x2f2406c8bdd0476 0x150c2a28a1d1a2a 0x6cc078809f0c8e) (w 0x22cc2f0889b003e 0x16ac16581f30026 0x231432d869b0006 0x56000800f0cee)) (q (w 0x27f4015823d044d 0x22ac5208afd06ba 0x3c2018243029a 0x4c4598003118a) (w 0x22cc19b80150002 0x7c2001c0010026 0x3e43a80010026 0xc00ac6f1012d)))))) (q (q (q (q (q (w 0x29f44d88834803b 0x211c455848f013e 0x1bc444d82550cde 0x226c00e8c5109a2) (w 0x1bc410d838b000a 0x400988b30006 0x5dc035401d9182 0x863ae89e902e2)) (q (w 0xcc007801d1191 0xbc365401d90ea 0x3ac09d8c59011e 0x15641f28445088e) (w 0x2564389870b0fa6 0x20ac13a8bb509be 0x2dc411882f1052 0x211c1c08491013e))) (q (q (w 0xc00280010cee 0x230400f88c50bba 0x3c00180051136 0x444242400f803a) (w 0x30c2017c4b30057 0x22ca016cc09005a 0xc600080130682 0x42a019c451012d)) (q (w 0x3bc04b404388a2 0x4c4598451118a 0xc002889b0002 0x645ab80fa808b) (w 0x177401984191046 0x11444628677008a 0x226c00080131166 0x232200cc003000a)))) (q (q (q (w 0xc00c80430656 0x6600080131166 0x6600c80311181 0xbaa018c453001e) (w 0x20bc3c48acd0146 0x22ac00c84cf161e 0x400988b30752 0xc002889b03ee)) (q (w 0x22cc09188c50062 0x3bc42380010026 0xc400180051136 0x1444d8009118a) (w 0x6400188c50062 0x22cc04b80ff0013 0xc600180010026 0x211a019c0091191))) (q (q (w 0xc01986f1018a 0xce00080131166 0xcf400f839700c1 0xf240768163049e) (w 0x1cec3f08835167e 0xcc248833d18c2 0x22cc01884d1017a 0x226c0fb80010026)) (q (w 0x2400e8003000a 0x26462801908a6 0x4e469802710a1 0x11d425f83e30fb5) (w 0x7624a8449130e 0xb02018c0091181 0xa451b84770c9e 0x4f4091814501ba))))) (q (q (q (q (w 0x2312014c1210006 0x226c0008677003a 0x542019c003000a 0x7dc01980a30f32) (w 0x177400180051136 0x55c41e4033918a 0xc401388510066 0x211c01488c08067)) (q (w 0x226a019c0090066 0x446280050822 0x5c00488d30006 0x211c01380330012) (w 0x211c0148030802f 0xe7c0104017802e 0x7a444d4021827a 0x1404f88c50bba))) (q (q (w 0x3c03680010006 0xb544a440278032 0x22ac09888748053 0xc4054841e8063) (w 0x27c46285dd1136 0x640008003000a 0x29c01a80268063 0xc002889b0062)) (q (w 0x130c26987b9118a 0x24540c140278032 0x9c00b4031906a 0x196c2928bd4804f) (w 0x6446285dd0cee 0x8445540338002 0x20d448a8875083e 0x9c3028033052e)))) (q (q (w 0x226c00f800100da 0xc00c800f000a 0x2552010c8c50bba 0x169433b80330062) (w 0x840008607118a 0x18941e680888043 0x181c2938b451412 0x25f401485410b4a)) (q (w 0x20b448689590fa6 0x8434e88231056 0x1444d801f0bba 0x196c1df8003001e) (w 0x640008677118a 0x1f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867902),(1,1867821),(2,1482796),(3,16980599013),(4,1867861),(5,1572991),(7,1026926826301489180),(8,15368462389),(9,1135013217291632664),(10,139101173284892),(11,125357277806616),(12,1867872),(14,64380760693741851989418025),(17,15570837630),(18,139103590096998),(20,14295023656),(21,8043753309118886043745),(22,120960776315059),(23,8154433773561143353441),(27,75564985024913520118784028),(28,83566709350441),(29,85837312243812533516058644),(30,54407270264882599228514357),(31,96),(32,1876121),(35,117110136283164),(36,14228652184),(41,11363433064927097757721),(44,8449559148646590742674),(45,126035128817723472588546073),(49,213858098855952),(52,16980418729),(54,1745001),(55,8707894644217725878421),(56,10478187529762070798348),(60,37782510945674364967034905),(62,309521886043736398336889167897),(64,309517654655852345187541221396),(69,574473397570495104619438817444),(70,15237582618668124741673),(72,16845856894),(73,17248559230),(77,563005482315620377),(79,810717758425079833),(89,4612100382032457539604),(95,1139539363417915420),(96,37782510824072226487377945),(99,12953575550),(105,1126025815018348707),(116,17248559228),(123,1153025966668111967),(127,17247993920),(139,106115557138460),(144,139103053717532),(150,10404346509174138716187),(156,139100905971740),(159,9445858984955896807550),(170,1153058959533809790),(172,11275149415),(173,1153058958460067966),(175,12013019161),(180,106111328157724),(181,1153027620096876670),(191,12953043040),(199,1711436584387452957),(205,12986944727638819971089),(228,314474552489270128004347174937),(252,9445872504553489309877),(283,54406347918656320527835161),(288,1076452681126789223),(312,1153060608197271596),(321,4612122914324245553177),(365,1153060608599924780),(375,1711436585662636077),(382,140750441898165),(388,1630311),(405,139101174472748),(411,1581152),(436,619040448021282386037536604338),(439,15638241382),(440,139104127393836),(452,1139540462862344236),(459,1720444884563222575),(477,1031430429688086572),(484,693275741697817796392014520342),(506,12953542679),(515,1026941676018139349),(552,17248559200),(608,139103590424678),(618,1482869),(866,37783433390989184003276848),(930,3186971),(938,3547421),(964,3547445),(1001,3481969),(1100,12752167065),(1155,2097305),(1173,106390084249006641569308697),(1180,14295400541),(1181,14899912902),(1184,1126024166355148978),(1188,1900757),(1196,3383679),(1201,117112149655684),(1204,17249050750),(1211,309521886338924840862301749280),(1214,3514721),(1230,12617949348),(1234,125906699329699),(1241,1153060608600219836),(1247,139101174472732),(1321,93091568020694714965925929),(1336,17181745321),(1340,1900697),(1385,117110136389781),(1446,99515802738716),(1451,1777760),(1502,1153060607526346940),(1505,12148048020),(1559,12986944725439595782176),(1598,15369699497),(1664,37783433264874648796110873),(1680,1153060609606656188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x226c007809b002d 0x23244628003000a 0x40058003002a 0xdc427b8388801f) (w 0x56000800b0006 0x112401784070055 0x640008309092a 0x72446440178052)) (q (w 0x7dc0078019067a 0x4002889b002e 0x7200fc8c50006 0x19dc26b80810146) (w 0x6400f80130bba 0x5c0fb800f0012 0x231400180051136 0x3e000800b00da))) (q (q (w 0x545de82db0819 0x2c00786f10656 0x2446080030002 0x2001c5570003) (w 0x16c400040098432 0x4e2a68000801f 0x200ac5690001 0x17dc00040178ae6)) (q (w 0xe00183ea8033 0x200ec20f0001 0x17c4000401f8446 0x9e63e80008043) (w 0x2014ca710001 0xda40004031934a 0xd61b780008067 0x2021c4c10001)))) (q (q (q (w 0x9400040418082 0x1e0038000804b 0x2022c9b30001 0x7e4000404b80b2) (w 0x13e1dd8000809b 0x2028c2710001 0x22c000405581a6 0x166034800080af)) (q (w 0x2008c0110001 0x4444d400180de 0x103202ec8b30023 0x252200cc0190042) (w 0x2d341904021806a 0x84460405f8602 0x18401e88c880c3 0x19b422880931136))) (q (q (w 0x127402e803d806a 0x3202ec0350ce2 0x2674018805f003e 0x174024800d822e) (w 0xd4338849d0042 0x19c424e803c8063 0xe5c096403d806a 0x14343d4874500c6)) (q (w 0xec31d801b0006 0x1f4038892b185e 0x19dc05881971a02 0x25f442384d10336) (w 0x20bc41689590eaa 0x140c785e51046 0xc446088c90007 0x19b40498b570042))))) (q (q (q (q (w 0xd401e8671091e 0x6e01a8671093a 0x8400d8a790091 0x124021801b806a) (w 0x6e010801b004a 0xf22010c44d0095 0x2cc39d88ab07ea 0x9605784d700b6)) (q (w 0x181c04682cb0c51 0xda018c7d30036 0xd600d80c70122 0xde19a83050481) (w 0xca01dc6f100a1 0xac01784b9005a 0x24ec22484951292 0xb600d83090057))) (q (q (w 0x1af40228d21017d 0xec14188c8805f 0x211c44d88c1013e 0x26fc0174033805a) (w 0xc43c2402f800e 0x21d401780530efe 0x232407f805902b2 0x211c4608033046e)) (q (w 0x6c016889b077e 0x5a4016c041066e 0x21d401c8a528063 0x22ac177882f0f12) (w 0x24c0148907006a 0x226c32f8031005a 0x24c01788c88063 0x92017c031005a)))) (q (q (q (w 0x19bc2478875067a 0x24c014802f1136 0x24c4838847005a 0x120401b4025805a) (w 0xa40ad8155027e 0xb4049866f018e 0x1c464402f8036 0xb40bf8025005e)) (q (w 0x211a006c00d004b 0x9446080030922 0x6c184802b001a 0x2322006c0e90007) (w 0xc006866d009a 0x1b12001c041004a 0x1794165897701ee 0x13c42384d5032e))) (q (q (w 0x8c2d180c705f6 0x19bc247802910ea 0x135c17e88ab0cfa 0xc049816b022e) (w 0x8c02688c9004a 0x226400180250126 0xcdc0128003018e 0x8400b84768007)) (q (w 0x11c09083250d7e 0x2a006c139000e 0xc459400b8006 0x14008c011002f) (w 0x6e0048322800b 0xcfc002893900f1 0x5c0af801b10ea 0x344648011008e)))))) (q (q (q (w 0x3600b815f0022 0x6c02b801315a5 0x440048027001e 0x3406080048013) (w 0x57c0048875067e 0x258c32c4005802e 0x19b400e801f002a 0x25a400380111786)) (q (w 0x5c0af88c90016 0x640004009800a 0x232400380551282 0x245698013003a) (w 0x5c0af8011000a 0xfc0018049108e 0x82 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h56 h64 h91 h92 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478315 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,Z884,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2806⟩,⟨⟨(R u7 Z344 7),Z3998,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1102 u30 30),(R u107 Z2203 107),(R u57 Z3117 57)⟩,⟨Z546,(R u121 Z1271 121),Z2378,Z3322⟩,⟨(R u71 Z746 71),Z1545,Z2607,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,(R u37 Z1915 37),(R u56 Z2875 56)⟩,⟨⟨Z436,Z4028,Z436,Z436⟩,(R u7 Z1143 7),(R u124 Z2265 124),(R (R Z3181 u30 30) u64 64)⟩,⟨Z602,(R (R Z1337 u92 92) u122 122),(R Z2432 u103 103),Z3375⟩,⟨Z776,Z1581,(R Z2646 u123 123),Z3617⟩⟩,⟨⟨⟨Z181,Z3942,Z181,Z181⟩,(R Z966 u67 67),(R (R (R Z2058 u100 100) u103 103) u120 120),(R u57 Z2924 57)⟩,⟨⟨Z467,(R (R Z4105 u36 36) u100 100),Z467,Z467⟩,Z1187,Z2330,(R Z3210 u122 122)⟩,⟨(R Z675 u30 30),(R (R Z1418 u27 27) u60 60),(R u57 Z2490 57),Z3437⟩,⟨Z804,Z1611,(R u101 Z2729 101),Z3690⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3971,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1022 u92 92),Z2142,(R u57 Z2954 57)⟩,⟨⟨Z487,Z4156,Z487,Z487⟩,Z1219,Z2353,(R Z3262 u123 123)⟩,⟨(R u7 Z707 7),Z1529,Z2565,Z3500⟩,⟨Z859,(R Z1658 u92 92),(R u56 Z2766 56),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u101 Z1892 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z366 71),(R (R Z4005 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R (R u107 Z2220 107) u123 123),(R u121 Z3132 121)⟩,⟨Z568,(R u121 Z1279 121),Z2385,Z3328⟩,⟨Z758,Z1551,Z2617,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u101 Z1936 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z444,Z4050,Z444,Z444⟩,(R u7 Z1149 7),(R u37 Z2285 37),Z3186⟩,⟨Z618,(R u91 Z1378 91),(R Z2456 u64 64),Z3386⟩,⟨Z785,(R u91 Z1585 91),(R u56 Z2654 56),Z3632⟩⟩,⟨⟨⟨Z261,Z3951,Z261,Z261⟩,Z992,(R u121 (R u107 Z2093 107) 121),(R u57 Z2928 57)⟩,⟨⟨Z473,(R (R Z4112 u36 36) u100 100),Z473,Z473⟩,Z1194,Z2336,(R Z3232 u64 64)⟩,⟨Z685,(R Z1471 u30 30),(R u121 Z2516 121),Z3445⟩,⟨Z808,(R Z1627 u30 30),(R u101 Z2740 101),Z3708⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3978,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,Z2152,(R u124 Z3095 124)⟩,⟨Z491,(R Z1231 u120 120),Z2362,Z3294⟩,⟨(R u7 Z716 7),Z1533,Z2571,Z3510⟩,⟨Z869,(R (R Z1734 u33 33) u36 36),Z2770,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z901,(R u37 Z1906 37),Z2847⟩,⟨⟨(R u1 Z395 1),Z4012,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1126,Z2236,(R u121 Z3142 121)⟩,⟨Z572,(R Z1309 u30 30),(R (R Z2408 u39 39) u43 43),Z3337⟩,⟨Z768,Z1557,Z2624,Z3596⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,(R (R Z943 u3 3) u27 27),(R u101 Z1940 101),(R u57 Z2916 57)⟩,⟨⟨Z453,Z4063,Z453,Z453⟩,(R u71 Z1167 71),(R u101 Z2304 101),Z3193⟩,⟨Z628,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2461 u64 64),Z3422⟩,⟨Z794,(R u91 Z1590 91),(R u124 Z2688 124),Z3645⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3958,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1000,(R u121 (R u107 Z2106 107) 121),(R u121 Z2941 121)⟩,⟨⟨Z479,Z4135,Z479,Z479⟩,Z1199,Z2342,(R Z3236 u64 64)⟩,⟨Z694,Z1494,(R u121 Z2529 121),Z3454⟩,⟨(R u1 Z814 1),(R Z1631 u64 64),Z2753,Z3733⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3983,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1051,(R Z2164 u122 122),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R u57 Z1242 57),Z2368,(R u124 Z3303 124)⟩,⟨(R u7 Z723 7),Z1537,Z2583,Z3519⟩,⟨Z876,Z1757,Z2784,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3841,(R u1 Z41 1),(R u1 Z41 1)⟩,Z905,(R u37 Z1910 37),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u65 Z418 65),Z4019,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R u124 (R u107 Z2255 107) 124),(R u121 Z3150 121)⟩,⟨(R Z596 u92 92),(R Z1313 u30 30),(R u107 Z2415 107),Z3352⟩,⟨Z772,Z1569,(R Z2641 u123 123),Z3613⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,(R u91 Z952 91),(R u56 Z2025 56),(R u57 Z2920 57)⟩,⟨⟨Z457,Z4073,Z457,Z457⟩,(R u71 Z1175 71),(R u101 Z2316 101),(R Z3205 u122 122)⟩,⟨Z644,Z1405,Z2482,Z3430⟩,⟨Z798,(R u91 Z1597 91),(R u37 Z2712 37),Z3665⟩⟩,⟨⟨⟨Z290,Z3962,Z290,Z290⟩,(R Z1017 u92 92),Z2138,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z483,Z4148,Z483,Z483⟩,Z1203,Z2346,Z3247⟩,⟨Z702,Z1498,Z2557,Z3471⟩,⟨(R u65 Z843 65),(R Z1653 u92 92),Z2760,Z3754⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3992,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),(R Z2169 u122 122),(R u57 Z3110 57)⟩,⟨(R u107 (R u91 Z529 91) 107),(R u57 Z1254 57),Z2373,Z3317⟩,⟨(R u71 Z739 71),Z1541,(R Z2591 u122 122),Z3531⟩,⟨Z880,(R (R Z1761 u97 97) u100 100),Z2797,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,Z885,(R u37 Z1875 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z361 71),Z3999,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,(R u107 Z2205 107),(R u57 Z3118 57)⟩,⟨Z557,(R u121 (R u91 Z1274 91) 121),Z2379,Z3324⟩,⟨(R u71 Z748 71),Z1546,Z2612,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,(R u101 Z1932 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,(R u7 Z1145 7),(R u124 Z2268 124),(R (R Z3182 u30 30) u64 64)⟩,⟨Z605,(R (R Z1338 u92 92) u122 122),Z2435,Z3382⟩,⟨Z777,Z1582,Z2647,Z3618⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,Z970,Z2064,(R u57 Z2925 57)⟩,⟨⟨Z469,(R (R Z4107 u36 36) u100 100),Z469,Z469⟩,(R u56 Z1189 56),Z2332,Z3211⟩,⟨(R Z678 u30 30),Z1447,(R u57 Z2493 57),Z3439⟩,⟨Z805,Z1612,(R u101 Z2732 101),Z3691⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3973,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1023,Z2143,(R u57 Z2955 57)⟩,⟨⟨Z488,Z4157,Z488,Z488⟩,Z1220,Z2356,(R Z3263 u123 123)⟩,⟨(R u7 Z710 7),Z1530,Z2567,Z3501⟩,⟨Z864,Z1712,(R u56 Z2767 56),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,Z895,(R u101 Z1901 101),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z368 71),Z4008,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1115,(R (R u107 Z2221 107) u123 123),(R u121 Z3136 121)⟩,⟨Z569,(R u121 Z1280 121),Z2386,Z3331⟩,⟨Z759,Z1553,Z2618,Z3587⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,(R u101 Z1937 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z446,(R (R Z4053 u36 36) u100 100),Z446,Z446⟩,(R u71 Z1161 71),(R u37 Z2291 37),Z3187⟩,⟨(R Z621 u5 5),(R u91 Z1381 91),(R Z2458 u64 64),Z3390⟩,⟨Z787,(R u91 Z1586 91),(R u56 Z2660 56),Z3635⟩⟩,⟨⟨⟨Z264,Z3953,Z264,Z264⟩,Z995,(R u121 Z2096 121),(R u57 Z2929 57)⟩,⟨⟨Z476,(R (R Z4113 u36 36) u100 100),Z476,Z476⟩,(R u56 Z1195 56),Z2339,(R Z3233 u64 64)⟩,⟨Z688,(R Z1472 u30 30),(R u121 Z2519 121),Z3446⟩,⟨Z809,(R (R Z1628 u30 30) u64 64),(R u101 Z2742 101),Z3710⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3979,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1044 u5 5),Z2156,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨Z492,(R Z1232 u120 120),Z2365,(R u124 Z3296 124)⟩,⟨(R u7 Z719 7),Z1534,Z2577,Z3512⟩,⟨Z871,(R (R Z1735 u33 33) u36 36),Z2771,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,(R u37 Z1907 37),Z2850⟩,⟨⟨(R u1 Z398 1),Z4015,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R u107 Z2250 107),(R u121 Z3143 121)⟩,⟨Z576,(R Z1310 u30 30),(R u107 Z2409 107),Z3339⟩,⟨Z769,Z1562,Z2626,Z3609⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u91 Z945 91),(R u101 Z1941 101),(R u57 Z2917 57)⟩,⟨⟨Z454,(R (R Z4067 u36 36) u100 100),Z454,Z454⟩,(R u71 Z1169 71),(R u101 Z2307 101),Z3199⟩,⟨Z631,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2464,Z3424⟩,⟨Z795,(R u91 Z1591 91),(R (R Z2696 u100 100) u120 120),Z3651⟩⟩,⟨⟨⟨Z285,Z3959,Z285,Z285⟩,Z1002,Z2117,(R u121 Z2942 121)⟩,⟨⟨Z480,Z4138,Z480,Z480⟩,(R u56 Z1200 56),Z2343,Z3240⟩,⟨Z699,Z1495,(R u121 Z2532 121),Z3456⟩,⟨(R u1 Z823 1),(R (R Z1632 u30 30) u64 64),(R u56 Z2754 56),Z3739⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3984,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1054,(R Z2166 u122 122),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨(R u91 Z522 91),(R u57 Z1244 57),Z2369,Z3306⟩,⟨(R u7 Z725 7),Z1538,Z2586,Z3524⟩,⟨Z877,Z1758,Z2786,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,Z906,(R u37 Z1911 37),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z4022 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1137 7),(R u107 Z2256 107),Z3158⟩,⟨(R Z597 u92 92),(R Z1314 u30 30),Z2418,Z3353⟩,⟨Z773,(R Z1578 u27 27),(R Z2642 u123 123),Z3614⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3939,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z956,(R u56 Z2027 56),(R u57 Z2921 57)⟩,⟨⟨Z458,Z4074,Z458,Z458⟩,Z1177,(R u101 Z2317 101),(R Z3206 u122 122)⟩,⟨(R Z647 u69 69),Z1406,Z2483,Z3433⟩,⟨Z800,(R u91 Z1598 91),(R u37 Z2716 37),Z3666⟩⟩,⟨⟨⟨Z293,Z3964,Z293,Z293⟩,(R Z1018 u92 92),Z2139,(R u57 Z2951 57)⟩,⟨⟨Z484,Z4151,Z484,Z484⟩,Z1209,Z2348,(R Z3258 u123 123)⟩,⟨Z703,Z1499,Z2562,Z3472⟩,⟨(R u65 Z847 65),(R Z1654 u92 92),Z2762,Z3756⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3993,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R u107 Z2197 107),(R u57 Z3111 57)⟩,⟨(R u91 Z531 91),(R u121 (R u91 Z1265 91) 121),Z2374,Z3318⟩,⟨(R u71 Z740 71),Z1542,(R Z2592 u122 122),Z3534⟩,⟨Z881,(R (R Z1762 u97 97) u100 100),Z2798,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3821,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z362 71),Z4001,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1107,(R (R u107 Z2217 107) u123 123),(R u57 Z3123 57)⟩,⟨Z564,(R u121 (R u91 Z1276 91) 121),Z2381,Z3325⟩,⟨(R u71 Z749 71),Z1548,Z2615,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,Z911,(R u101 Z1933 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z441,Z4032,Z441,Z441⟩,(R u7 Z1146 7),Z2276,(R Z3183 u30 30)⟩,⟨Z609,(R Z1339 u122 122),Z2437,Z3384⟩,⟨Z778,Z1583,(R u56 Z2648 56),Z3619⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3945,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z977,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z470,(R (R Z4108 u36 36) u100 100),Z470,Z470⟩,(R u56 Z1191 56),Z2333,Z3230⟩,⟨Z679,(R Z1469 u30 30),(R u57 Z2497 57),Z3441⟩,⟨Z806,Z1614,(R u101 Z2736 101),Z3692⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3974,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,Z2148,(R u57 Z2956 57)⟩,⟨⟨Z489,Z4160,Z489,Z489⟩,Z1222,Z2358,(R u124 Z3291 124)⟩,⟨(R u7 Z713 7),Z1531,Z2568,Z3505⟩,⟨Z866,Z1729,(R u56 Z2768 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3827,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2832 u39 39)⟩,⟨⟨(R u71 Z369 71),Z4010,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R (R u107 Z2222 107) u123 123),(R u121 Z3137 121)⟩,⟨Z570,Z1288,Z2392,Z3333⟩,⟨Z761,Z1555,Z2619,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u101 Z1938 101),(R u57 Z2914 57)⟩,⟨⟨Z450,Z4058,Z450,Z450⟩,(R u71 Z1163 71),(R u37 Z2294 37),Z3188⟩,⟨(R Z625 u5 5),(R u91 Z1384 91),(R Z2459 u64 64),Z3401⟩,⟨Z790,Z1588,(R u124 Z2675 124),Z3639⟩⟩,⟨⟨⟨Z267,Z3954,Z267,Z267⟩,Z996,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,(R u56 Z1197 56),Z2340,(R Z3234 u64 64)⟩,⟨Z690,Z1487,(R u121 Z2523 121),Z3449⟩,⟨Z810,(R (R Z1629 u30 30) u64 64),(R u101 Z2745 101),Z3713⟩⟩,⟨⟨⟨Z334,Z3980,Z334,Z334⟩,(R Z1046 u5 5),Z2158,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨Z493,(R Z1233 u120 120),Z2366,(R u124 Z3297 124)⟩,⟨(R u7 Z720 7),Z1535,Z2579,Z3515⟩,⟨Z873,Z1755,Z2772,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,(R u37 Z1908 37),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z410,Z4016,Z410,Z410⟩,Z1128,(R u124 (R u107 Z2252 107) 124),(R u121 Z3144 121)⟩,⟨Z577,(R Z1311 u30 30),Z2411,Z3341⟩,⟨Z770,Z1563,Z2627,Z3610⟩⟩,⟨⟨⟨Z152,Z3882,Z152,Z152⟩,Z947,Z1957,(R u57 Z2918 57)⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,(R u71 Z1172 71),(R u101 Z2310 101),Z3200⟩,⟨Z632,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2471,Z3425⟩,⟨Z796,(R u91 Z1592 91),Z2700,Z3661⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,Z1003,Z2132,(R u121 Z2943 121)⟩,⟨⟨Z481,Z4139,Z481,Z481⟩,(R u56 Z1201 56),Z2344,Z3241⟩,⟨Z700,Z1496,(R Z2537 u97 97),Z3458⟩,⟨Z833,Z1641,(R u56 Z2755 56),Z3746⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z3987 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1058,(R Z2167 u122 122),Z3105⟩,⟨(R u91 Z525 91),(R u57 Z1245 57),Z2371,(R u124 Z3309 124)⟩,⟨(R u71 Z733 71),Z1539,(R Z2588 u122 122),Z3528⟩,⟨Z878,(R (R Z1759 u97 97) u100 100),Z2788,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,(R u37 Z1912 37),(R u56 Z2860 56)⟩,⟨⟨(R u65 Z424 65),Z4025,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R u124 (R u107 Z2259 107) 124),(R Z3179 u64 64)⟩,⟨(R Z598 u92 92),Z1331,(R u107 Z2420 107),Z3372⟩,⟨Z774,(R Z1579 u27 27),(R Z2644 u123 123),Z3615⟩⟩,⟨⟨⟨Z178,Z3940,Z178,Z178⟩,(R u91 Z958 91),(R u56 Z2031 56),(R u57 Z2922 57)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,Z1182,Z2325,(R Z3207 u122 122)⟩,⟨(R Z651 u69 69),Z1408,Z2484,Z3434⟩,⟨Z801,Z1603,(R u37 Z2719 37),Z3670⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3965,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1020 u92 92),Z2140,(R u57 Z2952 57)⟩,⟨⟨Z485,Z4152,Z485,Z485⟩,Z1210,Z2349,(R Z3259 u123 123)⟩,⟨Z704,Z1527,Z2563,Z3477⟩,⟨(R u65 Z849 65),(R Z1655 u92 92),(R u56 Z2764 56),Z3757⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3994,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1098 u30 30),(R u107 Z2198 107),(R u57 Z3112 57)⟩,⟨(R u107 (R u91 Z535 91) 107),(R u121 Z1268 121),Z2375,Z3319⟩,⟨(R u71 Z742 71),Z1543,(R Z2593 u122 122),Z3545⟩,⟨Z882,Z1765,Z2799,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z892,(R u101 Z1891 101),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z365 71),Z4002,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R (R u107 Z2219 107) u123 123),(R u57 Z3124 57)⟩,⟨Z567,(R u121 (R u91 Z1277 91) 121),Z2382,Z3327⟩,⟨(R u71 Z751 71),Z1550,Z2616,Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,(R u101 Z1934 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z443,Z4033,Z443,Z443⟩,(R u7 Z1148 7),(R u37 Z2278 37),(R (R Z3184 u30 30) u64 64)⟩,⟨Z615,(R (R Z1340 u92 92) u122 122),Z2440,Z3385⟩,⟨Z780,(R u91 Z1584 91),Z2651,Z3620⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z3948 u36 36) u100 100),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z982,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z472,(R (R Z4109 u36 36) u100 100),Z472,Z472⟩,Z1193,Z2335,Z3231⟩,⟨Z682,(R Z1470 u30 30),(R u57 Z2499 57),Z3443⟩,⟨Z807,Z1623,(R u101 Z2738 101),Z3696⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3975,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,Z2150,(R u57 Z3010 57)⟩,⟨⟨Z490,Z4167,Z490,Z490⟩,Z1225,Z2361,Z3293⟩,⟨(R u7 Z714 7),Z1532,Z2570,Z3509⟩,⟨Z868,Z1732,(R u56 Z2769 56),Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z899,Z1905,Z2843⟩,⟨⟨Z386,Z4011,Z386,Z386⟩,Z1125,Z2223,(R u121 Z3138 121)⟩,⟨Z571,Z1302,(R (R Z2404 u39 39) u43 43),Z3335⟩,⟨Z764,Z1556,Z2623,Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z938 u3 3) u27 27),(R u101 Z1939 101),(R u57 Z2915 57)⟩,⟨⟨Z452,Z4059,Z452,Z452⟩,(R u71 Z1165 71),Z2299,Z3192⟩,⟨Z626,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2460 u64 64),Z3408⟩,⟨Z791,Z1589,(R u124 Z2682 124),Z3644⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3955,(R Z269 u5 5),(R Z269 u5 5)⟩,Z999,(R u121 (R u107 Z2102 107) 121),(R u121 Z2940 121)⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,(R u56 Z1198 56),Z2341,(R Z3235 u64 64)⟩,⟨Z691,Z1489,(R u121 Z2525 121),Z3452⟩,⟨Z811,(R (R Z1630 u30 30) u64 64),Z2748,Z3715⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3981,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1049 u5 5),Z2161,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨Z494,Z1235,Z2367,(R u124 Z3302 124)⟩,⟨(R u7 Z722 7),Z1536,Z2580,Z3517⟩,⟨Z875,Z1756,Z2773,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,Z904,(R u37 Z1909 37),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u65 Z415 65),Z4018,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1132 7),(R u107 Z2253 107),(R u121 Z3149 121)⟩,⟨(R Z595 u92 92),Z1312,(R u107 Z2414 107),Z3351⟩,⟨Z771,Z1568,Z2630,Z3612⟩⟩,⟨⟨⟨Z155,Z3884,Z155,Z155⟩,(R u91 Z948 91),Z2011,(R u57 Z2919 57)⟩,⟨⟨Z456,Z4072,Z456,Z456⟩,(R u71 Z1174 71),(R u101 Z2311 101),Z3204⟩,⟨Z635,(R (R u91 Z1393 91) u123 123),Z2474,Z3427⟩,⟨Z797,Z1594,(R u37 Z2703 37),Z3663⟩⟩,⟨⟨⟨Z289,Z3961,Z289,Z289⟩,Z1006,Z2135,(R u121 Z2944 121)⟩,⟨⟨Z482,Z4147,Z482,Z482⟩,(R u56 Z1202 56),Z2345,Z3246⟩,⟨Z701,Z1497,Z2541,Z3469⟩,⟨(R u65 Z840 65),Z1642,Z2758,Z3752⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3990,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨(R u107 Z526 107),(R u57 Z1253 57),Z2372,(R Z3314 u120 120)⟩,⟨(R u71 Z736 71),Z1540,(R Z2589 u122 122),Z3530⟩,⟨Z879,(R (R Z1760 u97 97) u100 100),Z2796,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,Z908,(R u37 Z1913 37),(R u56 Z2869 56)⟩,⟨⟨(R u65 Z428 65),Z4027,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1141 7),(R u124 Z2261 124),(R (R Z3180 u30 30) u64 64)⟩,⟨Z599,(R (R Z1336 u92 92) u122 122),(R u107 Z2427 107),Z3373⟩,⟨Z775,(R u91 Z1580 91),(R Z2645 u123 123),Z3616⟩⟩,⟨⟨⟨Z179,Z3941,Z179,Z179⟩,(R u91 Z961 91),(R (R Z2033 u36 36) u39 39),(R u57 Z2923 57)⟩,⟨⟨Z460,Z4078,Z460,Z460⟩,(R u56 Z1186 56),Z2329,(R Z3209 u122 122)⟩,⟨Z652,Z1411,Z2487,Z3436⟩,⟨Z802,Z1606,Z2722,Z3689⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z3968 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1021 u92 92),Z2141,(R u57 Z2953 57)⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,Z1213,Z2351,(R Z3260 u123 123)⟩,⟨Z705,Z1528,Z2564,Z3495⟩,⟨(R u65 Z853 65),(R Z1657 u92 92),(R u56 Z2765 56),Z3758⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3997,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1100 u30 30),(R u107 Z2200 107),(R u57 Z3116 57)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u121 Z1270 121),Z2377,Z3321⟩,⟨(R u71 Z745 71),Z1544,Z2594,Z3563⟩,⟨Z883,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R Z2802 u120 120),Z3803⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
