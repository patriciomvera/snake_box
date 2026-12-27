import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2366294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087637548) (lf 57349) (lf 57349)) (lf 8338730055520019054755) (lf 140200551866527) (lf 1080994217999302828)) (node (node (lf 647185) (lf 17047224384) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 5436448837) (lf 141303419248833)) (node (node (lf 7822122132367603810436) (lf 1966310) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 123709622509781) (lf 3342661)) (node (lf 121508719730829) (lf 864792845495894168) (lf 9445746397716005126304) (lf 15301927012))) (node (node (node (lf 4630585349) (lf 12080185396) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 106115691389089) (lf 1153054011731837104)) (node (node (lf 14026940557) (lf 1597564) (lf 14026940557) (lf 14026940557)) (lf 90673421238057828838834188) (lf 663631) (lf 3211529)) (node (lf 7896026205551489900678) (lf 12148170915) (lf 14698569883) (lf 3514795)) (node (lf 12819112095) (lf 35738222026805) (lf 1099008066820260004) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 1491023) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 1613893) (lf 16443547861)) (node (node (lf 14161207443) (lf 15301640271) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488486540) (lf 14430150867) (lf 3522841)) (node (lf 7969822186296669536392) (lf 101716973625493) (lf 123709890863261) (lf 3441021)) (node (lf 53330676293649) (lf 68723570810925) (lf 598057) (lf 10469629980))) (node (node (node (lf 756688309476966532) (lf 123157785346106) (lf 756688309476966532) (lf 756688309476966532)) (lf 101716705222823) (lf 5436416009) (lf 141304358985951)) (node (node (lf 99516071190675) (lf 17047388244) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 9003002018649834406084) (lf 3522869)) (node (lf 85837127663781805736280084) (lf 855785096552530086) (lf 1843297) (lf 12885426183)) (node (lf 123708011454609) (lf 35738356244527) (lf 68726792478821) (lf 11274879016)))) (node (node (node (node (lf 1106053) (lf 116559775957036) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 9371810785588751483038) (lf 132507192090799)) (node (node (lf 647215) (lf 1695939) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 7315628109) (lf 3195139)) (node (node (lf 1252017190627065862) (lf 2081008) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 132504104607917) (lf 123159866687700) (lf 3260747)) (node (lf 8117414157133615939724) (lf 1414164371881811994) (lf 15772459235) (lf 1966215))) (node (node (node (lf 11074084997) (lf 14362771508) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 7121298999747529801888) (lf 1153054011597390000)) (node (node (lf 11879587985) (lf 1695816) (lf 11879587985) (lf 11879587985)) (lf 97318390292621) (lf 1695943) (lf 3162383)) (node (lf 1261021641035644936) (lf 12282388627) (lf 68725987057755) (lf 3178861)) (node (lf 14966579355) (lf 33539064504365) (lf 1099008066820014244) (lf 15436283928))) (node (node (node (lf 1122313) (lf 15033876576) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 125908377247941) (lf 17114816747)) (node (node (lf 15944596496403) (lf 1966159) (lf 15944596496403) (lf 15944596496403)) (lf 3288719403) (lf 14430134419) (lf 3359011)) (node (lf 32437673631771) (lf 134702859460757) (lf 1008927827197264028) (lf 10201653272)) (node (lf 106113677910169) (lf 106115557187757) (lf 1630363545496281130) (lf 125354795368476))) (node (node (node (lf 24740957888517) (lf 12483264570) (lf 24740957888517) (lf 24740957888517)) (lf 828759099802173604) (lf 876623) (lf 140204578824383)) (node (node (lf 117110136283283) (lf 1966294) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 9003002017000365523092) (lf 3244351)) (node (lf 88521223397517) (lf 855784546461073558) (lf 1585320401323032608) (lf 1105987)) (node (lf 8265006124671490523280) (lf 106115691405487) (lf 13429720636300764741676) (lf 14362673192)))) (node (node (node (node (lf 1204359) (lf 15436447788) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 35738356162593) (lf 140203773485231)) (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 14027432077) (lf 3318163)) (node (lf 100615985504407) (lf 132503030800529) (lf 6241869851) (lf 3391829)) (node (lf 2214846487) (lf 138001528610971) (lf 15772442787) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 16107601972) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 9445602264933327044768) (lf 2007219)) (node (node (lf 1204243) (lf 15301640264) (lf 1204243) (lf 1204243)) (lf 130303739125901) (lf 12396576851988690042896) (lf 3211543)) (node (lf 101715631349911) (lf 1482805) (lf 68725987057693) (lf 3285391)) (node (lf 1318945) (lf 68723570860077) (lf 130857387704518) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 1491068) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 1026937276964839618) (lf 16846119099)) (node (node (lf 29139004497941) (lf 2080847) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 186923151433796) (lf 3391789)) (node (lf 102815008792731) (lf 9002857885867424759956) (lf 1576312102422429726) (lf 11275395112)) (node (lf 106113677893785) (lf 103916399599773) (lf 15906726059) (lf 17046929436))) (node (node (node (lf 95118293082253) (lf 13893107776) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802157192) (lf 1794253) (lf 1153061709118554302)) (node (node (lf 99516071190661) (lf 15436873824) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 119311441649815) (lf 3350935)) (node (lf 121506572230805) (lf 106115288719529) (lf 123710025212065) (lf 1105999)) (node (lf 11208532131) (lf 106115691372703) (lf 132507057823949) (lf 16107503656)))) (node (node (node (node (lf 1597603) (lf 12215287860) (lf 1597603) (lf 1597603)) (lf 125905424130211) (lf 1441187619047604256) (lf 141303419363565)) (node (node (lf 1187857) (lf 1884227) (lf 1187857) (lf 1187857)) (lf 59926672416805) (lf 15906611405) (lf 3449251)) (node (lf 118209782145171) (lf 8855301943827497287824) (lf 16846135515) (lf 3277151)) (node (lf 6375596055) (lf 9224227824150619963546) (lf 7315693605) (lf 105563317338136))) (node (node (node (lf 1105927) (lf 12886392896) (lf 1105927) (lf 1105927)) (lf 8412526037914533249156) (lf 1614019) (lf 1859795)) (node (node (lf 10403094675) (lf 2080840) (lf 10403094675) (lf 10403094675)) (lf 130303739076749) (lf 132506252353681) (lf 3375385)) (node (lf 119309428072601) (lf 1387141674136010772) (lf 123709890977949) (lf 3219847)) (node (lf 53328528777241) (lf 68723839311925) (lf 1071983720075411622) (lf 102265050841116))) (node (node (node (lf 92919001325701) (lf 12482838586) (lf 92919001325701) (lf 92919001325701)) (lf 2751766537) (lf 963883583311200390) (lf 208915598639164)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 121510599237843) (lf 3375413)) (node (lf 981871590655615122) (lf 105015777091751) (lf 140202833862815) (lf 12080701492)) (node (lf 123708011454621) (lf 103915996946589) (lf 15772442795) (lf 102265856147496))) (node (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1794243) (lf 1148555359906676926)) (node (node (lf 117108525670533) (lf 15436906596) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849709) (lf 999917878962176150) (lf 3506497)) (node (lf 121506840682645) (lf 106115288703129) (lf 141302345474209) (lf 1753223)) (node (lf 11476983971) (lf 105015911309487) (lf 1080994218402152652) (lf 12215222316))))) (node (node (node (node (node (lf 155655) (lf 11543314476) (lf 155655) (lf 155655)) (lf 1351717) (lf 140200551833775) (lf 201218077605934)) (node (node (lf 253959) (lf 589891) (lf 253959) (lf 253959)) (lf 129204227498147) (lf 6241755205) (lf 141304291786976)) (node (node (lf 7822230218758660702340) (lf 1884284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318390276241) (lf 119311441764505) (lf 3162443)) (node (lf 6936696433977169445004) (lf 864792845361676440) (lf 9445746397715736690848) (lf 1884167))) (node (node (node (lf 2483200005) (lf 12080242740) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 141300197744825) (lf 1085498367919390896)) (node (node (lf 10805715081) (lf 2080835) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307602444) (lf 778319) (lf 3178765)) (node (lf 1253401) (lf 12148170899) (lf 16846119067) (lf 3228009)) (node (lf 14966595743) (lf 35738222026797) (lf 1062975421309026468) (lf 14362542104))) (node (node (node (lf 1237127) (lf 1695926) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 55531042054213) (lf 16443547829)) (node (node (lf 14161240211) (lf 15302516836) (lf 14161240211) (lf 14161240211)) (lf 8707709974640019669132) (lf 14698586323) (lf 3195163)) (node (lf 7969822190145161576584) (lf 134702591025301) (lf 121510330736797) (lf 3506557)) (node (lf 88521357631641) (lf 68723570810909) (lf 197918804475944) (lf 116558702215196))) (node (node (node (lf 756688309946753158) (lf 125356808634426) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318121824393) (lf 647245) (lf 141304358985919)) (node (node (lf 117108257235091) (lf 15034138720) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 8117540287063797563540) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 855785096552530070) (lf 1585320401457348688) (lf 12886007872)) (node (lf 7084274890716363292816) (lf 35738356244511) (lf 68726792478765) (lf 11274936360)))) (node (node (node (node (lf 1204357) (lf 14362705964) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 9371810785588483047582) (lf 140203907735783)) (node (node (lf 9961593105864873607174) (lf 14228676692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 14027432133) (lf 3227907)) (node (node (lf 87421443301523) (lf 2080892) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 119311374647448) (lf 3293515)) (node (lf 8117414155484147122316) (lf 1414163272302936090) (lf 15369789603) (lf 1106044))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 9445602264933595545776) (lf 2056437)) (node (node (lf 14027071633) (lf 14227767368) (lf 14027071633) (lf 14027071633)) (lf 103915460059301) (lf 1827023) (lf 3211535)) (node (lf 1261025489527685128) (lf 12550824099) (lf 68725718605909) (lf 3244397)) (node (lf 12819095703) (lf 33539064504349) (lf 131407143526599) (lf 16107372568))) (node (node (node (lf 22541666164741) (lf 15302312036) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 117111747289221) (lf 17114816731)) (node (node (lf 29138736029715) (lf 1966287) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 14698569875) (lf 3424547)) (node (lf 32437539397651) (lf 134702322458773) (lf 995415378645057692) (lf 10469212167)) (node (lf 123705863954585) (lf 106115557187741) (lf 16040960235) (lf 15436316700))) (node (node (node (lf 9887797112474236461060) (lf 17047175226) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 792726454291169416) (lf 12175328519692063703106) (lf 140204578693311)) (node (node (lf 86321931657349) (lf 1753212) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 9003002018649834291348) (lf 3277119)) (node (lf 103914654638235) (lf 106115288719541) (lf 123710025212121) (lf 1597575)) (node (lf 1335331) (lf 106115691405471) (lf 132507057873125) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 16107536428) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 1441187619047702576) (lf 140203773452463)) (node (node (lf 1302663) (lf 15033983072) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 14832738501) (lf 3326211)) (node (lf 118208171548823) (lf 132504104607889) (lf 6376087579) (lf 3424597)) (node (lf 2080595991) (lf 7010609527555859234970) (lf 8634112179769926238370) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 12080611380) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 9445602263833815416992) (lf 2056419)) (node (node (lf 1812127763) (lf 1884232) (lf 1812127763) (lf 1812127763)) (lf 103915728511141) (lf 132506252353741) (lf 3227927)) (node (lf 119307817394327) (lf 169328817643556) (lf 68725718556749) (lf 3252619)) (node (lf 35736342749209) (lf 68723570860061) (lf 130857387704486) (lf 94568469331996))) (node (node (node (lf 79791760605864921497911300) (lf 2080950) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 954875284410613892) (lf 1144052309766652090)) (node (node (lf 46731190542357) (lf 2080975) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 186923151433748) (lf 3522861)) (node (lf 102814874558611) (lf 9002839869819446395028) (lf 123710025195735) (lf 11543085063)) (node (lf 123705863938201) (lf 106115557138605) (lf 16040943843) (lf 94569274638376))) (node (node (node (lf 112710479126669) (lf 116561118134336) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 1925325) (lf 1153061709118423230)) (node (node (lf 117108257235077) (lf 16107962464) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 118211661586583) (lf 3375425)) (node (lf 121506572230797) (lf 106115288719513) (lf 123709890961617) (lf 1695879)) (node (lf 11476967587) (lf 140200686117047) (lf 132507057823917) (lf 11275305000)))) (node (node (node (node (lf 873787397950718084) (lf 102266661453876) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499043) (lf 1441187618913386528) (lf 132507192107185)) (node (node (lf 3288473609) (lf 1884355) (lf 3288473609) (lf 3288473609)) (lf 90671650296583557193433100) (lf 14832738445) (lf 3514795)) (node (lf 118209782210711) (lf 8855301943827363070096) (lf 14832853147) (lf 3318163)) (node (lf 6375858207) (lf 9224218816401005428890) (lf 6778560549) (lf 13087473688))) (node (node (node (lf 73735) (lf 1491011) (lf 73735) (lf 73735)) (lf 8412526040113556504708) (lf 1630403) (lf 1859763)) (node (node (lf 14161191059) (lf 14228774996) (lf 14161191059) (lf 14161191059)) (lf 6936768500368374268044) (lf 1080987069898670284) (lf 3408153)) (node (lf 6789122479188201341064) (lf 1387141674136010772) (lf 121510733455517) (lf 3375485)) (node (lf 53330676293661) (lf 35738221912093) (lf 827465) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 13893058618) (lf 92919001391241) (lf 92919001391241)) (lf 3288670217) (lf 1035941177349128326) (lf 1711436585126035516)) (node (node (lf 46732801187861) (lf 15436775508) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 121510330785989) (lf 3391797)) (node (lf 981886983952629915) (lf 105015777091735) (lf 140202699612375) (lf 1490951)) (node (lf 106113677861009) (lf 864795044787617948) (lf 16846250155) (lf 105564391079976))) (node (node (node (lf 918828891648401540) (lf 15436611648) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 1925315) (lf 141304358904033)) (node (node (lf 117110136348821) (lf 16107995236) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 972895731106496662) (lf 3522881)) (node (lf 121508719763613) (lf 101716973658265) (lf 9445746397716005191888) (lf 15033171975)) (node (lf 12013854883) (lf 105015911309471) (lf 1080994218402152620) (lf 102266124582956))))) (node (node (node (node (node (lf 286727) (lf 11543371820) (lf 286727) (lf 286727)) (lf 24741763391523) (lf 140200551833759) (lf 132507192090855)) (node (node (lf 385031) (lf 1597512) (lf 385031) (lf 385031)) (lf 129205167038635) (lf 7315497029) (lf 141303352131776)) (node (node (lf 7822230220957683957892) (lf 2080998) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833321) (lf 123709622509721) (lf 3195211)) (node (lf 8117288054694580748428) (lf 1531963) (lf 9445746396616225063072) (lf 1884295))) (node (node (node (lf 4630814725) (lf 13893009460) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 106115288670369) (lf 9445818464107209818288)) (node (node (lf 11879456905) (lf 2080963) (lf 11879456905) (lf 11879456905)) (lf 97318390292645) (lf 909391) (lf 3195149)) (node (lf 10330320810210796666888) (lf 12550856883) (lf 9224371956933029675162) (lf 3309929)) (node (lf 10671579287) (lf 35738222026781) (lf 1099004218327990436) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 14228570196) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 46734143692805) (lf 16443416757)) (node (node (lf 7748434236364146507923) (lf 1884239) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 14295916691) (lf 3326235)) (node (lf 7969822190145161560200) (lf 103915996881045) (lf 1008927827197329612) (lf 3539325)) (node (lf 106113677910173) (lf 68723570745373) (lf 1925227) (lf 14362574876))) (node (node (node (lf 1155085) (lf 15436562490) (lf 1155085) (lf 1155085)) (lf 101716168335497) (lf 745549) (lf 141304358887615)) (node (node (lf 99516339626131) (lf 15302574180) (lf 99516339626131) (lf 99516339626131)) (lf 26941189365801) (lf 9003002018649834406036) (lf 3440955)) (node (lf 85837127663781805736230924) (lf 828762948696850582) (lf 1585320401457348640) (lf 548871)) (node (lf 8265006124671624773784) (lf 1432179320012783646) (lf 68726792429613) (lf 13892911144)))) (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 9371806279240076607646) (lf 140203907735727)) (node (node (lf 1187975) (lf 1753155) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 14832771277) (lf 3252619)) (node (lf 100615582834835) (lf 106114751733905) (lf 123159866687640) (lf 3342667)) (node (lf 8117414157133615890572) (lf 105016045559979) (lf 15772475619) (lf 2080775))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 9445602264933595545760) (lf 2007267)) (node (node (lf 14027202705) (lf 1753160) (lf 14027202705) (lf 14027202705)) (lf 95119232770189) (lf 1958095) (lf 3260687)) (node (lf 1261025489527668744) (lf 12550824083) (lf 68725987057749) (lf 3211631)) (node (lf 14966579351) (lf 68723570860085) (lf 127008828350631) (lf 10201563160))) (node (node (node (lf 22541666230281) (lf 1884342) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 125907840311429) (lf 17114816699)) (node (node (lf 46730922074131) (lf 1015887) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 8043744303020015894674) (lf 3309863)) (node (lf 10404368998033204142098) (lf 6936804533563976614036) (lf 1008927826794610844) (lf 10470088732)) (node (lf 123708011454623) (lf 103916399665325) (lf 15906726115) (lf 16107405340))) (node (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 828755251310133384) (lf 1695949) (lf 140203773386943)) (node (node (lf 99516339658901) (lf 2080982) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 119311441748167) (lf 3309887)) (node (lf 121506840682651) (lf 101717107974313) (lf 123710025212113) (lf 589831)) (node (lf 2885984291) (lf 140200686117051) (lf 132507057873069) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 11543740460) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 1441187619047702560) (lf 8855513644349823500462)) (node (node (lf 1433759) (lf 15301640259) (lf 1433759) (lf 1433759)) (lf 26941055131661) (lf 15906480325) (lf 3350935)) (node (lf 118209782161559) (lf 7084346957107568115856) (lf 1558297154291458074) (lf 3490133)) (node (lf 4228112411) (lf 9224227824150620029098) (lf 1876069) (lf 12215058456))) (node (node (node (lf 13221798021) (lf 17047126068) (lf 13221798021) (lf 13221798021)) (lf 6641602578041397330052) (lf 1597507) (lf 2056403)) (node (node (lf 1234000593027235859) (lf 1966152) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318390243469) (lf 123709085556881) (lf 3277079)) (node (lf 119307280507017) (lf 169328817643540) (lf 68725718556701) (lf 3449251)) (node (lf 53330676293663) (lf 35738221977645) (lf 127008761233574) (lf 98966515908636))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 2751782921) (lf 1026932878448541828) (lf 208915598770268)) (node (node (lf 29138736029701) (lf 14363033684) (lf 29138736029701) (lf 29138736029701)) (lf 16040468655) (lf 186922681532436) (lf 3178801)) (node (lf 120407060603027) (lf 9002857884217955877012) (lf 140202833862875) (lf 11543830572)) (node (lf 106113677893777) (lf 106115557138589) (lf 16846282987) (lf 98967321215016))) (node (node (node (lf 95118293049477) (lf 14362869824) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 1794255) (lf 9445881521099197104318)) (node (node (lf 117110136316053) (lf 15033401440) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 122609976533143) (lf 3408193)) (node (lf 121508719730843) (lf 101717107875993) (lf 141302345474265) (lf 14228185172)) (node (lf 12013838499) (lf 140200686117039) (lf 132507057627309) (lf 17047027752)))) (node (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 106115691421873) (lf 141303419347153)) (node (node (lf 5436219409) (lf 1966147) (lf 5436219409) (lf 5436219409)) (lf 90673421238059478307651620) (lf 15906480269) (lf 3547567)) (node (lf 6715326495144419672198) (lf 12282405043) (lf 16846151899) (lf 3408225)) (node (lf 10805829787) (lf 9224227823600260169882) (lf 125909316706469) (lf 10201137176))) (node (node (node (lf 188423) (lf 1597622) (lf 188423) (lf 188423)) (lf 1324083581899038726) (lf 1728707) (lf 1728691)) (node (node (lf 10403111059) (lf 1753167) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 1008921229322190992) (lf 3424537)) (node (lf 7969714099905612644488) (lf 103916265447589) (lf 123709890928845) (lf 3391869)) (node (lf 35736342700049) (lf 68723839311917) (lf 827433) (lf 13087506460))) (node (node (node (lf 684626317392527492) (lf 116560715481146) (lf 684626317392527492) (lf 684626317392527492)) (lf 97318121824421) (lf 5436416069) (lf 1711436585126035516)) (node (node (lf 46732801122309) (lf 16107864148) (lf 46732801122309) (lf 46732801122309)) (lf 12819226791) (lf 121510599237829) (lf 3424565)) (node (lf 981886983952621714) (lf 105015642742935) (lf 140202699579551) (lf 1491079)) (node (lf 123705863905425) (lf 851282596235411612) (lf 9224444023324234498218) (lf 11274838056))) (node (node (node (lf 253969) (lf 16107700288) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 1925339) (lf 141304358904001)) (node (node (lf 117110136283269) (lf 15301836900) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849705) (lf 999917878962077846) (lf 3547567)) (node (lf 121506572181645) (lf 106115288604825) (lf 8302034753247350751392) (lf 15033491552)) (node (lf 15235080355) (lf 140200551866551) (lf 1080994218401956012) (lf 105564659515436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13892943916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902627) (lf 7084410014100092207262) (lf 140203907735787)) (node (node (lf 647199) (lf 1597519) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 5167947789) (lf 3187075)) (node (node (lf 1237015) (lf 1966204) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 123709622493337) (lf 3244363)) (node (lf 8117414157133615939732) (lf 1414164371881812010) (lf 15504023779) (lf 1966087))) (node (node (node (lf 10000343173) (lf 116560312827956) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 141300197695649) (lf 1153054011731607728)) (node (node (lf 14026940553) (lf 647240) (lf 14026940553) (lf 14026940553)) (lf 103915728511147) (lf 1712335) (lf 3326221)) (node (lf 1261025489527685140) (lf 12282388643) (lf 1810525) (lf 3359083)) (node (lf 12819095707) (lf 68723839311931) (lf 9003074083391570215076) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 1753270) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 97926681079912863791333380) (lf 134705476960436)) (node (node (lf 1220629) (lf 1884367) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 14698602707) (lf 3522845)) (node (lf 1269787) (lf 134702859460773) (lf 1008927827197329564) (lf 3383707)) (node (lf 123705863954589) (lf 106115557187765) (lf 7315742763) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 16107651130) (lf 24740957921293) (lf 24740957921293)) (lf 6789194545579406164104) (lf 745551) (lf 140204578824415)) (node (node (lf 117108525670547) (lf 1884374) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622125) (lf 9002984002601856041108) (lf 3211583)) (node (lf 88521223397525) (lf 855785096552431766) (lf 1585320401457250336) (lf 1597447)) (node (lf 8265006124671624741008) (lf 106115691405495) (lf 68726792233005) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 125355869110316) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 1581121) (lf 140203773485287)) (node (node (lf 1302673) (lf 1753283) (lf 1302673) (lf 1302673)) (lf 1053944579064430763) (lf 15906513101) (lf 3285391)) (node (lf 118207768879251) (lf 132504104607913) (lf 123159866671256) (lf 3178833)) (node (lf 2214846491) (lf 105015911211163) (lf 15504007331) (lf 2080903))) (node (node (node (lf 13221601413) (lf 15436513332) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 9445602264933595480224) (lf 2007251)) (node (node (lf 7674638256168252833928) (lf 15033172040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125925) (lf 1712209) (lf 3391763)) (node (lf 88520954929301) (lf 6863008549520194945170) (lf 53332555767837) (lf 3244399)) (node (lf 8191210140627843104918) (lf 33539064438813) (lf 131407143297191) (lf 17046896664))) (node (node (node (lf 40133852274697) (lf 1966262) (lf 40133852274697) (lf 40133852274697)) (lf 8486285992611741450374) (lf 125908377182341) (lf 16846250171)) (node (node (lf 46732801122323) (lf 1695868) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 1744981) (lf 3326247)) (node (lf 87421711769747) (lf 9002857885867424759972) (lf 1826911) (lf 11274616839)) (node (lf 88521223381137) (lf 103916399665309) (lf 16846266603) (lf 10469998620))) (node (node (node (lf 95117487743109) (lf 12885491776) (lf 95117487743109) (lf 95117487743109)) (lf 828759099802173576) (lf 1679555) (lf 1153061709118554334)) (node (node (lf 117108525703317) (lf 125359358771296) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 122610110881991) (lf 3326271)) (node (lf 86322065875085) (lf 101717107974297) (lf 141302345490653) (lf 1105992)) (node (lf 1306066984232058915) (lf 106115691372719) (lf 130307900350637) (lf 15436415016)))) (node (node (node (node (lf 1597587) (lf 17047060524) (lf 1597587) (lf 1597587)) (lf 99517145063587) (lf 11806208975238779502624) (lf 9372026984762365821102)) (node (node (lf 927837191354318982) (lf 15302418532) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 13758931085) (lf 3416479)) (node (lf 100615985488019) (lf 8855301943827497320616) (lf 14967087323) (lf 3490139)) (node (lf 4228112407) (lf 9224227824150620029082) (lf 7315693637) (lf 102264782405656))) (node (node (node (lf 7231862348606289805445) (lf 12483739706) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 565315) (lf 2056371)) (node (node (lf 10134659219) (lf 1015880) (lf 10134659219) (lf 10134659219)) (lf 130304812916909) (lf 132505178579089) (lf 3293463)) (node (lf 119309428007061) (lf 169328347742228) (lf 123709890978005) (lf 3187075)) (node (lf 35736342732825) (lf 35738221977629) (lf 130857387475110) (lf 12215091228))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (lf 3288670245) (lf 1026937276495052932) (lf 208915598770236)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 1531274456545656852) (lf 3260721)) (node (lf 120409073885339) (lf 9002857885867424645268) (lf 140202833862871) (lf 12080021511)) (node (lf 123705863938193) (lf 106115557073053) (lf 16040943787) (lf 12215189544))) (node (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (lf 32438613270563) (lf 1925327) (lf 1153061708313116862)) (node (node (lf 99516339626117) (lf 17047486560) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 999917878962176198) (lf 3440961)) (node (lf 88521223348365) (lf 106115288703145) (lf 123709890896033) (lf 1753095)) (node (lf 15235063971) (lf 140200686117023) (lf 130307497500845) (lf 98967589650476)))) (node (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 106115691389105) (lf 1153054011731837136)) (node (node (lf 10805715085) (lf 1966275) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651596) (lf 8707854109071898083468) (lf 3178761)) (node (lf 7895918115861830975622) (lf 12550840499) (lf 14967070875) (lf 3490145)) (node (lf 10805829783) (lf 1548349) (lf 1099008066820260036) (lf 13892780056))) (node (node (node (lf 319495) (lf 1491016) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 1859779) (lf 1126034062429536434)) (node (node (lf 12013723795) (lf 15033172047) (lf 12013723795) (lf 12013723795)) (lf 8707655931444491223180) (lf 1080978823360118928) (lf 3490073)) (node (lf 7969822190145161576596) (lf 103916265447573) (lf 123709890928797) (lf 3416479)) (node (lf 53330676293657) (lf 68723839311901) (lf 6778593321) (lf 10469572636))) (node (node (node (lf 756683911430455428) (lf 14362820666) (lf 756683911430455428) (lf 756683911430455428)) (lf 92919941079177) (lf 4899512329) (lf 141304358985967)) (node (node (lf 86321931657363) (lf 14228095060) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 121510330671253) (lf 3506485)) (node (lf 1286173) (lf 7010591510958326464662) (lf 8265145767599913156766) (lf 12483354682)) (node (lf 123708011454617) (lf 1564735) (lf 1941613) (lf 13087604776))) (node (node (node (lf 385041) (lf 12885917760) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 1053962173398220994) (lf 141304358772929)) (node (node (lf 6641530511650192507012) (lf 17047519332) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607919) (lf 999917328870719638) (lf 3227973)) (node (lf 121508719730837) (lf 833265998702641304) (lf 9445746397716005191840) (lf 15301640199)) (node (lf 15235113123) (lf 140200551866543) (lf 1067481769849749676) (lf 11543273516))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ba23dc47b0035 0x91c3f0490d848e 0x10ba487c5bd1166 0x25a488c3d703b2) (w 0x11fa489c1d7038e 0xb0248ac6490c96 0x1b5248bc3d1071e 0x22c17986a90e6e)) (q (w 0x246639f86da8dab 0x1a4e00386950d25 0x1a5625c83110c4d 0x94248dc6990db9) (w 0x2476137827103e2 0x1c1a48fc47d0a95 0x1c235868b0e66 0x248e39f87109243))) (q (q (w 0x1a2a37dc69d0df5 0x1aaa345c0070d1a 0x1c04586890e72 0x1a40a581490d1b) (w 0x1bda034c16502c2 0x7dc2c941498e6a 0x9c405386288297 0x12e42c041618622)) (q (w 0x586114816082cb 0x1bd4492c73f0e79 0x1054494c659124f 0x24b649384149257) (w 0xa42495c1bf1255 0x24be16282c103e6 0x1d0234dc69b0e29 0x17cc2d049319236)))) (q (q (q (w 0x17cc11785a09267 0x25c02d891c926b 0x24761be83f7061e 0x24de0e681e1012d) (w 0x24e61e082130665 0xb12106c20d0665 0x3ec1aa493b80e2 0x1aa439b869e927b)) (q (w 0x4aa34fc08b00a6 0x14d432c40498092 0x250634d86de927f 0x1c4c199859b09a1) (w 0x19643a086990dba 0x1b6c39f86ba8d33 0x251626084f69287 0x11fa4a3c69d0dc1))) (q (q (w 0x13e24a4c5410a72 0xca400d494b8982 0x253e2c385b2929b 0x254619180e906a1) (w 0x1c724a9c4c109f5 0x159439ec73d0e7e 0x1c7e390871e92ab 0x6ac08f46f98df2)) (q (w 0x1c124abc36106ca 0x22c23586ab0e72 0x256e0d4815892b3 0x6a4aec5910c7d) (w 0x3124afc8570ebe 0x222c00d4961898a 0x258e1df87f29117 0x204a4b2c9190de9))))) (q (q (q (q (w 0x21f24b3c7fd061e 0x259e4b38301060a 0x25a619180e106a1 0x1b0a368c73f0da1) (w 0x1ada358c6b10e72 0xc841a746918d22 0x1b0e10b834e8d6f 0x9c413781f10475)) (q (w 0x25ae17d80968477 0x9ba363c69d0d8d 0x25a4b6c2fb0486 0x25c6169896f8342) (w 0xd9a4b9c7210e85 0x25a4bac24307de 0xfcc338497787d6 0x8fc193836492f3))) (q (q (w 0x25f62d7867892f7 0x25fe34b86f50835 0x1b6a4c0c64d0739 0x10141b146db92fe) (w 0x260e2c3859e92ff 0x6a4c2c2d9012d 0x20524c3c32d0656 0x1eb21dac3b50772)) (q (w 0x250426a47ad8772 0x262e12180969313 0x9c24c6c3e706c5 0x25a4c7c26f03e2) (w 0xd8a4c8c3f507ee 0xbd404b499387fa 0xe6c0d08984932b 0xfa44bb4985872e)))) (q (q (q (w 0x25de326890a87d3 0xe6a4cbc15708fd 0x85413349998502 0x26760a880969337) (w 0x19ca4a6c3271299 0xf0443f499f8aae 0x193434149a18ffa 0xffc20080969347)) (q (w 0x2286450801a934b 0x269e41b83a90ff1 0x1bd434b871109a9 0x8a41a946978836) (w 0x23d41de880c8e23 0x26ae15881889353 0xe524d6c5590ce5 0xf341cb49af87f2))) (q (q (w 0x1c16382846a9363 0x26724d9c58b0b41 0x9f44d7499d84fa 0x5441fd8396935f) (w 0x26de4d78097136b 0x26e632b85df0581 0x1d044ddc7350e25 0x7440e98876937b)) (q (w 0x183417e8626937f 0x18ac03889b69383 0x16ec47f49c38c62 0x271e0e18096938b) (w 0x7960f2808f03d1 0x185c17082db0729 0x199430b41e98b96 0x1cd43a046198c32)))))) (q (q (q (q (q (w 0x1a1c381846a9393 0x2a416a80968d0f 0xc4c17f80969397 0x273e3198670939b) (w 0x274630582470b65 0x1f2c2c387d10f6e 0x17042dd87b10f92 0x275607984e693a7)) (q (w 0x274e3e689d30f7d 0x25a4ebc2fd012d 0x156433b49d98222 0x189c4e683f713b7) (w 0x44c27c49dd8c16 0x19bc2ab845893bf 0x278630589150b62 0x8ac4f1c44f0b49))) (q (q (w 0x87400d49e58c82 0x2a404b49e78462 0x1ab439886ea93d3 0xd3a4f5c08b07ca) (w 0x10c24f6c3c7063e 0x27be0ed830d06fa 0x27c605c851b02b1 0x27ce24c85d108fd)) (q (w 0x27d619283e7072d 0xd5a4fbc5591399 0xd921a6c34d0c62 0xac2294357822a) (w 0x9b42d085a5092a 0x8324fcc9e50456 0x52435e43a98752 0x27ee39086be8293)))) (q (q (q (w 0xb124fec1a502b9 0x1a3c38449ff80f2 0xe8c209468f88d6 0x280611f83608e13) (w 0x632501c0d909a9 0x6c40c44a0580f2 0x1440964a07828e 0x4541b14a098372)) (q (w 0x283622184d69417 0x49a4fec0bd13f9 0x6dc20a4a0f837e 0x1c1e383846a9423) (w 0x2822509c11906c9 0x8bc1aa4a0981a6 0x8a41bb834e942b 0x28661238360942f))) (q (q (w 0x1aa250dc2cf051d 0x2876045870f0e6e 0x122c2704a1f8962 0x288631a862b0b0a) (w 0xd42511c0b902b9 0x3d41a84a2581f6 0x1aae355808a944f 0x1af234ec69d0d81)) (q (w 0x25cc35f46bd8e6a 0x1b061e9834e8d7f 0x25ce18382f7012d 0xfae1f581510725) (w 0x134a514c23f12ad 0x28ae32d89bd937a 0xcd2516c52d11ed 0x190c50b4a2f875a))))) (q (q (q (q (w 0x28c629684d2942f 0x6a519c3cf069d 0x28de0758a3581be 0x138e271862f09d5) (w 0xd32275c0d90259 0xf7c1b44a3987aa 0x28f61d686589477 0x25ba51fc64f13e9)) (q (w 0x25be1b2836305ba 0xcd2520c3a10669 0xe724a1c12d1286 0x52420d4a43851a) (w 0xf341aa4a458256 0x3644a14a47863e 0x1c36386846a9493 0x292e44083b91215))) (q (q (w 0x1962526c3770699 0x13042864a4f8a62 0x134a528c4e909c6 0x295619a8a539282) (w 0x18fa4bac37112e9 0x182c2d84a578b1e 0x1bfe39986fe94b3 0x296e03881cf0319)) (q (w 0x9ba52ec3ad0671 0x73c02d813b06ba 0x101420180970622 0x2986140820094bf) (w 0x298e10a82810575 0x1962532c5d70519 0xcd4533c6dd1392 0x149c06c8a5294d3)))) (q (q (q (w 0x29ae1e080d9066a 0x2962536c75f012d 0x45422c4a6f8b0e 0x91c2c383670b6a) (w 0x19cc28b855e94e3 0xd9c31b81150222 0x5fc09d4a7386c2 0x10b4192826307ba)) (q (w 0x4440e483630862 0x27bc5398243012e 0x151a539c37d07e6 0x12f22a3c54d08e2) (w 0x25c3068625091a 0x29d63a086588a9b 0x8361e08a670419 0x6a533ca670665))) (q (q (w 0x9c44c7810f0456 0x29de186805b0276 0x29e612286130b65 0x17f453dc47d0a89) (w 0xa409d4a7d8932 0xd9c022894d01d6 0x11bc23c854494ff 0x2a0e2f288fa9503)) (q (w 0x2a1629383c114cd 0x168a543c21311f5 0x9a22d4c5a90c5a 0x29c430a82d505be) (w 0x145c33c87f10f12 0x151423e84750c96 0xdcc1f985a90926 0x2a141018a87109e))))))) (q (q (q (q (q (q (w 0x29f45408527041a 0x29ac3d584cf0526 0x84c53342df90fa 0x2a161e0887914fb) (w 0x212a543c3c114f9 0x1fb43c088c314e6 0x8341498331150e 0x1e9a539c67d0a4e)) (q (w 0xf045428a7314fa 0x29ce16f852714d6 0x151448a85170ce9 0x15341fa860d0be2) (w 0x1d243cf830f012e 0x7540e281d10f22 0x153633e8a810a8e 0x19d621883710f29))) (q (q (w 0xc3c33a83f30f29 0x189a33ac67d0f22 0x296253ec4ad094e 0x247453b858708b2) (w 0xfdc1f983f5012e 0xc3c53e837d0862 0x10409d491d8cfa 0x5fc48e8a778086)) (q (w 0x19f41be830f0866 0x29f61f987d6923b 0x10c4542c3730fad 0x2a161068a84950f) (w 0x4fc0d7855d0a11 0x5d40bf87d70222 0x2a1c4e68a85085a 0x24743f2875114fa)))) (q (q (q (w 0x151c33e854d0cea 0x133c5408527041a 0x2534075813a8a9b 0x4441b3836304c6) (w 0xc4417e8097080a 0x29c443d467586ea 0x29c61ba876310e2 0x37c02d898f0035)) (q (w 0x101452f809701d6 0x1d8c4388a710806 0x271c33a498f86ea 0x21c44c7831105fa) (w 0x1e643ed88390ec6 0x2a0416f8a730a9a 0x149c2678547041a 0x16ec43742df94d6))) (q (q (w 0x1536239891e85fb 0xf7404b817f14ed 0x10cc1f683f507ee 0x19ca33ac37d0862) (w 0x1e6c3a489151322 0x15dc259856d0cea 0x19ec19884a70972 0x15041ee491f861e)) (q (w 0x2ba4c7c64d122a 0x24742ff49c780b6 0x12b423b88890c4a 0x15040c089c70cea) (w 0x10c421983ed07ba 0x247c3ca81df06fa 0xcc433d8839061e 0x11de16f8a6b0526))))) (q (q (q (q (w 0x6044e388cb0ce9 0x10c421983ed07ba 0x19d619881df06fa 0x25c02180410285) (w 0x22262c184ab0ab2 0x24761ee864d0ce5 0x183c48fc89f08fd 0x150429c89010cee)) (q (w 0xcc44c8842d123a 0x15ac3c488cb0526 0x19d418682fb1112 0xa4c43e81df06fa) (w 0x29ac3d5847705be 0x129c25f467588ee 0x5fc1ee44bf891a 0x27bc219814507da))) (q (q (w 0xdf425f830d00b6 0xa4c19885730aee 0x29ac33a87ab10fa 0x21f225fc47705be) (w 0x11dc25f85738cfe 0x19ec2b9447785be 0x100c2028096897f 0x13e431e83648ae7)) (q (w 0x155c08a82470aef 0xdd443a887b0a0a 0xd8412386148ceb 0x19cc25686370baa) (w 0x15ac444491d8cee 0xc3c17d891d0ada 0x77c1f989ef0862 0x25aa33ac3750cea)))) (q (q (q (w 0x1564218891d861a 0x24dc216496b8ae2 0xd842a0824307ba 0x19cc31b864d122a) (w 0x1e7c1f9837112d6 0x19d43cd87990e92 0xa4c1988477097e 0x1e8a23bc2df14d6)) (q (w 0x167c3d344bf8aae 0x1cd43a0865b0bca 0x124c24c83a90dba 0x18ac32689150f2e) (w 0xfcc25f86730c66 0x1e643c8879f0cfe 0x29ac1e085270f36 0xa3225fc47705be))) (q (q (w 0x414192839d001a 0x2dc1ee854d13e2 0x2940a2814302fe 0x15ac2ac82d51112) (w 0x10c433986710ada 0xdcc33f81df085a 0x273444f410587e6 0xa4c198898f0ed6)) (q (w 0x12b425586768287 0x18dc1b181110286 0xfcc218842d020a 0xcc433f81df06e6) (w 0x21e2082c293099e 0x1d0432d85e50b3e 0x12641d486dd0e6a 0x193448a88550926)))))) (q (q (q (q (q (w 0xf0429386330c56 0x11dc3ed887110da 0x19cc2ab88748287 0xb7c25f81050286) (w 0x187c305887a8287 0x196c2ef887d0972 0xea436e87350e82 0x50c1fe857310aa)) (q (w 0x1d8c43883c10a4e 0xb7c25f81050fb6 0x19ec43e414388ee 0xb7c25f81050286) (w 0x1dba0a1c839020b 0xea63a882d58b82 0xea44e6899113b5 0xf7633f86270626))) (q (q (w 0x1f9425fc5c11151 0x264433b43dd87ba 0x129c25c856d0752 0x1fba1eec67f07ba) (w 0x182c2a6c8b30b82 0x25243d843dd87ba 0x2734312456b8fbe 0x19d633f856d0ab2)) (q (w 0x12a44ee84b313c1 0x16cc52c80450876 0x1e5e305867f0b0e 0x1e7e02280470b6d) (w 0xb7c0a1847707b9 0x25a082c105109e 0xd920a1c3f107de 0xf2c1f542df929a)))) (q (q (q (w 0xfae082890887bb 0x77e0e881df0a8d 0xb7a23bc10d0275 0x91c486811500b2) (w 0x1e3c452890511da 0xd84088898a85bf 0xc3c16f47a386c6 0x214c2e083730fea)) (q (w 0x169216fc7af1172 0x18c44a68a7f0056 0xb7c440488986c6 0x4160828a6b07d6) (w 0xb7e11285870b45 0x1d40b989870735 0x168e327847e87d7 0x264404b82f7085d))) (q (q (w 0x181c2f686249153 0x262e305862692d7 0x215e42b89490f71 0xf244c7c3ed085d) (w 0x126c038854a93bb 0x17d431249ef815e 0x11b423a854493e3 0x146428d839694bf)) (q (w 0x60c03a898694d7 0xb02538c51b14d6 0x126c0c18a73933a 0x2a042a38a710a8a) (w 0x272451e4a7794be 0x29fe24c85449393 0x2a042a38a7114ee 0xb142ef865494e3))))) (q (q (q (q (w 0xe6431b839294ef 0x71404b827d0733 0xf5c52f8a7102da 0x273c52c4a718a8e) (w 0x177c16249cf8c16 0x2a1e1bf8428950b 0x60a356c7310d59 0xe6414082a9146e)) (q (w 0x152a51bc09702a2 0x28ba236c46d08ea 0x1bf437089d301b6 0x26b223aca3d0e8a) (w 0x29a24d6c67f0c9a 0x2a2e1e18a8981b6 0x40a546c60f0ce1 0x25240c18017001e))) (q (q (w 0x5441cc82850552 0xf5c0ec809707d2 0x279a547c30705ee 0x2a460c182c502a6) (w 0x60a36bc7310dad 0x9c448b8223146a 0x16c4e38a630c3a 0xfb41f4868300e2)) (q (w 0xf5c18084290866 0x17043eb473186fa 0x297c54081df0e62 0x1cc63ae84cf0a8e) (w 0x245e33e860b0c41 0x1f5c2ef884f12ce 0x1c843a185c10caa 0x17cc42749678e2a)))) (q (q (q (w 0x299c1018a358b52 0x212c3988837075a 0x36422084430f2a 0x149c4b38a3109a2) (w 0x20fc4298839020a 0x29c2398c84d1092 0x19c24b3c1d502f2 0xe641cb832b14ca)) (q (w 0xbfc33e89cd02a2 0x2a4e32683ed0796 0x1cc608287310ff1 0x193c16083d107d5) (w 0x22a21f5c949050a 0xfb433f83c9135a 0xc1c1f48a36935b 0x17b44274a3785ee))) (q (q (w 0x20f44a4875d07d6 0xf2451b4a959086 0x210c3ae883d152a 0x2a2c3db4a378792) (w 0x133c0ef8527146e 0x213c2c689e0946f 0x20f4429884d0cfe 0x15044a488430eba)) (q (w 0x212a4f0c843107a 0x80c2cd8441146a 0x1edc06d833909ae 0x1cd4370871313c2) (w 0x28f43a287410dfa 0x20e451b8837075a 0x29a206dc7310a4e 0x2a5219cc0d9075a)))))))) (q (q (q (q (q (q (q (w 0xeb43db8837151e 0x364534839f0786 0x20e43ae88430f2a 0x149c267833101b6) (w 0x12e44b540db8e62 0xf0c1d687b88b37 0xf2c549898e8e63 0xc4c25c862492d7)) (q (w 0x19d433b8991131f 0x41406d87f88ceb 0x278601489ee81b7 0x1514162801b091a) (w 0xa044f9816d02a6 0xe5c535830b00e2 0x19341fe89b7072a 0x297c540832507a2))) (q (q (w 0x28d62f985a893df 0x1a6426888790882 0x1c4c1d68a670406 0x1a6651e87410e6a) (w 0x36c29389ef10aa 0x220443e8763099e 0x27864f082c48e27 0xcda4f7c2810035)) (q (w 0x278411c4a3794a6 0x12345408a711522 0x126416089ff03e6 0x259c1eb85450936) (w 0x27840638a3693c3 0x80c4b3842906e2 0x1264293833113fe 0xf9c1928a6b0a8a)))) (q (q (q (w 0x23ea4b3c4cf07ae 0x31c2d38a370422 0x18cc3158183054a 0x26dc0e2815107ba) (w 0xbdc18387f1012e 0x149c4b383090602 0x126c24c849314be 0xf9c1928a6b0a8a)) (q (w 0x28da1eec4cf07ae 0x1d24101896781b2 0xd7c184837313fe 0xf7402180450f12) (w 0xf9c53585450932 0xf5c29384cf064a 0xaec28d89f287bb 0x31c1018183058a))) (q (q (w 0x21ac1d68a6914ce 0xfcc0a181d500e2 0x133c52f8a810a4e 0x36453449e187ae) (w 0x21ac19c87ae94a7 0xce619c87aa94e3 0x29c433e8a8f90ce 0x2a46217842906e6)) (q (w 0x2a4e24684990c49 0x19f43068671122a 0x7145388097151e 0x149c54881df03aa) (w 0x27842678a5f1502 0x36c38983dd07ae 0x2a4630585b693c3 0x11c3c4878f0f0a))))) (q (q (q (q (w 0x161c4444a95808a 0x844480813b11f6 0x299c1b98111018e 0xeb40e28a8f14d2) (w 0x219c3f880970286 0xc2418082f7060e 0x149c1ee8a9513c2 0x133c52f8a8101b6)) (q (w 0x8443d343dd8e26 0x166c2b947138f22 0x1d8c440859b8cf6 0x21f4438886d1292) (w 0x1892444c3dd01b6 0x4440d7856f0ada 0x5cc13f85d7012e 0xb1415e81d300e2))) (q (q (w 0xccc06c82030f32 0xfac42a83ad145e 0x21b44a485ed0ec6 0x181c33841d390e2) (w 0x272436e427f922a 0xfac0e98855122b 0x25242f687630a4e 0x19c20e9c87110da)) (q (w 0x176c44083eb8cf6 0xccc10182bf0bae 0x28f43a286fd0dc2 0xe7c1e8818110aa) (w 0x36c29385ed03a6 0xf74438886d1292 0xa141ca41819112 0xafe19281d38c9e)))) (q (q (q (w 0x74e19283d103a5 0x9fa0c0c18110f9 0x220213fc8810cf6 0x21c406d88898ae6) (w 0xc2c43e49c98ec6 0x21f20c0c1811392 0x25240c0854104fe 0x6061ee887110da)) (q (w 0x10cc13fc6811211 0xb024e4c3f306e2 0x1c425c86250bae 0x215c0a186810bda) (w 0x57c42d875f10ce 0xaf23afc3e707ae 0x36410187130be6 0xe1c517833304e6))) (q (q (w 0x1d1c37e86e30dc2 0x28f41d6873b0e8a 0x149c340843306e6 0x7641eb89c907be) (w 0x1b861f989090ebe 0x227c43382bf1291 0xdcc46583390e27 0x1b8448884290d02)) (q (w 0x1b861eb81d90a4e 0x50a3afc85b14d9 0x215e1f9878f1196 0x4440d78171027d) (w 0x10c022835e835f 0x1d7e3af8097064a 0xc2418388570e25 0xc2446583d70dc2)))))) (q (q (q (q (q (w 0x6bc04b47138dc2 0x19fc2ba856f0f1e 0xce40ec8373085a 0x215c38988cb0a4e) (w 0x1b8418482f7060e 0x36c1ee818107ae 0x6be1fe88808303 0x1eec19cc5271515)) (q (w 0x26f432c43dd8302 0xf9c23a886a8aeb 0xd82370c52707e6 0x1141b447138c6e) (w 0x2a2c3e849c98086 0x24dc217867f13c3 0x126c160827d1392 0xc94535854b0932))) (q (q (w 0x11b42a385270792 0x1ee22a5c6e1099e 0x1b8639884751512 0xb022a5c5270a96) (w 0x19ca24dc4990936 0x49a398c5190a2e 0xc941b14a5f8d76 0x27244d689e094cf)) (q (w 0x149c1848857064a 0x151c236854b060e 0x46c1b149ad899e 0x734212875e93c3) (w 0x215c2368385135a 0x151c18482f7060e 0xf74370854b099e 0x60606d85270302)))) (q (q (q (w 0xd7a0e6c3f3102d 0x4ec02c8263129a 0xc3417d80970222 0x1704401426386e6) (w 0xf764e6881286bf 0x98c1afc35f0fa5 0x1d5440384cf03be 0x10c4216817f1002)) (q (w 0x73426781df06e6 0x149c1cf8a6882ff 0x151424985a683bf 0x29ac319862b13e6) (w 0x203c19289f50732 0xeb410182110ff6 0x5b43e98a6912ce 0x10ac217837103b2))) (q (q (w 0x77c4038801099e 0x7340bf879301b2 0x12642d442638a4e 0x80c26785450926) (w 0x1e4c4b38211101e 0x5441ee44258a4e 0x29ac2128949147e 0x29a41d687fb064a)) (q (w 0x77c40387551002 0x7340bf879301b2 0x1d7a1eec2630a4e 0xc3417d842d038a) (w 0xf741d687d306e2 0x3640ef826314d2 0x734403817f0f26 0x19f440b417f8a4e))))) (q (q (q (q (w 0x1eca0bfc17f1026 0x6043fe817f0672 0xaea06dc10501b6 0x4161e88189071e) (w 0x13420bfc2830401 0x132c06241818882 0x11fc0a880df0216 0xa144c380970036)) (q (w 0x27fc03a827d0502 0x42e1e882c5057a 0x42a0efc64f0729 0x42e1e882c500e2) (w 0x11fc0ab89ab0731 0x98e1e885f50bda 0xf440c4899d0575 0xe540ab85a28507))) (q (q (w 0xac419cc9870732 0x3ac4f742b180ea 0x1c452d82c101be 0x29cc0c443dd87a2) (w 0xab419c442587a2 0xf74212807900ea 0xe52085c3d10216 0x98c08544258502)) (q (w 0xc2c17c80968217 0xce2236c87d04c7 0xf4403c82a900ea 0x54c32883968553) (w 0x1d400d847f130e 0x27fc1628281050a 0x2ba19cc3d1057a 0x40c23f8027091e)))) (q (q (q (w 0xaec0ab81530ba2 0xf44141818d0312 0xf4403c82b08507 0x6240a8846c8563) (w 0x21f417c89128a97 0x17b44cb42f990ee 0x1c41ee81890bea 0x42c1fc83fb012e)) (q (w 0x14d4544410b87a2 0x168e3dd83dd8786 0x21c443680db0216 0x42e43e88390ec6) (w 0x73c4db864d1101 0xc943b1887107a2 0x42e08588390b46 0x1a66296869910f9))) (q (q (w 0x155433689f108fd 0x10242cd867b02ca 0x166e048808f0972 0x21c443680db1112) (w 0x1a6443b88390ec6 0x1b8643e810b10aa 0x18d442bc97d06d1 0x155c27c84fd0c7a)) (q (w 0x21d443d81150a0a 0x1ca42f449499102 0x1c0e23587030e6e 0x21dc41c86e11291) (w 0x1b8608588550d32 0x26fc3dd853508e9 0x215437084758d32 0x166c2b9410b8216))))))) (q (q (q (q (q (q (w 0xc40a981028b37 0x414370c18d0312 0xf4404b810580e2 0x21f2394c3f907f6) (w 0x1a6443b88810b36 0x133c198872910aa 0x1d8c438886d01b6 0x29a22cdc10b1072)) (q (w 0x1ca606c83c30a6a 0xa0e19c82b10505 0xab423f81570725 0x74c14186e100f2) (w 0xd8a156c32507a2 0xe0c31886e18232 0xb7c2c3859f13ce 0x11042cb88790b52))) (q (q (w 0x1c5432b8a030bbe 0x1c8443a887b0e82 0x28bc36e86df0e6a 0x166c1568855075a) (w 0x133c19887290f76 0x1d8c438886d01b6 0x42c3cc80d91072 0x6be0d788388b37)) (q (w 0x1a6443b81d71111 0x1d8c43881af10aa 0x1ca43dd859b1072 0x26da0d7c10b0f32) (w 0x6c24a80370146 0x55c0a9816708fe 0xa04440864d072e 0x80c19c82b10576)))) (q (q (q (w 0x1d8c438886d12ce 0x74c1e883250b36 0x1e6439487bb035e 0x21f2158c8390216) (w 0x11fc0b482c10bea 0x26dc13e86510726 0x14b443b81d71226 0xc941e881d30562)) (q (w 0x20e43b1887110da 0x1e6439487bb0b36 0x16ca0b4c1af0216 0x184c33c82b18c66) (w 0x21d443d85570496 0x1a6443b89131102 0x1eec0d7816910aa 0x20e43b188710e52))) (q (q (w 0x42e2cd810b0f32 0x21c4440840508d9 0x5a608588390ec6 0x5a408582a90a95) (w 0xf4443688710ec6 0xe0c1b041af81b6 0xc9404b82f505a2 0x62405c818c8553)) (q (w 0x16a415a82b313ce 0x177c220859710f2 0x1d0438a865709aa 0x1b7436f87350e42) (w 0x25243cc80d9066a 0x21b406d869910ee 0x5a408588390ec6 0x168c0d78855075a))))) (q (q (q (q (w 0xd84098836882d3 0x25c19283f905a2 0x21c423a81c310aa 0x5a405488390ec6) (w 0x2a44b841318216 0xda41308382835f 0xc94154819f12de 0xbe2154c1af0152)) (q (w 0x4c415488550d32 0x20e43b188710662 0x42e2d181690216 0x214a098c52d146d) (w 0x19fc25d416987da 0xdf44e384330c3a 0x218c2f988668553 0x29f45348211075a))) (q (q (w 0x1b8a159c52d0262 0x4dc2bf42b58e8e 0xacc424867f0866 0x11f428f892f0552) (w 0x31c06f815d08e2 0x1c452d840d0312 0x5a41eb8091011e 0x5a62e08858826f)) (q (w 0x264442942a98fb2 0x42c06d81370567 0xbe61018130826f 0x213a19cc54f0cf1) (w 0x4dc21788530cfa 0x23ea09bc10b07ae 0x10363f883938b7a 0x29a2236c681109d)))) (q (q (q (w 0x271c15483ad145a 0xfcc21986830c3a 0x57423e892f018e 0x6241f88a5b01be) (w 0x1c41f783e701b6 0xf5c1b984290286 0x2412154c10b026e 0x162c15d81f90b66)) (q (w 0xaa434085f913ce 0x11e4497801b0c32 0x3ac0ae847108fa 0x1c452d818901be) (w 0xf9c1f783f10286 0xdcc219842907e6 0x42c1eb80db026e 0x10a41f988d2826f))) (q (q (w 0xf5c09b884306e6 0x177c15e41378216 0xf5c08283e88553 0xa0c06c82f8820b) (w 0xcc441e87951092 0x133c1988105099e 0xbe602b82668507 0x295223ac2910575)) (q (w 0x36425dc52d075a 0x1e5442488370a97 0x4dc08580db0506 0x414236842e8507) (w 0xf5c06d84cf0662 0x41614181370216 0x622003c689000d 0x26441c48071028e)))))) (q (q (q (q (q (w 0x1d1c21786e307be 0x28bc42986d90cfe 0x1e5441b80d9075a 0xf5c06d8283020a) (w 0x41642181370216 0x1c44db864d1149 0x5c0078103031a 0xcc41f382ad064a)) (q (w 0x42c1eb80db099e 0x29c2141c105026e 0x14b447942ad945a 0xeb43d580d914aa) (w 0xfcc217867d10ce 0x4dc08583d7055a 0x288a156c283020a 0x5940c4818d0a3e))) (q (q (w 0x10bc1f8814300e2 0x11d2236c3d70d02 0x574006803108fa 0x6240c680b90206) (w 0xfbc1f8814300e2 0x11b448443ef87ae 0xfbc156842f0cfe 0x133c06d81370506)) (q (w 0x41408583d70662 0xa0e3268678826f 0x19e446386330b61 0x12ac25488d307e6) (w 0x42c0828137095a 0x42e33e89dc820b 0x274a09bc6ad0115 0x15fa082c3dd020a)))) (q (q (q (w 0xfbe33f82ad8aae 0xfc61f9867d0861 0x182236c2db14c9 0x10ec22d40618082) (w 0x116621d845888b7 0x164a23ac4ab0abd 0x10fc0a544ab887e 0x157e25686168297)) (q (w 0x115222bc43908ad 0x10e422844558872 0x133621e84cc88a3 0x932128c04504a1) (w 0x12b430a424d808a 0x93e022824e8b27 0x472090c0430241 0x10c08f411d8086))) (q (q (w 0x129e25384bc823f 0x172031c04100c5 0x10402f405d8082 0x114e21c845280bf) (w 0x272a25ec64512a1 0xff4141459b895a 0x168e32189348507 0x14a084c03d0211)) (q (w 0x128c2a840538076 0x111e21b84468aa3 0x8f2258c4a10961 0x16ec487403f807e) (w 0x12962528602847b 0x26ba2fcc37112d9 0x1f942b54603864a 0x42e184810a8ad7))))) (q (q (q (q (w 0x1a7a30ac53d1441 0x12b40f446178076 0x18661e889c283d3 0x27e230ec325136d) (w 0xdd43d14683801e 0x42e085896a8d13 0x22a034c3af00d1 0x1abc05a408b8d52)) (q (w 0x1a6636581ee816b 0x11aa0f7c6c903dd 0x1c5c28a446b8e16 0x172639385c88a2b) (w 0x17220f7c74703dd 0x1c8428a45c98e8e 0x2d639f80b48a2b 0x1b4a34cc7350d31))) (q (q (w 0x1cdc045469f8dfa 0x1a9639c86a48117 0x1c12003c739000d 0x1ccc35946a98e72) (w 0x1abe39987228d5b 0x1a9a235c71b08d5 0x1bc436246a78de2 0x1b1637886ce8d67)) (q (w 0x6a364c6f10ddd 0x10e400d443f887e 0x11be237801a8873 0x6a21ec43d0035) (w 0x10ec00d4435886a 0x11e623c801a8877 0x6a365c7670035 0x221400d46cf910e)))) (q (q (q (w 0x1b76400801a8da7 0x6a371c7df0035 0x225c00d46ef914a 0x1bf63de801a8de3) (w 0x6a382c89b0035 0x207c00d470b911e 0x1c5e436801a8e2b 0x6a38dc83d0035)) (q (w 0x224c00d47218f36 0x6e44f801a8e47 0x11fa00bc01708fd 0x6423f400f801e) (w 0x11fe3b5847e8033 0x116222dc4a908b5 0x1da421a44598952 0x10ee023843a886b))) (q (q (w 0x1b3a365c0390d95 0x1dcc23f46cf8ee2 0x1b4e3b786d288ff 0x1b8a36ec7550db9) (w 0x1e3c37746e38ea2 0x1bc63c086f08ddf 0x1c1237ec74d0df9 0x1de438547058f0a)) (q (w 0x1c9e3ba888a8e17 0x1c5a38ac7590e29 0x1d7438d47178ec6 0x1c863a487208e37) (w 0x1c8a394c78b1141 0x1e2400d47238efa 0x18761e8861c8037 0x8e2085c67d0215))))))))) (q (q (q (q (q (q (q (q (w 0x17b42f98019001e 0x13a211cc2c10576 0x5c39347338872 0x18ac31a84e68e6b) (w 0x1ce6195839a8e6f 0xfa404b81510731 0x1d1e32085a68e7f 0xf2417b83070e7d)) (q (w 0xc1e02b80ae85ef 0xc941fe864d0729 0x5441fd83988e93 0x241412486ee87f7) (w 0x126424a84e88e9b 0xb0424b84e88ec7 0x11e23b3c7630936 0x26023b4c32d0656))) (q (q (w 0x18fa3b5c32507fa 0x14923b7c6410b12 0x77c00c47718ca2 0x44453347738502) (w 0xf241b9842912e6 0x1b3c34643c987ce 0x16342ee4435886a 0xf4449d46cf8c1e)) (q (w 0x12e433d85848eeb 0x18ac31a84e48efb 0xf4403882ba8f13 0x1e8e4a588468f37) (w 0x1ef647785bd0fd5 0x16942d0849508a5 0x1cd600c87348fbf 0x200600c801712bd)))) (q (q (q (w 0x572384c2eb0e11 0x207e0c6818901ca 0x20f619180e506a1 0xd3a436c0f70319) (w 0xcd2442c3210436 0x3c38b488781b2 0x1c52444c019002e 0x222e00c8017001e)) (q (w 0x19e17680670545 0x18fa176c00f1001 0xb74127480183ee 0x34c29784d2911f) (w 0x3c00b871a9127 0x1f1a44bc8430032 0x4a244dc1bf036e 0x2094445489f820e))) (q (q (w 0x1aec4918a0c904b 0x222e069852f1412 0x1b6e52083a10db5 0x2222450c9650825) (w 0x3c39a487190e2 0x25404783188e6b 0x6400b86e29113 0x8b41a648a5801e)) (q (w 0x22963f288a4921f 0x104a36dc25b0db5 0x1052174c2e907c2 0x1352497c1b307c6) (w 0x120c26a4935886e 0x128c2b3448389a6 0x10fc31f45678942 0x1bfc223493b887a))))) (q (q (q (q (w 0xd3418e83809293 0xdac1a8494b86aa 0xec095494d863a 0x27fc00c4951807a) (w 0x6ec20a49658436 0x6f40964967874a 0x3dc4af496b809a 0xdac1a7495f81ca)) (q (w 0x232c48f496d863a 0x247e25985809197 0x105239ac8bb0e69 0x5c39448bb837e) (w 0x233e4678019001e 0x19da4b8c5c1116d 0x25f62ab81650ae6 0x10b24c0c5570b01))) (q (q (w 0x18fa4c3c3f306d6 0xfcc4cf4997898e 0x26ae4b887f2933b 0x20143a987ff12b1) (w 0x10de21b84d08fff 0x158a4d6c3230e35 0x1c8a250c4a10946 0x26be3e380e501ee)) (q (w 0x23fa4dbc3f306c5 0x26fe47d88ef0cf6 0x270e3e383d91019 0x271e3e683d91025) (w 0x272e17881bd0835 0x2776321822f1295 0x20761d383ad1039 0x1a4f3c60f0cf1)))) (q (q (q (w 0x8bc3604207840e 0x9242d946c18c86 0x6fc20d49ef8b1e 0x27ce305897c93e3) (w 0x27e630386490cdd 0x24fa0c7c18f0711 0x3943934a098766 0x63c20a4a0d81ee)) (q (w 0x6642b2418f87c6 0xe041a641918322 0x28861d3886e8333 0x28d42d285871201) (w 0x277406384d50882 0x12c2511c643045e 0x14b42b484d10902 0x19ec4be4a2d837e))) (q (q (w 0x1c3c51687bd146f 0xba4497860b0116 0x23fc472884b1396 0x230c3c0877f11f2) (w 0x288c43c88c111f6 0x1d0c37d89bb0e3e 0x170451087450e82 0x161c2d14a238b7a)) (q (w 0x1f2c07287049483 0x161c2c5803314cb 0x8bc4ee85a3146a 0x288c50488b51162) (w 0x22ba4eec5bd0b82 0x14b445c8a238cf6 0x28b44a88a1c94cf 0x28764e5892f037e)))))) (q (q (q (q (q (w 0x288c516c4a110de 0x1d1434e86fb0b82 0x1d043a1871f1376 0x24bc3464a6b8cae) (w 0x220446882771396 0xb3453588170f1a 0x61c0a3838b0712 0x34c06680d713a6)) (q (w 0x299c21b8a2b018e 0x1d0415a86fb1376 0x288432b873b0e8a 0x288c45a4a2b8b82) (w 0x9dc3b086929447 0x171c16685e9143a 0x1bfc1c583890e56 0x61c22381470e02))) (q (q (w 0x31c06680d7090a 0x224c51884d113a6 0x26ec38f84370942 0x1d0c15a86fb0d3a) (w 0x196439d87450e82 0x299c45a44378a5a 0x167a242c9ab0b82 0x24144dd85870302)) (q (w 0x190c24286590e82 0x177c21b8a23137e 0x170451088b51456 0x6064d589dd0b7a) (w 0x23fc47289f31095 0x230c3c088f90f7a 0x202c4f987f8886f 0x1d54403880d1022)))) (q (q (q (w 0x19413c829e890b 0x22f43bb881f12b2 0x22bc2ab8559111a 0x182c33886770c96) (w 0xbac38483df0a9a 0x24bc17485c1090a 0x274c45c886f1396 0x195c3a286fb0d3e)) (q (w 0xc5214fc5c11442 0x187c31084b905a2 0xc562c3860b0b66 0x10dc45c88af0a9a) (w 0x14ac299829f0bbe 0x170445a85350a5a 0x1704516429f8b7a 0x1c7c3a2869d0df6))) (q (q (w 0xe241c582cd0e86 0x34c4e98187028e 0x1d044dd84d3018e 0x17a632c873b056a) (w 0x239a380c2eb10dd 0x167c18a8633133e 0x80c38082a30bbe 0x121432188af1296)) (q (w 0x1a7c45a85e9086e 0x19426884410e8a 0x51c1c483df031a 0x31c06989d3030e) (w 0xad43a089bb09a6 0x170451086590e76 0x60414f88b90b7a 0x1e744d585c113ba))))) (q (q (q (q (w 0x31c4a640658b82 0xa7e33e88fe8303 0xa7c2d185871209 0xec440b429f8cfa) (w 0x214c0c08a308547 0xa8c32c87411376 0x23dc29688ff0c86 0x22d433e8681053e)) (q (w 0x20fa0c0c5bd0b82 0x17040c088b9130e 0x170445589ab00ca 0x1bec1748a1c80cb) (w 0x1d044dd87450d3a 0x19643a1871f0942 0x274c1ea886f0a5a 0x19643a089bb1126))) (q (q (w 0x10da0c0c39f0a5a 0x22d40c0829f937e 0x22b2151c5bd0b82 0x29643cf84a912fa) (w 0x22bc2a685870c16 0x170418aca23107e 0x60445a82a31172 0x1964d585c100ca)) (q (w 0x34c29a89bd1411 0x1e72151c9d30303 0x170445585c100ca 0xc5618a88b880cb) (w 0xa7a21bc54b1041 0x170445a8437062a 0x22ac2e0879d0b7a 0x1962e089ab00ca)))) (q (q (q (w 0xa7e26583230c7d 0x1962e0806510b1 0x260218ac52d1255 0x3941aa44378cfe) (w 0x3dc38d448587b2 0x2992265c7b70943 0x1c322f4c7cb01ee 0xe242e3814d0d66)) (q (w 0x162c2d146b3870e 0x1c2627786768e03 0xcca395c22f1469 0xf5c21747559262) (w 0x155c4a243d78612 0xc9c19484388ec3 0xc741b783648f03 0xd8c12589d88f3f))) (q (q (w 0x201e1b9814306c2 0x230e39b84930f11 0x24ae29b85550afd 0x16124bec1fb0499) (w 0x4722c2c53d0966 0x222c47e4981833e 0x261e4c483369117 0xd3a4c4c3251319)) (q (w 0x2636110831f079a 0xa324dec31113ad 0x54c1cb49d783f2 0xcac21249d9865a) (w 0x27764ec8729084b 0x7e00f8021130d 0x248c19b80251405 0x7c09686bb1232))))))) (q (q (q (q (q (q (w 0xb5c4eb401f81aa 0xcde0df8a48804b 0x261e1dc83a71035 0x16d24ebc2291499) (w 0xdb451449f38b0e 0xc342194a098642 0xd42294a1d83aa 0x139c01581409443)) (q (w 0x163431f40f381e6 0x28ae26084e09447 0xda2510ca210b3d 0x104a516c3270492) (w 0xc41364a49877a 0x255432c4a65804e 0x1224294870692ab 0x1a533c6590cae))) (q (q (w 0x932535c0cd01ae 0x14b42b24a6d85ba 0x1692538c1bf0acb 0x248c5184a738406) (w 0x2a062f1865694fb 0x2a262ab867b0cdd 0x27fa545c1c5012d 0x17043ec4a8f860a)) (q (w 0x2a5e2d98859048e 0x161c43185bb10b1 0x21ac433860b152e 0x16ca54cc865106e) (w 0x9a254dc6050b1a 0x2a2a54ec30f06ee 0x41c51d4a8b83aa 0x67c0a04a3b882a)))) (q (q (q (w 0x246419a4a9f828a 0x3445344aa18dea 0x254a068c5310786 0x195a551c1150a06) (w 0x183431045e18bc2 0x2a96184842f1516 0x2a9e32283d91279 0xd541a983d30701)) (q (w 0x10bc4fb86769553 0x17ac303898f1322 0x11fc197893a931f 0x3fa197c017001e) (w 0xcba07fc017001e 0x141408e432f8032 0x1c2c2ab84ff09ee 0x5c00c843d0876))) (q (q (w 0x87c35b49f788fe 0x192c4cb46b78c86 0xb6416e8200932f 0x6760ce89e89557) (w 0x26c24f4c9190665 0xff41ed49b1863e 0x86421d85b4955b 0x284a557c5870456)) (q (w 0xedc43f4a138652 0x14c44aa43b78786 0x9a4052826c9563 0x2ad6193843a9567) (w 0xd9255bc52d0cb1 0x19ca55cc3270492 0x47a55dc5550c96 0x1dc0c24abd834a))))) (q (q (q (q (w 0xb24346407781d6 0x704208838703da 0x7b61ec834c8383 0x19c2164c3230e2d) (w 0x9ba208c3f50c1a 0x10e2020c041008a 0x1a3627284e101d2 0x2afe1e58a8b0851)) (q (w 0x1f22560c3d51299 0x19e2561c6f101ca 0xc843614ac588da 0x85c11386ee8d87) (w 0x2b261158270958f 0x1cfc0d28a3f0519 0x2afc180830d012e 0xd8c1b08243047e))) (q (q (w 0xf2e19283e70796 0xd9239fc0bd1579 0x18e42744a3f848e 0x280255ec9e501f2) (w 0xc9c5144a01864e 0x9a4014826e9453 0x90c201836084df 0x15a439e865c957f)) (q (w 0x2b2e0dc85310e7b 0x2b3619180e506a5 0x2b3e021804506c9 0x139c272849308a9) (w 0x150c29d800e95a3 0x113c55e858915a7 0x6ec39e4abd93ca 0x89c21e473d8a62)))) (q (q (q (w 0x18f41a94ad5842e 0x149256bc4c515aa 0xca408f4ad98a72 0x2b76266863e95b7) (w 0x10cc21583f51515 0x1f2407b8ac295bf 0x123c05584a695c3 0x114a571c6210c4e)) (q (w 0x6ac1b04ae58066 0x54c0c54ae786ca 0x46427f4ae987a2 0x11042d24aeb8992) (w 0x28a600a8a2895db 0x2bbe2c782410b65 0x1694168858704a1 0x9c532803304e2))) (q (q (w 0x172c2fe4251801a 0xbec5454af1856e 0x10fa579c42b085a 0x13842728033016e) (w 0x2acc02e826c95eb 0x50c4f0809684db 0x24402e85f895ef 0x1166023845895f3)) (q (w 0x9a24abcacf12ad 0x90c17d8af90052 0x28740a142fb8bf2 0x88c17c45f995e6) (w 0xf9c192836085f3 0x2bce12389f2943b 0x2bc24f816d02b1 0xaac15282af072e)))))) (q (q (q (q (q (w 0x1bc00580350052 0x14b41dc8a5280df 0x6400b86ee8557 0x14f400c42af91a6) (w 0x5240934af98a6e 0x2bf6142839a95f7 0x3c457fc22706a5 0x111622286929603)) (q (w 0xaba581c1f9049d 0x1bba157c8d3001e 0x6340c3807502a6 0x11c22d48d387a2) (w 0xbb642d82ec88b7 0x2832367c6490d9d 0x1d34429485b81f6 0x121619184848e9b))) (q (q (w 0x1042506c5870b41 0x186c57844118cfa 0xbe618182f88c37 0x293a547c5f5151d) (w 0xdc417d4af18766 0x2af63208abc85f7 0x25ba514c0131451 0xcac3b9496f959e)) (q (w 0x27761e889dc8ee7 0x17e2504c0151411 0xefc39e45f986e2 0xf2e1b883ca8e7b) (w 0x2bd2346c6450d19 0x1b2c21a4af58c72 0x1b2e1ec8964886b 0xc5e18b80910635)))) (q (q (q (w 0xc6e2fd84730c01 0x12a625484ad0b6d 0x1934324864b05d9 0x12b60098a0885db) (w 0x1dc22fdc62d15e9 0x17441ce460182ae 0x17b446747718c9e 0x2b4c56849658bea)) (q (w 0x8545304a0989ca 0xd8a530c32b0b1e 0x11e43294ad386e6 0x1022329c93b08f6) (w 0x2b9c1b0820105b2 0x2bd603882c08813 0x27fa582c3b913d1 0x1ad408449ff8bea))) (q (q (w 0x19f442946b5826e 0x2c262de884a960f 0x17440ef4b0b8fae 0x19440ab839683bf) (w 0x2c3e06d8850961b 0x3dc07c8819108a 0x103c5874b11881e 0x39c4228819161f)) (q (w 0xb140f9871b01ca 0x2c44184817d0582 0x1d044dd8a3082fb 0x177c06385270caa) (w 0x212429d884510a2 0x12642f688970a72 0x2974498865a9623 0x5f6588817c9263))))) (q (q (q (q (w 0xe6c0fa832d0e35 0x36c4224b118c9e 0x20dc48a8a5c9627 0xc410185271622) (w 0x245640c80c702e2 0x29762a1853b112d 0x103c48a8b119626 0x168248ac8511032)) (q (w 0x193c39c4b138bd6 0x179410989308e73 0x17ac3a342138782 0x1ce441b82131096) (w 0x2974428871b0b22 0x211407c80e709be 0x31c2938915161e 0x20640be87f902e2))) (q (q (w 0x24561d885748427 0x20dc498c10b10a5 0x3ec4228851122a 0x149c3ae88430426) (w 0x5f43fc8179018e 0x286c16c842e8427 0x19d42a24915851e 0x11cc23e85d10bae)) (q (w 0x214c33e810b122a 0x5e43ae884301f6 0x21120bcc21302fa 0x150444b4213961e) (w 0x103c58846758a72 0x31c2938a68922b 0x1fe442883c11437 0x5e60bc881902fa)))) (q (q (q (w 0x21420bec4a70c49 0x18245714915922a 0x7144e681d9122a 0x2c1c3ae88431516) (w 0xa1457a83e88c13 0x1fe418483d70bda 0x210c1d683c1106e 0x181c31049158eba)) (q (w 0x2c1c52e831310a6 0x10bc1fb885295eb 0x1fe2587cb070c12 0xc3c18487d7041a) (w 0x2c3e4288527161e 0x212c3a289471271 0x17b42f5865d0ff2 0x2c3c04b8af50bbe))) (q (q (w 0x2454293875d1086 0x21443048b0714ba 0x10bc1fa8852922b 0x2c1c109891505fe) (w 0xb403d42138c12 0x107c0d3834d0306 0x10b4189899080f7 0x170441f42ff8866)) (q (w 0xddc48ac7d70c13 0x210c42982ff1323 0x2bd610988190eba 0x2a2c42986490821) (w 0x29743ae884315ea 0xc844d64af5960e 0x2c3e03a82c4935b 0x2b7c17f81c51399)))))))) (q (q (q (q (q (q (q (w 0x182c33b42ff8cfa 0x107c423884d0aba 0x19f43ae8843139a 0x145c28c866e883f) (w 0x213228bca930a8a 0xbfc20f85170c16 0x1d7442188530cfa 0x263c584441f95ea)) (q (w 0x1f5c33a875d1086 0x1a040ec843306ee 0x214c1098819083e 0x214c30389da8867) (w 0x2734184831300f6 0x15040ec86750866 0x84c40c841f0d02 0x1ee3ae884302f2))) (q (q (w 0x5e658382b3085d 0x214a109c21f06a9 0x210c3ae82ff85fe 0x37c072837e883f) (w 0x132c075837e8867 0x10ce0af84330e36 0x2c1c217830f1229 0xace421875d0566)) (q (w 0x18a42ff85cb0c4d 0x14b442245178b2a 0x14942c084c31092 0x17ac30386248b2b) (w 0x19b42ca86588c53 0x192c32b85df0c4a 0x212a2cac629112e 0x1cc05085950a2e)))) (q (q (q (w 0x1d041c481470312 0x28bc36c891b056a 0x42c217883707be 0x1ec3ae88430cfa) (w 0xf0406382b30626 0x1ce228bc8510ff2 0x99410045958512 0x214a132c58b0432)) (q (w 0x19228bc8190a2e 0xddc3eb88530216 0x210c28b80fb01da 0x210c17f807b0eba) (w 0x262c42645178eba 0x63405083130cfa 0x214c159807b0a2e 0x145e07d80648567))) (q (q (w 0x18a63eb8071031a 0x214a33ac22f154d 0x108c0d386291152 0xacc03d875d1086) (w 0xf5a211c37706f2 0x18a615983d7960e 0x18a42118517030d 0x1ec1bc83770fae)) (q (w 0xbfe3ae884305fe 0x51c1c582731371 0x1b6415a83090312 0x5e21bcc91b0e82) (w 0x31c517837900e2 0xeb4184875d1086 0xacc42882ff1032 0xaa20bcc83700f6))))) (q (q (q (q (w 0x1cec19986570406 0x1b9415a82d91236 0xf7c0d38389012e 0x210c1eb8147075a) (w 0xbfc40c83090eba 0x634038883710a2 0x1ec0bc81870566 0x1ee3ae88431262)) (q (w 0x13fa0a3c64d0821 0x51c429417988b6 0x1ec3ae88431516 0x189c2478620828f) (w 0x8243458a668553 0x18dc20842099502 0x211432280fb06aa 0x19dc2a789550a5a))) (q (q (w 0x6c41d888530c1a 0x21243ae88431516 0x107c2138147106e 0xaea159c07b03b2) (w 0x5de0bb843304f6 0x18dc13dc41110a5 0x1fe40bb81d11552 0x107c1bb88510566)) (q (w 0x210c54581c5139a 0x9ea0bbc07b0eba 0x1d7454581770c56 0x10420bbc07b1086) (w 0x17b444b88530c96 0xaf416d817c84f7 0x2a2c1bf8a8f04f6 0x1d740e289cd03aa)))) (q (q (q (w 0x109c0ec81d11086 0x5f60bb807b083e 0x9ee310860d10a5 0x214c2f884a71381) (w 0x1d144a389391096 0x9ec42885df0cae 0x269c13dc81906fe 0x5dc40c817d0ff2)) (q (w 0x7144e681d51516 0x7640e888430eba 0x1ec20f8427028e 0x109c4c8827a82ef) (w 0x7540e289cd083e 0x7643ae88431516 0x21420bec07b03a2 0x51c41b817d0762))) (q (q (w 0xddc1178b0a82fb 0x20dc1d6881904f7 0x2a9442942b390a2 0x246c3a086570bbe) (w 0x9ec40c82030666 0x109c0bb81470566 0x1ec3ae8843083e 0x51e0be87f910a2)) (q (w 0x1ec0a38421083d 0x334269407b909e 0x19443b48998828f 0x13a20bbc3d102ae) (w 0x39e26280e714ba 0x139a0bec47314f5 0x102a13dc4e102e2 0x62159c2d305ee)))))) (q (q (q (q (q (w 0x86c55342bd8bee 0xb042fa823885a7 0x2aac0d380968473 0x1e400c85910e72) (w 0xcac10a8a630f36 0x4c006817707a2 0xae42ee42d98502 0x18742058aab05c2)) (q (w 0x164439c864f034e 0x1c400c83e9134a 0x5dc1e8832b00f2 0xae61408013001a) (w 0x6215ec5ef0579 0xf440c487390a86 0xa04009800d02ee 0x98c16c823885ff))) (q (q (w 0xae4009800d02ee 0xf441ca839b034e 0x1bd2184c32b0502 0x20641dc841313d2) (w 0xaf4161437990a2 0x14fc2be421d843a 0xb6411c8900857b 0xae419582d3035e)) (q (w 0x4c00681770502 0xc2448042d987a2 0xae416c82ff0722 0x1cfa16cc32b05a6) (w 0x7c413d83690a02 0xaec11c89a3092a 0xb4c4b9842f0582 0x109431a862b0656)))) (q (q (q (w 0x340bb877300f2 0xf441cc81510026 0x4c4b98a870502 0xe640a8832b05a6) (w 0x241213dc28107a2 0xf4416c84250c9a 0x298c181899485b3 0x98c3f8437f8026)) (q (w 0xa0411c87f08723 0xf44009800d02ee 0xbfa1d8c32b05a6 0xe440a88399035e) (w 0xf4400982810762 0xec61208a608723 0xf4403c82b90ee5 0xae6009800d02ee))) (q (q (w 0x20e21ebc59b0b65 0xd8442943e98772 0x634077841f8706 0x54432682f707ae) (w 0x107a1ebc3d10732 0x1d9c077816704f6 0x18ac1cc83b107ae 0x150c212864d0c6a)) (q (w 0xae416c858f0ee6 0x4c00681770502 0x3be19582d307a2 0x3bc00680150e99) (w 0x3be1e884250c9a 0xbfc0d382630819 0x340bb821d035e 0xec415c83d10026))))) (q (q (q (q (w 0x3be14082d901de 0xb4c07782390725 0xb641d883910656 0x5dc14082b9043a) (w 0x3be1e88013001a 0x241c13183fb10a1 0x4c14082b90582 0x2594483427b87a2)) (q (w 0x4c006817704f6 0x193c326855e84f7 0x1dcc36782b285b3 0x4c00681770032) (w 0xa0415c83d10582 0x1eac06c81308567 0x74446e883111e6 0x80c077827b03b2))) (q (q (w 0xae415d821b0472 0x5dc14082f70762 0x7461e88013001a 0xbfe3f385bd11b1) (w 0xaec10d8239109d 0xa0417b83b10572 0xf44009800d02ee 0x40c24d818c8723)) (q (w 0xe441f383c90ee6 0xbdc15d821b03a2 0x340bb83d1002a 0x3bc15c82810026) (w 0x163c12485b48207 0xd8408a838283a3 0x7a416c82e1145a 0x8e40e8845913de)))) (q (q (q (w 0x340bb82b90582 0x1d2408183b10026 0x924100821b07a2 0x7a619582810b1e) (w 0x7a413187491211 0xf4414083fb0026 0xee4450833a83d3 0xb6406d887285b3)) (q (w 0x80c0c18189018e 0xe6416183df035e 0x98c00c81510bea 0xc2411c864f05c6) (w 0x4c006817707a2 0x9ec07782b90502 0x213c08183b10662 0xb4418c40ef83d2))) (q (q (w 0x103211cc2bb0402 0x5441bf827b843a 0xf4415c82810e72 0x340bb80190bda) (w 0x7a415942d98026 0x5dc00c873902a2 0xa041e88013001a 0xb04131890105b2)) (q (w 0x6439c815105b2 0x340bb82810572 0x2402159c3d10026 0xde443d42d98bea) (w 0xb8c1ef82030436 0xc2416c82c28613 0xacc1e882810572 0xb042fa884e85b3))))))) (q (q (q (q (q (q (w 0xf4414082b90613 0x98c48443198566 0x10941cc864d02a2 0xf44009831905b2) (w 0xbdc18442d98502 0x4c14082b905b2 0xb0216cc2b307a2 0x23ca17bc2630bea)) (q (w 0x237441887ab0556 0xfec17b89008613 0xa0415c82b305b2 0xd3a16cc3d10026) (w 0x1094076862b0702 0x16f43ea4319831a 0x2a418c433b905a 0xb4411c88890816))) (q (q (w 0xb0c10084990bea 0xcac19d821b0576 0x5dc14082b9043a 0xacc1e88013001a) (w 0x7a408183b10b1e 0x9ea077c2d901de 0xb641d8800d02ee 0x19341ca840105ee)) (q (w 0xa0415c82b30656 0x3be077801307a2 0x231a081c36d069d 0x91c42141778952) (w 0x19da0f4c7e5118e 0x7a40bb421d87e6 0x7a6127836882ef 0x13fa0bbc4bf02ed)))) (q (q (q (w 0x19145604239820e 0x19f410e427b81f6 0xace1118b0e843b 0x291a15cc1b10b01) (w 0xd4215dc643045e 0xd92161c31d06de 0xdbc1a942d9821a 0x191451242f7863a)) (q (w 0xcee078834c8633 0x28521bcc6451279 0x89c19d437f8c86 0xe462218a028677) (w 0x233a1e4c44114e5 0xf5e3e785430a76 0x4221fdc6ad0211 0x536059814d0d62))) (q (q (w 0x102e45685bf11c9 0x1802206c941110d 0x9b220fc539098e 0x10862c38aaf0d06) (w 0x108e270803309c9 0x138a213c9410721 0x88c135802b004e 0x10ce06c8a0e885f)) (q (w 0x221a221caaf04d1 0xee43dd4427884e 0x16a21dbc3b70f9e 0x112c271444d889a) (w 0xed44d0449b81f2 0x63428d815c8953 0xcac52b44bf8306 0xfa4428432b8c9a))))) (q (q (q (q (w 0x11362fb844c87d3 0x145e48183b910f5 0x25a2cdc1771225 0x5dc30e409782ee) (w 0x18760bb89848c03 0x1862314c177126d 0x5dc4e6461982ee 0x1ab60bb896e8d03)) (q (w 0x1d7a131c17704c5 0x5dc34446b182ee 0x42e0bb810a8d13 0x15ca372c1771349) (w 0x5dc0d7457382ee 0x50e0bb8142835f 0x5a00cc1770031 0x5dc007401782ee))) (q (q (w 0x1ce60bb8a36801f 0x26f2365c1770d95 0x5dc403474d82ee 0x1d9e0bb8a8a8ebf) (w 0x2af22fcc1770bf1 0x5dc57b476982ee 0xf2e0bb83ca8ee7 0x27da197c177065d)) (q (w 0x5dc07f47bb82ee 0x6760bb819c81ff 0x24723f2c17715f1 0x5dc504480782ee) (w 0x3be0bb80ee9087 0x24ca0bbc1531275 0x1e22444c2250b0e 0x221c19a88e1018e)))) (q (q (q (w 0xabc3a28519128e 0x177c2fb85cf0cae 0x146631982250b42 0x173e3f982ab0fcd) (w 0x233a450c64b1149 0xb2c30b48a98c92 0x182c2d948c7832e 0x9360f8824c9227)) (q (w 0xe5a48ec1550a49 0x8942d249318e7e 0xc0c30049338b0e 0x24e61ef8414926f) (w 0x103446b839111dd 0x1141b3440d91ae 0x3642968a54927b 0x24f6021893c9283))) (q (q (w 0x250643f894110e5 0x1fcc45b85bf11f9 0x13de22d84f692cb 0x13ea4b7c60d012d) (w 0x242a27dc043008e 0x22e24b9c8e10556 0x262e3fa89858b82 0x11644c7ca6f11d1)) (q (w 0x26562e088b49323 0x19e2458c5bd1161 0x113c277878114da 0x130432084e909ca) (w 0x19e20fdc1fb008e 0x1d142a786fb1272 0x7ec293865912aa 0x19041dc81bf0c7e)))))) (q (q (q (w 0xc9431f41fb8982 0xfa443489771273 0x13a24bbc3b90742 0xca4369844f01f2) (w 0x190441f87bf064e 0x1b6e36d894281f3 0x112400b80190da5 0x1b6c06384e9089e)) (q (w 0x265c326864910b2 0x22dc06880f90c7e 0x13040df86410b82 0x27c412b833281f3) (w 0x19643a286fb128e 0x25dc07c852712e2 0x19042c389910982 0x3e42e088b281f3))) (q (q (w 0x95e326893881f3 0x3e436dc5c110dd 0x170445740f99316 0x23e207cc0f91273) (w 0xee44b849918b7a 0x22c62e088b09333 0x1e0437040f981f2 0x28344c180350dc6)) (w 0x105432b83df0bbe 0x1fbc1dc86f70e82 0x3c0c7d70fd2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,131952268165252),(15,382835107532316677),(18,128654404575399),(31,161631296618535),(32,101166882300039),(36,1261083214357930006),(41,9740205152083120300036),(46,83572548509828),(47,92368641532036),(48,92369178402948),(49,92369178460297),(50,66498742336053757865033769),(51,742796666782169733297973993489),(52,25942680003081725013854013281011702741382419578886),(55,22838394147670992534588661047346903572227323732101),(59,66498483964537087903080581),(61,106115490037917),(69,14351918195407746891782),(75,95668115996806),(90,1878015339741216787),(104,563003283292266521),(109,995364242830393397),(115,73753109032093360711770259),(119,102815948365981),(121,604180029024783596613562187909),(124,67707705076178125041508377),(127,70730204146705234585125013),(129,73751411796522344006361252),(130,435807185773713844138603446325),(132,152834129715218),(133,77077913200373681049804934),(142,819742003801809042),(143,963857191877664914),(144,963870386419859607),(152,4612122914324044087316),(155,14794640053176776130566),(161,869299743725060230),(163,1531274456545304595),(164,2629913),(165,1053968771944571045),(166,405340461017030679),(176,633898146602641110428921700497),(178,77380144799411771899379857),(180,12482723881),(187,5071206572175938709104579811786884),(188,1035949974516023446),(190,129207650459860),(191,71032730632416633300484259),(192,562996686625153049),(199,11807330373195262287903),(200,1585320401322631191),(204,475425801314537999865289572500),(206,797232802361991302),(215,105015240040582),(224,234971556453909827041467599720072984241217294135508996),(230,869299743725289516),(232,127006882062499),(233,8670825501389309190301),(239,8744815141316982169778),(242,1008911880453062808),(244,569509848800016688719550759062),(246,6789217065776431997076),(247,1860009738398629923),(253,12806820213843358428139058983260224367633838395557845582389273),(259,973040820109872077192202076164),(260,4237311745022750506390928976880602924663750660),(262,563000534513328169),(265,73752924452054386326397076),(270,9408924975958851068087),(284,999917328870719511),(285,564556275143456272935235420292),(286,12282290277),(294,819750800968704165),(295,1035923583082487970),(296,604183956963660078848060596357),(299,9408938480159858057399),(305,1085464828586475654),(306,69217829269978996289069193),(310,6789163018732612812932),(311,828759099802173573),(317,959372835784401053),(319,141304291664065),(321,1148548761762881719),(335,9224471039423366471827),(337,702630267051270169),(340,1153054011731583152),(341,4612122914324849532953),(342,77380661308244735987212448),(343,139653681987788),(344,138004683088038),(345,71333560125763489614766213),(346,3383611),(348,9445746397716005126177),(349,1031427131153162388),(350,68010268680586249578479773),(351,8670825501939333521581),(353,9002857885317668741268),(356,7084364974254185283648),(361,7859128224800969089181),(362,1105961),(364,6789226075724599992467),(367,8707903660212067082409),(372,11806208974139200757801),(374,140204578537530),(379,9002835366218879410324),(380,6789181034780523896965),(381,869295345141883032),(382,12885729344),(383,125358554021972),(387,62870636635070970534658181),(388,72543814273084859612110913),(394,37782510914149167978217497),(395,1080969475564863656),(396,7859159753297432559773),(397,131957302001836),(405,9408938482908637126819),(407,619043772751744753206725886132),(411,29319587364914252795289608),(412,1148555359906414687),(413,6936804533563372544133),(422,846777897163456660),(427,7932928714643804045465),(431,11544100908),(444,7859159751647963676829),(447,8449455562006669402260),(456,12544240880419003080729),(457,16107995177),(460,855787295844155546),(468,1376391),(472,1040434329870999715),(474,94562362564661),(475,105563585749045),(484,1099004218326949925),(485,7121285486198861832326),(491,1053963823134769180),(494,68725181423645),(500,105565330579509),(501,9408965510005838848190),(503,77077323026176458893041824),(504,77077913200372033326022816),(509,218255071567890),(516,42207573166166701167635867785179201699),(517,15302574121),(518,564568365581883697541063024665),(520,1148555360107765935),(527,8302034752697527656605),(528,604184563086785859995896578194),(529,9003002018649834406021),(530,9224227824150619988131),(531,3726625148993857298457),(535,544758907138932214984833548421),(537,84628386424216047893815318),(538,3286111874179291240596150509764612),(539,77077323026175908667465888),(540,887298196832829572),(541,109412279795844),(542,950348591616016516),(543,1022406185653944452),(545,69823915520289693616095378),(546,1012660644502643295159494787078),(547,11953940561512800755716),(550,1031437026220867717),(552,125358554316997),(553,116561924366468),(554,125358017388676),(555,125358554259588),(556,1753287),(557,1884359),(565,14942340130748496445506),(566,131403183644834),(567,923326993851793540),(570,1008928926708973726),(571,55617339931263982684496008),(572,986377388634980484),(573,1058434982672908420),(575,128657491853447),(577,186922681606164),(578,9002826354621578190995),(589,8117540287063461699717),(592,6715430083433810010258),(594,24562753582),(595,123159329734800),(596,105564659490869),(597,1053968771944571042),(598,7896030721796641939608),(600,1513254010118275088),(605,4612122914324446879764),(606,959370087072440467),(607,465521675725584822268471689356),(613,6715430083433273114652),(614,981902380739747986),(625,990910679573102740),(629,10330559516384881221640),(635,1035949974583173330),(637,118761685926023),(650,1932095923363209242),(651,126456722595893),(652,345768594269516215731678839522765379641369),(675,123160135106716),(677,4612122914324446879769),(678,1884328),(680,192420910940190),(687,1144046262788374702),(690,12987070831177568526368),(691,193520556695584),(693,8634089657919538003996),(697,1148522920622030982),(698,563000536660934676),(699,67103352950426848959185046),(706,77380144799408472895103136),(713,1080995317913796782),(714,1058449279075770522),(717,1013405584475791494),(721,1085493419445756077),(724,129757741613220),(740,1860047126492176426),(743,64079266982469014208708633),(752,1711436585059000380),(756,1035927430970384412),(764,77378373745326065670398086),(765,68614657803417266240544902),(768,75564763632451740893315206),(769,9224218816401341014189),(772,1490985),(778,77380513734289947086135456),(779,193140408490553001469529890820),(780,74053606357933454424907910),(781,1076490616761196721),(782,619026846056096037842839535750),(788,1013416030708703366),(809,628947291294960197252278173828),(826,8449568151997353664669),(832,1085473624947933318),(833,73752924623192820829962373),(835,14352044320389790793794),(836,57430728741759516167766150),(837,14647012050793696116740),(838,544758907139085341769740632196),(839,14794766178158820032578),(840,3318039),(841,15089733908562725355524),(842,9445818464106471301265),(843,25692182716771858810929172),(844,1896038535417593891),(845,3514709),(846,3547417),(847,3547437),(850,3219725),(851,3350797),(852,14499618272979467206722),(853,14462598659850004201478),(854,6789226075724264423568),(855,3252585),(856,57430765657768410838335546),(857,3501365374236682531107401735663487042415984658),(858,23575750718060684598444038),(859,1031427681110368419),(862,3449113),(863,3121433),(864,8449478081654275063981),(865,9002857885867424686243),(866,3350823),(867,3547421),(868,3350847),(869,584378428746742609997659922589),(871,1148547663124029610),(872,3416365),(873,89070240825416),(874,193133457167108237248782532614),(875,3285297),(877,12885426217),(878,774708206148550700),(880,7932955736791659724947),(881,756693807639068712),(882,1148522920890466438),(887,139648849559684),(888,1026909785281298532),(892,2892097),(893,3547457),(894,729668911339962396),(895,3252549),(896,1085493416425791651),(897,269902968788186869195566759980),(898,126454710026372),(899,14610298737421724516418),(900,77380661366789881808347326),(901,117658617004164),(902,15053020595190753755202),(904,73752924434039987816964244),(905,1130507972424163494),(906,810737003167514676),(907,864780198695960640),(909,100066430959748),(911,3514721),(912,729666712316706840),(913,1008895386771816544),(915,954852191243370580),(916,89070240825468),(917,1085493417432490157),(920,1153061707172241598),(921,4949452701291341407418559786696836),(922,1053962173800874068),(923,1130522268021588116),(924,5172611207969499804212783452782726),(926,4612172460518827106333),(927,117658147291287),(931,8707894651364685938852),(932,1148521271623344298),(934,1085464828318040198),(938,209460992057380),(943,69822587350213885338714246),(944,9408852906269715636422),(945,9003078578194030895252),(947,869290396399935622),(948,1031441423998886021),(949,1148520721598988442),(951,9224430508675585163442),(952,8744815141316914987162),(953,532372554352735999789439778950),(954,71333523232275341860118673),(958,77077913344507014825640081),(960,4683488645334429454369949499975055009739243552),(964,1130524467246309524),(971,9408924972111030395073),(973,56523776100114064710279313),(975,824258248752439446),(977,999917878827729046),(982,684582881582293016),(989,631420150498008126055739801732),(990,125359359328352),(1007,9003042556543971393668),(1010,1053966022695624867),(1023,425883413369146834369548369936),(1024,9224471030624521855139),(1027,869292046204256390),(1038,864790092890742843),(1039,4462669911486872444990746554245260),(1042,1053962173263806516),(1054,9002857885867424587923),(1057,604185469744401222200643002516),(1067,5172633488774475981678352253993110),(1069,815240603533221972),(1078,66497856869815823421767813),(1080,1053962173263904832),(1090,9002857885867424719011),(1091,1387155418501259289),(1092,9003096602489419833513),(1093,564538138193592655261322158105),(1095,1035932928931324066),(1097,1531277205324406809),(1099,128657491853494),(1101,1008892082800304153),(1103,1261090910469521416),(1104,9408970009754893353000),(1106,1053962173263708200),(1108,1148555908320166012),(1112,1867817),(1117,11806353092076257116185),(1121,1130522268021661844),(1123,1582206231492877007833734664232964),(1125,131957100593356),(1127,128657491853436),(1129,628940037776913479627451900052),(1158,8523224525002375504008),(1159,6936804533563640938629),(1160,77379554359468629979144349),(1161,1148550411634622630),(1162,1491112),(1163,9408924974859943420080),(1164,3416373),(1165,3449141),(1166,75566055071195379098951827),(1167,77380144799411771899748512),(1168,2150158270771006118228631549427716),(1169,3416405),(1170,3416445),(1171,3121473),(1172,176480005619772),(1173,77380661308244186231382176),(1174,1715907196317302816),(1175,11806208974139200626713),(1176,619034704184649047666267979927),(1177,9003051565391419908265),(1178,186922681524244),(1179,619026543677062684594318581894),(1180,15033172009),(1181,75566866538752097593114756),(1182,104465954168967),(1183,1711436583582269469),(1184,64080152426184002981240857),(1185,2213847997219260760072),(1186,999917878962200774),(1187,3547445),(1188,14647165196274395291652),(1189,604172774547398091968487817364),(1190,9002880406064719110292),(1191,130857387729062),(1192,153933775577095),(1193,972895731307823254),(1194,4612122919274463854624),(1195,64684320575458385446764690),(1196,2150158270771006118235229424582662),(1197,1004422574141300882),(1198,9224471044370564792483),(1199,6863004036023486423098),(1200,7859114700806403817619),(1201,756640475620114461),(1202,15302197372),(1203,11806353092076257107997),(1204,9002857885867424555155),(1205,10330469437794794242065),(1206,9002880406064719110308),(1207,9408924976504311513222),(1208,1015849),(1209,9371900805896131223577),(1210,869295345141883030),(1211,73752813870675175601053749),(1212,9445881521099196866743),(1213,828762948092846230),(1214,819753550150434983),(1215,9408668240540568117398),(1216,819743653069250706),(1217,1099008066954502340),(1218,2080809),(1219,837768495126552637),(1220,869297544769233046),(1221,2080936),(1222,9002853382267797348521),(1223,1148544913942167750),(1224,15436906537),(1225,9408681751889541742742),(1226,1966121),(1227,9408938480160462266546),(1228,35738221977641),(1229,55617081735402543207702664),(1230,77380661420837475383255223),(1231,9445881521098324631742),(1236,1008900880973963325),(1237,1376380),(1238,100067706298500),(1239,8264956585624875040796),(1240,9224227823600461521050),(1241,1099008066819752099),(1242,75564800543959785789448349),(1243,9408708773487305965718),(1245,3449173),(1247,141302545809504),(1249,8264992624863697272860),(1250,17047519305),(1251,1080967826564808732),(1252,104465887019143),(1253,11806208974137992618001),(1255,9445881516150924820670),(1256,9408924972110828724393),(1257,1277980),(1258,73752444949314404688797829),(1259,8449478083853298245780),(1260,9224227824150619857043),(1262,75564874330930581660008572),(1263,8191327264458147094681),(1264,7932955736791659724959),(1265,9003042556544038502533),(1266,1031448573777354885),(1267,9408965506706834178238),(1269,23576378033472625478598662),(1270,9002880405515030405284),(1271,130857387352227),(1272,11806353092076122800153),(1273,127008962560166),(1274,9224241334949502181530),(1276,1153061708514549982),(1277,3514649),(1278,119859250946199),(1279,72845344643625127272284317),(1280,855785096552456355),(1281,1531270607113986073),(1282,66498484090646673965162644),(1283,8117414155483206656027),(1285,7932955736791659724953),(1286,1099008066954502308),(1288,11806208975238779346969),(1289,968375087236694163),(1291,8449478083853298319529),(1292,8523251547150365376681),(1293,995377439654248501),(1294,869297544769233062),(1295,200569863221943473470368251910),(1296,73753182891143744275972261),(1297,9224471044371974340786),(1299,73752334156245677089636505),(1300,7896035226495780937880),(1301,9003002018649968648388),(1302,1040435979809480854),(1303,1387177408666705940),(1304,1531292599292960788),(1305,73751374907537796214587549),(1306,1085493417432424612),(1308,7121271974300132548756),(1309,792336940066679268737080885271),(1310,1711436584052023349),(1311,8523224525002509721750),(1312,1085494519158710445),(1313,5071181814282179479670321510105242),(1314,19647258394216945212899336),(1315,9002853380617992962196),(1316,11806479192865823391789),(1317,139650862129205),(1318,7121289988698977632404),(1319,1711436584387575837),(1320,73752740128746430700650644),(1321,4612100396326377136153),(1322,414377898989232148),(1324,1148550411634622662),(1325,66497856833785376866992273),(1326,1053963823135244445),(1327,1873515038850072596),(1330,828755251310010501),(1332,563000534983155732),(1333,118780098020886115820675078),(1335,1148550411634647238),(1336,106390084249006641368277017),(1338,230905831194684),(1339,940891255864444023345192607836),(1340,1148544913740521641),(1342,1878069770600488980),(1343,1067476271821963476),(1344,1711436585058664493),(1345,1080989263283986477),(1346,6936768500367971418221),(1348,9408965510005838848215),(1350,9445881521098995851454),(1351,72845344643623477736407197),(1352,1148550411634393254),(1354,135),(1355,8781690634856966840378),(1356,1523770),(1357,132506923622566),(1358,8892199937773231456420),(1359,7969822189595405746312),(1360,176475643224084),(1361,968391031162069145),(1366,77076105410448359314260124),(1367,8523427179288354660498),(1368,4612122919272316141597),(1369,828755251310133393),(1370,896316943174353028),(1371,1711436584387780668),(1372,1040432681274597526),(1373,1153061707440677054),(1375,9408668240540568248489),(1377,68915450169053607925415964),(1378,77078245372373047088341154),(1379,1144013822497169554),(1380,8449437544858776567941),(1381,37782916796570231319535641),(1382,9002839869818506813587),(1383,101167352135815),(1384,73752887684684622807072900),(1385,7121298996998347890838),(1386,7785341243557791547526),(1387,604179122256514814108337602694),(1388,75566165760667020611002522),(1389,7896030720696392024215),(1390,619043772456596853526675996818),(1392,8412530538214551486492),(1393,9445818464106404249761),(1394,116561924366485),(1395,828762948696850591),(1396,66497819940297229112336524),(1397,999917328065290387),(1398,1099004218327728197),(1399,130857387237539),(1400,1711436584387567645),(1401,1040457421293019305),(1405,1445673074249875476),(1406,75566534542408513138040986),(1407,73751264213560905203613829),(1408,73751264213560905203654789),(1409,1035923583283822759),(1410,1878069768452743204),(1412,15302311977),(1413,15302312104),(1414,8080529691580627828893),(1417,9003096604688443523236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2366294,get4 s2366294 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2366294 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec3b185eb1141 0xcd410180c7141a 0x16cc3c0891b0666 0x1fc4537860b13de) (w 0x48c19883830752 0x13043eb81bf1316 0xee42c386410fd2 0x1f820fdc7ef0fb6)) (q (w 0x7ec3b1c7ed0b76 0x3e607c87f30fd6 0x2a840fdc25b0835 0x1e060df80d9066e) (w 0x1e044d0c5c11155 0x3e42e780f91332 0x55c22688708b9f 0x27641cb81d30e2e))) (q (q (w 0x1934077832507fa 0x84442a87fd10f2 0xedc1d683c10406 0x21fc4a08131073e) (w 0x21cc3ed883901b2 0x3e607c898b0b9e 0x3e4108c9390fd5 0x1136124895681f3)) (q (w 0x173e22c898f11cd 0x20fa3c0c5c11159 0x19dc2d985c106ba 0x13e422d860b0b0e) (w 0x19ec2608501128a 0x1e0445889a10aae 0x263e07c898b132a 0x250a4ccc5cf0815)))) (q (q (q (w 0x182c39c41fb83f6 0x26542a683a9107e 0x17040fd81b11332 0xee45348aa10a4e) (w 0x262c4c780d912e2 0x14f42bd41fb81f2 0x263e19289928e73 0x1ce20fdc1fb0db5)) (q (w 0x192c2b988a50972 0x182c54486770c92 0x140427d87f10cf6 0x155c3eb87ef0982) (w 0x3e44c581fb0fd2 0x264e0fd87f28e73 0x1fc44ccc60b1511 0x1fb44c1862b1347))) (q (q (w 0x195c22085970bbe 0x246c34d87411406 0x264c1dc88870dbe 0x1fbc3f487390fce) (w 0x262c07c81fb0fb6 0x7ee2a1849a81f3 0x126e22485f70b51 0x18fc2d9897912f9)) (q (w 0x104433e85870c16 0x1ce62c5863e8823 0x1c124bec60f12f1 0x5c00c8993801e) (w 0x19f43058978934b 0x26524dcc907134f 0x3e42e784c10822 0x6421c44118c82))))) (q (q (q (q (w 0x113c224847f002e 0x2614208854c937b 0x27064d388f28823 0x273642389a711d1) (w 0x2c2407c89a70725 0x10444c88411130a 0x23c406887ca8823 0x21144d388dc93b7)) (q (w 0x261407c841111b6 0x27bc00782348823 0x167c30585f10be6 0x8d619889950b4a) (w 0x192c4de862b0c66 0x261420886090c92 0x240a208c8b10a9a 0x10444d049db93b6))) (q (q (w 0x27a64d389948823 0x26142e088b3107e 0x24e42a5816893ef 0x25c44c289f70c9a) (w 0x1c8a0b4c0f90822 0x104600b800f0032 0x1c2a2a5c0d113a5 0x27de00780170032)) (q (w 0x19fc428899d11d5 0x140429e84e0933b 0x237c47588cf137a 0x18ac31a86490c96) (w 0x183c4fb4a09933a 0x239c1f989791576 0x260a4bcc67f108e 0x1f3a507c48f0916)))) (q (q (q (w 0x149c2a08a550756 0x184c3148a0f086e 0x233c1f985570cee 0x240c475878b10d2) (w 0x1934324864b10a2 0x282406c899d0c56 0x18524cec90b0cfe 0x26744b246158a02)) (q (w 0x139a4cec16901f2 0xeb422784231436 0xca4193886b0dde 0x1304280863f064a) (w 0x24142c388530c82 0x14f41974a0991da 0x2fc1f7892b0ede 0xfb41fa811d0c52))) (q (q (w 0x19fc4cf83f307ee 0x155c27c84fb0c82 0x227c27f411d8a02 0x2734473405180a2) (w 0x47244fc67f133e 0x2612495c8450982 0x227e07c8169113e 0x18a404b8165109d)) (q (w 0xfd4423875d0aae 0x227c50ac3f307ee 0x3e40b489850cfe 0x25e429e88d4913f) (w 0x267c1f9892a92f3 0xcc444f80db12f2 0x19fc4ce840f0246 0x227e07c8169130a)))))) (q (q (q (q (q (w 0x28aa495c5cf1309 0x16024bcc501137a 0x184c4e48a0f0c52 0x19dc46d88450e6a) (w 0x286e4bc867f0aae 0x232a512c0170035 0x182c3148437141e 0x19fc2ab86770c26)) (q (w 0x22cc4fd8050886f 0x219451786df08b6 0x272421b40518aae 0x364028860b109e) (w 0x18ac31b899d1436 0x192c324864d0c6a 0x24ac2ab8677113e 0x3e40b489850cfe))) (q (q (w 0x26f407f84e6886f 0x283e29e853f0a02 0x19dc50dc60b11b9 0x283c46d867f0aae) (w 0xcc4495843701b6 0x5a407c840f0246 0x192431a862b133a 0x10de4c2889f0c96)) (q (w 0x12d442280db0b01 0x225c04b86290c2a 0xfdc1fa88470eba 0x192c21b866b07e6) (w 0x261433f889f0c92 0x26740b480f9081e 0x227e2de88fe886f 0x19244be492b886e)))) (q (q (q (w 0x13dc309862892fb 0x155c33f85010c2a 0x1e240ec80ff0c6a 0x19dc32483ef09f6) (w 0x155c4cf84c10a02 0x2aec09183310816 0x182c1c940ff8cfe 0x10dc20585570cee)) (q (w 0x5a407c892b0cfe 0x193431a805103b3 0x24ac33f840b133e 0x3e40b4899d086e) (w 0x3640ec88da80a3 0x24ac21b80ff00a2 0x19fc50a80f902d2 0x14607c81691256))) (q (q (w 0x3c00b843b1289 0x3fe29e85010fca 0x192407f8a1b11b5 0x102c2ab899f0cee) (w 0x103c06d867f1576 0x1924307866e83b3 0x21142ab853701fe 0x7641f98847109a)) (q (w 0x24ac33f805101b6 0x103c0b4899d086e 0x1a04154405181f2 0x11c325855d114a) (w 0x29bc4d3897d0cee 0x1fc41f9867d0c16 0x1fd43f787e90fae 0x1443b1805101f2))))) (q (q (q (q (w 0x3e61948ab480a3 0xb6c4de8651051d 0x10ec55782010b4a 0x175427881190a32) (w 0x3e431f890b0b66 0x14412389f313ca 0x24142c3864110a6 0xcca0b4c8ed0982)) (q (w 0x35406588170412 0x2a844448919124a 0xb8420a855f0dea 0x292c0b4836907be) (w 0x3e431f85d51216 0x1e34260864113ca 0x6fc47688d11146 0x91c2d989f31102))) (q (q (w 0x24142c3805110a6 0x356264863e8197 0x271444080cb12e5 0x1082065c8f71172) (w 0x110c4e241d98c82 0x284c45c8909061e 0x91c47680cb06e2 0x32e0288853120a)) (q (w 0x27ec37b8a3b024d 0x82619a86df1236 0x192c170c9bd0b49 0x5342e3838a87df) (w 0x122429489eb12b2 0x196452781970596 0x49c4f884150cae 0xad44fd86f70e82)))) (q (q (q (w 0x1b6436f891b009e 0xee40df83351286 0x91c07c89f2886f 0xff419283688887) (w 0x14a62dd88b48a33 0x16ec45b455f91f6 0x16cc2c3861591fa 0x144065860b048e)) (q (w 0x1a06483890310a2 0x161c4f284430c7d 0x182c22c85b68f13 0x211c123878d91d2) (w 0x1cda495c0cb00a2 0x26f41b480c709e2 0x192432586690412 0x27cc3c485b30c6e))) (q (q (w 0x14412384c10b0e 0x23cc1dc81bf0abe 0x1cde065892b0d02 0x213c39b86410abd) (w 0x171c24487028e6f 0x195c32c8511052e 0x24941c483870666 0x1bcc37a82b51232)) (q (w 0xda443183df082a 0x1f2442184f10a32 0x13041dc88c1112a 0x2c142cc8656852f) (w 0xf7c20a86f5124a 0x1efc42184f106d2 0x6fc26083b90b76 0x824063829701a2))))))) (q (q (q (q (q (q (w 0xa5e1dc81bf01a2 0x122645785bb11dd 0x18b431d8587052e 0x91c2d98a9b0b6e) (w 0x182c028892b0d02 0xa2a14bc0cb0e6e 0x1dbc2f586cf065a 0x192c48e428b8c92)) (q (w 0x39c27289bd09de 0x90438d828b14ba 0x22243b48a790b66 0x182c260858714de) (w 0x31c2dd884b0c82 0x3443db883f086e 0x21243ad883b1082 0x1444958737052e))) (q (q (w 0x1dba073c6810196 0x13a44de82978c92 0x153c2ad89550a4e 0x1904260832915d6) (w 0x265c2ed89bc8a23 0x86410085a50c7e 0x1c1411f83270b16 0x23e432087690a22)) (q (w 0x22cc21b80c70b76 0x239c0df84c108b6 0x23c444c88c513b6 0xee4073884d0f06) (w 0x39e34080cb00a2 0x161c2d9860b10f9 0x21e2288c247086f 0x20e443785110b76)))) (q (q (q (w 0x32c02880e710f6 0xd8431b89cc81cf 0x211c12383f306e2 0x144607380cb00a2) (w 0x91c2da826f01f1 0x18dc4dc45998c76 0x91c1f9837106c2 0x16d602880cb01ce)) (q (w 0x2142197c55b065d 0x269c2af45b58b6a 0x284c1b081d90c6e 0x48c12383f306e2) (w 0x276438d41d980a2 0x1fe432683ed0762 0xe7c1d683c1106e 0xcbe197866e8763))) (q (q (w 0x17ac197864b112d 0x182c48b82a90216 0x1d9c427867d061e 0xcc42c3864114f2) (w 0x16ec41f410b8eba 0x42c2e3c84b065f 0x16d406881d90f6e 0x144407380cb00a2)) (q (w 0xd8431b89c08217 0x212412383f306e2 0x39c06580510216 0xf2c0228a1c8217) (w 0xbec3b341d986e2 0x240418783f10082 0xdc4065812313b6 0x42c02880e7109a))))) (q (q (q (q (w 0x39e0c9814c8083 0x42e43983b911bd 0xc0c111805704d5 0xed4434860113ba) (w 0x2a120a6c2ab0742 0x180432a830300e2 0x26ec42a87fd0e82 0x28c440e83c10406)) (q (w 0x53443f81310a5a 0xedc1cf80510662 0x10408580d907d2 0x1e2c1558716829b) (w 0xf2e00880090026 0xaac288c3a110d1 0x21fc40e88548557 0x5341fe82ab0b6b))) (q (q (w 0xfa4123810b0796 0x10406580510662 0x19344bb85b4829b 0xcc4319862b0c6a) (w 0xaac0a685168557 0x66c4f5414d8196 0x117c04d88c68797 0x106c00f8567082a)) (q (w 0x94c0df83370866 0x1bdc38f89fb00a2 0x1b7c34d8a031236 0x20e4422801f910e) (w 0x16ca19bc14d0082 0x16ec46c85871436 0x91c4a0801f1156 0x53402080cb00a2)))) (q (q (q (w 0x7c43d4337866e 0x1040a6833711b6 0x21dc1dc88f4803f 0x22bc2c3840c829b) (w 0x534479860b0b66 0x7c4788849048e 0x7e02080cb00a2 0xca44d384210abd)) (q (w 0xdc41b086310c6e 0x536091824707e6 0x1d43a0830114ed 0xec410189bb0ff2) (w 0x4c42968a310782 0x211406c88510a96 0x32c028839f029a 0x241a098c01f0082))) (q (q (w 0x237406c8a550a5a 0xdc41b08637134e 0x32c028824707e6 0xcde098801f0082) (w 0x36452a852d10a1 0x1040988337108a 0x4c40a688488263 0x32e00f80cb00a2)) (q (w 0x4c600880090e09 0x276c1d681d910c9 0x14b4481414d9206 0x23c406c814d14aa) (w 0x7c06588db109a 0x23aa00fc0510082 0x9aa020c8750772 0x10bc053843b042a)))))) (q (q (q (q (q (w 0x25c2cd8303057a 0x266a065c53f0c26 0xbe415e843b014e 0x15cc1ad859b0606) (w 0x46c06586790806 0x130412384f90232 0x13ec2ab8501128a 0x233a065c5010982)) (q (w 0xc0c0ab80af096a 0x18041cb807500ae 0xe84434832513ba 0x12a41db839f10fe) (w 0x41449b8854829b 0x166c0a6881d0772 0xcc433c860f0c26 0x12a4065810b0aae))) (q (q (w 0x144443f40cb876e 0x20741dc8854820b 0x32a082c331020a 0x4141fe83251392) (w 0x14452582ab0082 0x267a065c3e9003e 0x32c28b410b87fa 0x183c2c685b88197)) (q (w 0x7665078978829b 0x16cc2ea84f90aa6 0x161c504864102d2 0x140426088b9138a) (w 0x91c00f81230662 0x1c1a0b4c8ed00a2 0x2a0409481b307f6 0x205c22f82090162)))) (q (q (q (w 0xb7c45c8631155e 0x23fc2c3859f0b52 0x195c22085df0b2e 0x27ec34d87411406) (w 0x1b7c48d85330a56 0x238406c888714a6 0x2344440890b02d2 0x14412380cb1146)) (q (w 0x192c3f2897882d3 0x9ae1588a888413 0x3fa158c60b11d1 0x16342fd80ff8a6e) (w 0x130427d85b313de 0x7c02882470a02 0x1e24104843a857b 0x13e408c894513ca))) (q (q (w 0x157c26085010aae 0xaf4307860b0b56 0x140426084f9128a 0x91c00f878d0aae) (w 0x16ca104c16900a2 0x14412382090c5a 0xaf4305855e857b 0x826104864102d2)) (q (w 0x165c47282b1129d 0x1a6c3a08a030cae 0x235444386df1236 0x9ac2af42b191d6) (w 0xac600f82b1129e 0x2c443383df0d65 0x18c4557851906d2 0x167c2d481b3020e))))) (q (q (q (q (w 0x117c2ef84eb0252 0x1d0450186570882 0x14ac15a89fb0d36 0x1b6436f891b0a66) (w 0x3644438a5507ba 0x2374464889d116a 0x157c02882470b0e 0x91c158860b120e)) (q (w 0x10dc43c40b180a2 0x1b7c34d886f0722 0x8240588873110e 0x32c028824702d2) (w 0x230c32488968163 0x2fc05b863f132e 0x130432089e50e36 0x3662dd884a817f))) (q (q (w 0x1e8c12085ad017e 0x155c2808945107e 0x182c1354129908e 0x211c094884f02d3) (w 0x2c4429801f00a2 0x8264cc884e8253 0x195c2ef859f0c56 0x214c00f858710a2)) (q (w 0x110448d8741108e 0x221c36f869b1406 0x2c409488450196 0x212c1c8883e84d7) (w 0x221c36f869b04d6 0x32c0588129108a 0x140422d89448163 0x1c1422d8aea8253)))) (q (q (q (w 0x177c2d4822b0432 0x1d0450186570882 0x221c36f891b0d36 0x144481812911b6) (w 0x241447385570196 0x9ae058884d003e 0x239c094c5570251 0xac6058801f120a)) (q (w 0x280c48185970cad 0x1b7c48d869b0e82 0x23e415888db110e 0x2c606580b104d6) (w 0x1904324864b03b1 0x1c4c33940cb823a 0x47612383f306e2 0xd9c1b0855915b5))) (q (q (w 0x91c1f98371023a 0x18a418683f083b3 0x9ae55f87730b26 0xbec55986310ee5) (w 0x91c5098421155e 0x17e43e842b186e2 0xaf63c7839f0756 0xac447f84271171)) (q (w 0x23b43c7827f057a 0x2874435801f0246 0x214c1b88905048e 0x160a158c0510162) (w 0x2434137805d014e 0x91c27c811b100e 0x17617d862906e2 0x1742c28553055d)))))))) (q (q (q (q (q (q (q (w 0x242454d82fb0c52 0xac447085010982 0x2414476824704fe 0x144091878f10a6) (w 0x211a02ec0b1003e 0x24420ecc67f03b2 0x1fe43db83ed0602 0xeb41e083c3106e)) (q (w 0x19fc2ab811d10a2 0x130406580d884df 0x155c08e883f0662 0x7c33f812303b2) (w 0x32e02880b100ba 0xe444258797109d 0x211444386df0d36 0x47441f826f0196))) (q (q (w 0x14409181d90aae 0x2c400f805d0cfe 0x1924098826a8197 0x19cc33b8a010c6e) (w 0x21342ab83f306e2 0x17433f80cb11ce 0x7e028801f0162 0x4ea028c7ad0f31)) (q (w 0xd942cc8a65035e 0x1641ba824706ce 0xccc1e484d080bb 0x1d143a089471376) (w 0x1eaa058c52d0cb2 0x2c445b40cb803e 0x702058c8af1156 0x44404b40d9836a)))) (q (q (q (w 0x15cc1b083630496 0x33c103411d959e 0x8e19a83330046 0x4c6115806d006d) (w 0x6d656785730d11 0x70604b857313c1 0x26f20ecc3590cf1 0x2b431042078c96)) (q (w 0x116c27e40ad8c3e 0x9ae08a85050aae 0x1eea137c74d1219 0x64378427f801e) (w 0x3a158c00f002e 0x73c04b42bd8c1e 0x44c02d809685bf 0x1c8217cc13f028a))) (q (q (w 0x91404b42fb802e 0x192c2ad866e8603 0x19bc27785b0861b 0xcde08a8988866b) (w 0x7260ed81c9012d 0x10ea148c2910581 0x124c2a2439181c6 0xeb43aa8a3c8757)) (q (w 0xec632689d8875b 0xf06325855b0cf1 0x2a321e1c9bd09cd 0x1cc44de43c98c92) (w 0xfb632084e709ca 0x27521f8c11112fd 0x91c1b343fb889e 0x3e41b2436786ea))))) (q (q (q (q (w 0xc9c377440d93e6 0x1032213ca1306ca 0x262c1ba824700ba 0x23b442981150f1e) (w 0x103644f801f0f5e 0xdd4123805d084d 0x1fd2213c1150f1e 0x1ebc4298427081a)) (q (w 0x1e72206c8ed003e 0x10be00f84278b82 0x63c17480230d55 0x173c20640238742) (w 0xba632083fa831f 0x19ac1f68a2d0721 0x3e431f86490cc2 0x161c08a8aa309f2))) (q (q (w 0x3e626082e90c82 0x2684217840d0c12 0x28d44744391831e 0xccc26882030882) (w 0x1d0440589471376 0x14b455b820d0e8a 0x106471804111d6 0x3ac02a81cf0279)) (q (w 0x1e2c1fe89dd0c02 0xee408283b70952 0x10408a840d0556 0x2c21f6c42f0722) (w 0x2c626785870b82 0x17cc09e80a70c45 0x200c0d8809704c6 0x8344aa824b018e)))) (q (q (q (w 0x182c29685b314aa 0x10342e08995116e 0x13e42a7855d0b0e 0x454058862f09f6) (w 0x10bc1f68939081a 0x1b6c30483910082 0x54404b40419162 0x63e0c7840a827b)) (q (w 0x13e431a89991329 0x10343c08557022a 0x19243258018841b 0x10410686088723) (w 0x7c0284041885e 0x124c037803680a3 0x3ac0078a5b091a 0x5440ab805500ea))) (q (q (w 0xafc1cb89dd0c02 0x1e2c1fe83250e92 0x41425483b707d2 0xe7c15583b900a2) (w 0x182c3d54051881a 0x251c04c8022841b 0x2a5c2b982b50df6 0xa0c33c873b0e8a)) (q (w 0x22dc30584ef156e 0x29643b68883114e 0x10342e089950752 0x18ac0c7804104a6) (w 0x140c4d085870162 0x104028842f031e 0x1b6c45886091272 0x8c28284268047)))))) (q (q (q (q (q (w 0x8e00f8041031e 0x106007801905f5 0x1692028c0730319 0x140c07c40b18066) (w 0x8c4e6840c81f3 0x18cc1298234831f 0x103432586490c56 0xf7403b87c4846b)) (q (w 0x8d4205407781b6 0x11bc03b88d50896 0x4344fe81db0492 0x2b4c3af836113ee) (w 0x18dc32686490c96 0x24f420788eb031e 0x8c1f9842f06e6 0x18dc4f44077881a))) (q (q (w 0xfcc03b811515a6 0x18242178023081a 0x91c34184428047 0x10ea03bc6310c76) (w 0x4542818aa301e6 0x3ce489855e81b7 0x1fa4123878d0819 0x153c42b418f8046)) (q (w 0x16942b186310c56 0x1344101844108ba 0x251c4dd871f0666 0x14b43a287410e86) (w 0x3e453787e7156e 0x1f843f881150b0e 0x103400f87910772 0x16ec3f642358046)))) (q (q (q (w 0x8c3f082350557 0x104c06c8414846b 0xad437d80dd019e 0x1cec3a28a55075a) (w 0x33e1dc8ab70a5a 0x33c3f380f90ec5 0x8d41ef83fd0fb2 0x1f8c00f8791081a)) (q (w 0x366011874f0fba 0x2b4c31b89a70fe1 0x45406c87db07e6 0x7c3c887f30fd6) (w 0x3660c78023081a 0x7c206820d129d 0x3e62dd879c81bb 0x91c00f80dd0f4e))) (q (q (w 0x1dc07940dd81b2 0x4541ba83650c76 0x91c0c7840d01ba 0xa2c1e1407781b2) (w 0x190438d888901c6 0x29e428184c105d2 0x182c4a782410b0e 0x158c315833881b3)) (q (w 0x80c220845d0b4a 0x26ec38f833309a2 0x1d143a08743128e 0x3644228ab70a5a) (w 0x161c427860b0782 0x8c3eb883f10a2 0x1034423801f0f2a 0x37603b83e91092))))) (q (q (q (q (w 0x1e8a071c077065d 0x140c05f80d90ab6 0x253c1208587108e 0x54c06240bf8c16) (w 0x1c6c318862f021e 0x80c22081310b4a 0x1b9419984d100b6 0x20dc4a389bb018e)) (q (w 0x1d143a085750f6e 0x2adc29683dd019e 0x253c12080bf108a 0x3741ef884f0c16) (w 0xfa4071884b0b0e 0x210441d875b1072 0x8c3eb88510eba 0x1034423801f0f2a))) (q (q (w 0x225a05fc0771092 0x245c154830d0bd6 0x213c33e860b061e 0x1dc3eb8847081a) (w 0xbe206cc0bf0046 0x9c411d83350062 0x19242c685ed07ea 0x225c21884a7014e)) (q (w 0xaa45718627061a 0x19f4305830f122e 0x2fc1be80d9109e 0x211c3ca87d70eba) (w 0x103400f833100ee 0x18d44d140778046 0x4542ab850509f2 0x103400f87910fd2)))) (q (q (q (w 0x32a05fc0770046 0x2fc0c7824702d2 0x15da065c40d00ee 0x32c08a83750a0a) (w 0x2fc123818f0aae 0x25a05fc077081a 0x19dc31a82dd13be 0x19ec4cc81690d2a)) (q (w 0x213c28285570c16 0x211c3ca87d70eba 0x10340118077017e 0x116c5514023803e) (w 0x2fe011854c80ef 0x18ec3188aed09a1 0x1d0410183631376 0x33c55b83ad07be))) (q (q (w 0x22643c189030a5a 0x263c43283a1118a 0x21ec482811506ea 0x213405f807711b6) (w 0x8c473801f0f52 0x23e42dd88b280ef 0x1de01180770197 0x4ec48180c70975)) (q (w 0x2fc4ba80590392 0xc9c38280db11b6 0x2194318863d0652 0xdcc19b8ad3127a) (w 0x454482807707e6 0x239c426801f0f52 0x9ac42640778046 0x241400f87a911ce))))))) (q (q (q (q (q (q (w 0x7e011807711e2 0x8e07480fd1275 0x2b4203bc0150899 0x2fe3228353044e) (w 0x33e09c81cf0d59 0x36612583f906d1 0x4ec02fc02900bd 0x20ca06dc08f0342)) (q (w 0x1fda06ec987020a 0x38e1da8833077a 0x1c52067c133019d 0x36c1a940eb81d6) (w 0x3ce1df890a81b7 0x2ac2082c2eb0835 0x13a2087c1bb077e 0xb5c1274131806a))) (q (q (w 0x60a099c369072a 0xe5209cc4bf034e 0x2c0a0c7c36903f2 0x98c16241a185ae) (w 0x289a11ac5f3041b 0x223c3cf423b8c8a 0xb160e182de8517 0xb7602d81cf0275)) (q (w 0xd4a16fc43d0e65 0x89c39342f981e2 0x89c39142fb842e 0xc0c04b432f842e) (w 0x85413382f50667 0xcd60f8893a842b 0x41219bc45b12a5 0x28c35641058776)))) (q (q (q (w 0x28e08a8141027e 0x80209fc5210999 0x28042c58409071a 0xd42734141847e) (w 0xef4428433995a2 0x1b8a1bec7f906e7 0x23aa1c6c233043e 0xeaa1d0c80b077a)) (q (w 0x6340c180370a36 0xe9c40a43ab80ea 0xef443443ad8ff6 0x29221d1c3ad0746) (w 0xbc22a43ad85d6 0xbac1dd8412805f 0x87c1198704876b 0xf0611683548773))) (q (q (w 0xcb40a98afd002d 0xf0e078890e865b 0xf760dd83bf0829 0xfa61bd8229069d) (w 0x274a1f6c09d0ad1 0x8841a643f981da 0xd4c11480be87f7 0x10263228ad6817f)) (q (w 0x102e19180e106a5 0x103607080f10ddd 0x14a0f6c0ed03d9 0x1682003c0070d42) (w 0x12c09640538b12 0x109e37c84148097 0x188a217c31f0729 0xdb41a84433859e))))) (q (q (q (q (w 0x17640124437863a 0x39407b86e28887 0x112e3d887d301de 0x113607280f70035) (w 0x129e11382170035 0xdb436189af06a1 0x2bec20c44a9863a 0x12ee07b87288833)) (q (w 0x13ae264811909f1 0x12a118c2310469 0x39421f404b81ae 0x3bc15d85a301ee) (w 0xdfc31d85a2846b 0x203c0778ac289df 0xf435a44fd8f92 0x3bc24284ca8a23))) (q (q (w 0x112c1b687f90f6e 0x1fca28bc31f06aa 0x1f3a28dc85106da 0x87c4d944bb8976) (w 0x154e0de86aa8a97 0x158e18e810d06c5 0x1f4c116821b0dc5 0x85c11386dc8aef)) (q (w 0xe322bbc5770442 0x89c37e438d8452 0xafc2b545858f62 0x166629586588b1b) (w 0x7b22d4c3bf127d 0x7b63e4880f0442 0x10fa2d5c2170e51 0x37c07545ad83ee)))) (q (q (q (w 0x3ae07b865281bf 0x45e08b814f0189 0x16a20a7c5410319 0x1afc09345b5924e) (w 0x175607284ca8b9f 0x1edc24284cb148d 0xcb432780168bb7 0x17b629c8541065b)) (q (w 0x1c430e86510659 0x2ba40c385f980f2 0x6c00881530bda 0x17ee2268a47045a) (w 0x61a310c0c70145 0x6a314c1530bda 0x61c0c6815300ea 0xf3c07785fa8c5b))) (q (q (w 0x39425d45fb863e 0x173c2d444bb8f9e 0x1c2a2e7c1b701a6 0xe3c0c1465381ee) (w 0x2ba403c832c8cc3 0x8b41a0871b0bda 0xf3c3fc80ef0bb6 0x75c30e432d8f6e)) (q (w 0x19440ab8539030e 0x3bc2ed832d0682 0x1fe43ae83d9063e 0xd060d98552865b) (w 0xc74099873f1361 0x154e321894a8267 0x28122edc0ef0c59 0x2804570461d8a82)))))) (q (q (q (q (q (w 0xdb44c6834d0c86 0x53a316c3cd0442 0x25a340c89700ea 0x46c04b42f585ea) (w 0x16c13346898086 0x1aae18e89ac8d43 0xb4a017c497005d 0xc9406c42d38642)) (q (w 0x37620780dc81b3 0x37a24bc6430a95 0xf5403d40df81da 0x152e1df8a4e80f7) (w 0x26d2359c37b1601 0x190c1f446b5864a 0x158e1b7856287d3 0x17b208bc329022d))) (q (q (w 0xc9c03b45ed87a2 0x6d61ba81b480ef 0x8c210ac0130429 0xdec0f642318012) (w 0x18a61e8862883db 0x942032c25300c9 0x3bc469422b8456 0x8e322802284a3)) (q (w 0x63a02ec00900b9 0xf442ed418f864e 0x2fe32280be87a3 0x50206dc1ab01b5) (w 0x23c0374141864e 0x50610c814080df 0x1ba10cc32d0f6d 0x2c43ef406f88e2)))) (q (q (q (w 0x3c00c893a8163 0x30e061813e865b 0x12aa09fc36d06c5 0x28fa2edc5d903fe) (w 0xdb450c46bf86da 0x64c05985108d9f 0x64e11385aa8167 0xd4a1dac3df0769)) (q (w 0x1c822d5c0f10466 0x2b4236cc0fd01d2 0x150400746df80b2 0x1bf601a84388df3) (w 0x216a2c4c5891625 0x1c0e1a6834f0642 0x1c4e07e80e90035 0x1ca607e80e90e09))) (q (q (w 0x2292211c4230d19 0x17c42cf468d8a86 0x1cce1e783788e63 0x198603886610f35) (w 0x1ab239bc52b0ae9 0x178c38646ad83ae 0x33434947558bce 0x19d618e86748d27)) (q (w 0x190c114836d1465 0xc7c3994767864a 0x17462e8839a8e67 0x1da61e783cd0f65) (w 0x1db631c858f0845 0x282a3b9c2210701 0x1f123c4c31d06de 0x236a3c6c85f079e))))) (q (q (q (q (w 0x16ec45547978d9e 0x1aa63b286a88f33 0x1ee23b2ca210b41 0x13bc25d83a712be) (w 0x13be1d1839f0e02 0x2403a822d0419 0x1c0613182c0841b 0x39457485f90c51)) (q (w 0x2bf22fcc31f0022 0x193c2e8479f8c9e 0x63403c88a48ba3 0x1f5c3e98b0d03a6) (w 0x1d7409e47a38f62 0x204209ec27d0f6e 0xe523d6c7f90d9e 0x18ac1b68397027a))) (q (q (w 0x1eb41108a47069a 0x31c3b4831f07be 0x15dc0cc413d8132 0x1d4432683b10c02) (w 0x1da43d887f50fa6 0x42434886ec8f67 0xbc452283e50213 0x26409e87b3009a)) (q (w 0xe141ef840f0246 0x1d3a09ec0cd018e 0xdfc367877f0b7a 0x27ac3a9875b0f06) (w 0xc7c1c283df027a 0x267a09ec0c70ed2 0x202c32682f18cf6 0x1a4640b880d1026)))) (q (q (q (w 0x1ecc3f581d70f45 0x1bb63b4831f0f62 0x26fc477864d133d 0x1a441bf88e511fe) (w 0x3c38d474f863e 0xa141d88b0d151e 0x109442987b7109e 0xd34315836d072a)) (q (w 0xc7c3d6822106aa 0x16f43a7475b8ed2 0x149c29687a38dda 0x31c3b4840f0246) (w 0x1fac2c686ec8f63 0x4ac12d87d30fae 0x19644aa87450d3a 0x1da420781230f62))) (q (q (w 0x1e8a2c6c0c70eb6 0x249455b86590a4e 0x1d6c2c6841b0dea 0x48c09e81970336) (w 0x31c3b483df081e 0x16364928658827b 0x48c04c875b0f65 0xbcc52246ed881e)) (q (w 0x1bb409b803d0076 0x18b4265403b8dae 0x17843d685df0d96 0x195c58680e50b8a) (w 0x166429989d30d1e 0x248c492858d126a 0xb8c04d812d0d76 0x170a01ec769063e))))))))) (q (q (q (q (q (q (q (q (w 0x195c0968597009e 0x1bd437b89250d7a 0x112c01e841b0d2e 0x3dc0778434807b) (w 0x143a9874b01ca 0xf409b80010006 0x1ba437586af0076 0x4f41c283df07ca)) (q (w 0x25ac0a489ca8003 0x16f411a877e8007 0xe43a9874b0f0e 0xe14000800313d6) (w 0x1cac5704001827a 0x1a443a780ef089a 0x195c26a84410b2e 0x248c4928a7d13a6))) (q (q (w 0x40cb81270d76 0x609e876907be 0x162a884650961 0xe639b848312b1) (w 0x1e8a01dc52b0a29 0xf63b4840f0eb6 0x190c4c184970bd1 0x1a5c220859709fa)) (q (w 0x149c01e80c701ee 0x2adc32b86590bbe 0x1bd4492812313a6 0xf7c00082cb0836) (w 0x4b404d81368003 0x1bac2c686bb12a2 0xf629a80d307ca 0x14d401e89290835)))) (q (q (q (w 0x106a027c5cf032e 0x13c165809b8b6a 0x1b9a000c3850002 0x13e1f289eb0d52) (w 0x190c425836d0fd9 0x80c1058355069a 0xc7c1ca82730542 0x1f3417887c6827b)) (q (w 0xe141e7878d0fa2 0x80e035813c8293 0x1c1c343868b0d46 0x2234178889c8417) (w 0x213a11ac8911146 0xa8654187cd0ece 0x1f1c424876711dd 0xa862f282a107d6))) (q (q (w 0xa843f583eb0fe1 0xbc63b388fe8543 0xa843fa88530fa2 0x7ac23686570bca) (w 0xe5411a87070d16 0x2a04149831f0292 0x1f441e784368543 0x18ac32687f510a6)) (q (w 0x33406b82a085e7 0xa86299852d0b32 0xa640f784450b85 0x2d426a803f0bca) (w 0x1ae435d89230cae 0x1b3439282a1024e 0xe54235870d04e6 0x166418f8149046a))))) (q (q (q (q (w 0x2d6299852d1502 0x214c3e885e505e1 0x7be32686570fea 0x20c0ca81970169) (w 0xe141ef8533009e 0x19640f78a810b32 0x1a2c3528202809f 0x1724252872f0e5a)) (q (w 0xbcc1ca82730416 0x1b1401f4083863e 0xa643aa89210d32 0xe5413980830bc6) (w 0x1a01fc31f05e6 0x1344243845f027a 0x8d401f85330bce 0x7406380cd05e6))) (q (q (w 0xec095812714e2 0xf3c0ca81970336 0x1c7c4a889d313d6 0x1d0c34e869f1376) (w 0x13c39d87450e82 0xe141ef82ef05d6 0xa8409340078002 0x1d5436483e5032e)) (q (w 0xe141ef81ef046a 0x291200ec9510b32 0x1341f280cd0212 0x2482001c07d0006) (w 0xe5411a82730d32 0xec32688b88077 0x49c12c8255019a 0xc4f58197148a)))) (q (q (q (w 0xf3c00e85c10096 0x2adc4a889d30bce 0x195c32c85991502 0x1bd437b89250d7a) (w 0xe141ef80070836 0x2522001c001063e 0x1354383802108be 0x7bc1508235025a)) (q (w 0x1a4a003ca810b32 0x111c14d8697040a 0x1c1c35386ff00d6 0x2a042cc86d10eaa) (w 0x249432b85e50bce 0x1af402585c10dea 0x8d200ec41b0dee 0x1c00e88a30c9a))) (q (q (w 0x196455b85e70bca 0x248c49286bd0cae 0xb3420d86f50dee 0xc042807f0596) (w 0x1972000c00107be 0xf2c2b240038bce 0x1d0c34e871f12a2 0x65c01e40078e8a)) (q (w 0x41c282cb0b9e 0x92000c0010136 0x11b4338401d8bae 0x11b40ff863e8043) (w 0x27643388395099a 0x21b2012c64d161a 0x1bbc01dc54100f2 0xa1458689d9055e)))))) (q (q (q (q (q (w 0x23dc40b87d1084a 0x2e407b86ee807b 0x150403c82510312 0x205c3e882af01de) (w 0x1934327865111ee 0x14cc001403f8ed2 0x157c32187de8007 0x340f981ff009b)) (q (w 0x267c33c867b08da 0xe5414984cf0aae 0x1b3c108404f863e 0x13c424806b91e2) (w 0x632027c31f07be 0x19c407b806d0ade 0x11b438580970506 0x27244f5818f058e))) (q (q (w 0x211c3bb88e30e7e 0x48c4ec8151009e 0xe541cb8293070a 0x1f32027c31f07be) (w 0x1fe4cf80798cf6 0x13c041c89b0f8a 0x6f40d981b70362 0x13e1ef8001037e)) (q (w 0x21648286cf1315 0x190c07b823306a9 0x2d604288528137 0x52418f83df009e) (w 0x40df81b707be 0x13c32680b4809f 0x2ba027c31f07be 0x132c30e406180c2)))) (q (q (q (w 0x53a05cc84904fe 0x42638589f701ee 0x113400d86f907a1 0x2b84321893a827b) (w 0x19ec09e414981ee 0x18040388109133e 0xe5414280b91392 0x27641cb8151084a)) (q (w 0xfc18f8769161a 0xeac05287748213 0x1c8c0c6822d14fe 0x18040388109135e) (w 0x109414280b91392 0x2c344ec81510d22 0xfc3b48395072e 0x133c04180b9863e))) (q (q (w 0x6c40db81bf007e 0x132c340871a8107 0xd0c49d41099092 0x182c3e6413d81ee) (w 0x53c03c8670829f 0x263c28c836d0342 0x4027808280f3 0xfc1ca803d07be)) (q (w 0x6dc0df804f0ed2 0xc7c1ef80010362 0x1d742cd81088003 0x27242cd80b8807b) (w 0x9f401e804f863e 0x133c3488425050a 0x2c341ca83bd077e 0x20e1cf89d9063e))))) (q (q (q (q (w 0x8b41a6836d0f79 0x10944d7872306fe 0x2764041880d1092 0xc7c1cf83bd077e) (w 0x1fc39f80788107 0x48c04187b70f8e 0xe7c1ca8397077e 0x1e618f83df0002)) (q (w 0x1bbc157859b0075 0xa1413e8b0d13b2 0x23dc40b87d1084a 0xf7c1ca80790f1e) (w 0xef41df839f063e 0x8b4237403b8002 0xe640b3815306aa 0xabc2cd80ef04fa))) (q (q (w 0x1e3c47b88170fa2 0x19343278651007e 0xc7c1ef803b0c56 0x41de83bf073e) (w 0x203c2de87d28077 0xd8404d836d007f 0xe5414382d70dba 0x188a03cc9d9063e)) (q (w 0x634342819d0156 0x3dc03681df02fa 0x11b436e828d0ce2 0xe542b084cf081e) (w 0x272403c809713b2 0x1b618f839702a2 0x95c27981d11021 0x16f440740798686)))) (q (q (q (w 0xdb43e980790aa6 0x7fc0c783610e7e 0x1fe403681f303f2 0xec1de840f0246) (w 0x41cf8397072a 0x83201dc31f07be 0x8f41b0406d8bea 0x132c4e4813d0292)) (q (w 0xdb41a6407f863e 0x1bc42de85770dc6 0xdfc21289d90e36 0xdb43f84083863e) (w 0xd34036884f0726 0xdfc041822d001e 0x5444ec8b0d00fe 0xe541428425072e))) (q (q (w 0xf7c01d8083863e 0x41de83bf073e 0x2e61df89d28077 0x242201dc0010076) (w 0x54437782af00da 0x10941428b0d13b2 0xe5401d88170fa2 0xe7c18f83df072e)) (q (w 0xee00083bd077e 0x1fd2036c0f70781 0x23fc11081098b7a 0x1bbc072848506fe) (w 0x205c3e880ef00da 0xef401d862b0c9a 0xc7c000839f077e 0x25c2a080508003))))))) (q (q (q (q (q (q (w 0xa1c14480190b36 0x14628f895a8077 0x19344cf867b1191 0x1ffa09ec8d1117a) (w 0xe7c1de87c10106 0x1c744928ab70a96 0x4f445f81bf0ace 0x224043808107be)) (q (w 0x1934234846708c6 0xe2000c00111a2 0xe613c827714d6 0x267c040c67b109d) (w 0x20da043c84707be 0x182c34240898002 0x21342a786730cf2 0x21240df852d12aa))) (q (q (w 0x103c0438089074e 0x15644b7408787be 0x22633d86730ce2 0x1bd438e83ed13e1) (w 0x14b40df89eb0b1a 0x1bd44928ab6827b 0x1c55b414993e2 0x524165813d00fa)) (q (w 0x454c4007837e 0x19c430588e680fb 0x1fc209ec67b133e 0x2404367814f932a) (w 0x287a09ec13d063a 0x15a4240845d013a 0x1c7c251895109a2 0x1d0c4aa869d1376)))) (q (q (q (w 0x14b40a487450e82 0xc740358ab7037e 0xf8c09e806b874e 0xf7c043807d07c2) (w 0x214c18e8084810f 0x5e2042c3df010e 0x592043c5570c6a 0x166a09ec59b0a82)) (q (w 0x150433b85810c1a 0x10c04341958966 0x155c33b81950c16 0x41c04341978cf6) (w 0x1edc0d0c60b0b9e 0x19ec2ab81970cee 0x6ce324864b112e 0x213c04283df108e))) (q (q (w 0x19dc0d087b8837b 0xbb433d8557032e 0x9c20e8c85f0343 0x65c237858500ae) (w 0x28043a6899304a6 0x46c324864b06da 0x182c04386890232 0x19ec2ab86770c1a)) (q (w 0x173c0cb89d28237 0x19dc3058087020e 0x1c120f7c67b0aae 0x7bc0fcc00f0722) (w 0x19dc30580870232 0x19ec324864b0aae 0x18dc36788e6810f 0x166c16882a883df))))) (q (q (q (q (w 0x80e2a087e900ca 0x1a7420d825b0255 0x187a102c7450df6 0x6c410286570bbe) (w 0xda408387e900ca 0x15040ca86670406 0x18dc4e484cf0246 0x7441d381ef0cf6)) (q (w 0x21c15182038966 0x404389f703a2 0x2141ef86490c96 0x1f3407b835283a3) (w 0x4642e7846f094e 0xdb4500813f020e 0x289209fc14f1392 0x1924325800f0722))) (q (q (w 0x82c09f88e88417 0x18dc1ef81bd03a2 0x20fa09fc0850c56 0x1c7c268856908ba) (w 0x2adc3a087431376 0x6f642481bf0a5a 0x60008837074e 0x1f41f083e300d5)) (q (w 0x2d409f83df0002 0x61ef80850c6e 0x4035c01f1031 0x19ec4cf882880fb) (w 0x4418800107be 0x20940cb8828810b 0xa8c418864b0c92 0xf7c042864d1036)))) (q (q (q (w 0x1dd2042c01f0002 0x1c5425b85f500de 0x55c0a988250616 0x1ed415f860101de) (w 0xefc0718749072e 0x206c0038325073e 0x208c3ac807d07be 0x4042882b0eae)) (q (w 0x20bc3058678800f 0x1c1d389550a9e 0x20ac29681bf07be 0x48c1848001010a) (w 0x7c0008085099e 0x81430b812a800f 0x134428880d708ba 0x1a740a4809d0aea))) (q (q (w 0x1d044dd81470e8a 0x19643a1871f0ad2 0xf841f181bf0a5a 0x214411882b1036) (w 0x4003864d01ba 0x7c41a4007803e 0x6003800100fb 0x240a003c1e7097d)) (q (w 0x26ac18e80858d9e 0x20cc000885107be 0x5c19640018002 0x35e036893a816b) (w 0x2d209fc06d13b9 0xc7c09f40b588fe 0x51e255863e827f 0x5262de84ef11f9)))))) (q (q (q (q (q (w 0x30c1b4844304ad 0xe541cb813f0e7e 0x1dcc1a8413f863a 0x7c000415786aa) (w 0x394563834e8003 0x65e18e843706da 0x153c0df84270ac9 0x44cf86731092)) (q (w 0x744040884883a3 0x44288847062a 0x4f4303827e83a3 0x8362cd81650a72) (w 0x2d411ac541123d 0x1c6a128c66f0c0e 0x956077806d107a 0x155c337820d109d))) (q (q (w 0x96642387b70eba 0x1b9412c83151091 0x100400088510eba 0x2040de425987fe) (w 0x74412c885104e7 0x193441b41d1906e 0x131c56c41d183a2 0x211c104884c84b3)) (q (w 0xe2450384148413 0x1cec3a282b50df6 0x155c0ca884e84f3 0x211c3ae87b7112e) (w 0x9fe10486490c96 0x1bec24882b90829 0x9e62a0874504f2 0x8d425981af0c49)))) (q (q (q (w 0x195c2ef884f0507 0x1d743db889704f2 0x192413f86690cd6 0x74400082090c96) (w 0x214400083151092 0x9520e8c85104e6 0x1fe43db831f0432 0x1504039881e8413)) (q (w 0x9414080d684ab 0xc74326874913b2 0x192410189f681af 0x75c12a89f68407) (w 0x80c33880890c0e 0x133c2ab855901ae 0x22655d831d1392 0x3c1c880170e09))) (q (q (w 0x654339860b0c0e 0x272455d80890cee 0x20f43294089863a 0x35e1b68437095a) (w 0x1bec20982e30c4d 0x19429386590e8a 0x166c25c80d70fd2 0x155c33687790ae6)) (q (w 0x15aa06bc3fd0806 0x94432486690d2a 0x15cc2cd81650a72 0xdb43a842038806) (w 0xc741018255959e 0x3c2e086d28407 0x9443248391002e 0x166c09e81650a72))))) (q (q (q (q (w 0x9ce16a84030ae6 0x48c04480d70406 0x22618e8001099e 0xdb421b86c30899) (w 0xc7412a40d78fe2 0x40e110810284ab 0x22406bc99501ad 0x22433d80d68113)) (q (w 0x35e18e81028113 0x1faa044c08913a5 0x418a41038952 0x22449c810284f3) (w 0x276449d408984f2 0x22604481d08207 0x1fcc41e8193069d 0x14e40b2427f8a36))) (q (q (w 0x9fa128c2510503 0x1f3c18e828792e2 0x267a044c1d10112 0x96444b41b38366) (w 0x101c2cd81a7046a 0x2a24303860d0eba 0x69e0d98557081e 0x6c40e8c92d0cad)) (q (w 0x225c14182350bbe 0x192c32486690eba 0x155c00081b3034e 0x6f442788470cf6) (w 0x69e42889d3079e 0x155c10181a10ce5 0x9e4430878d0cf6 0x46c45241a1879e)))) (q (q (q (w 0x155c4cf81950c92 0x46e33d8abb04aa 0x2b3431f82290295 0x181c2ac811f0182) (w 0x1b3c1f5867306c6 0x46c3f481ef06da 0x30633d831d0246 0x155c33686950fd1)) (q (w 0x19ec06082030ae6 0xe41c340c184aa 0x104c49782e70682 0xad437d89bb082a) (w 0x439d87450e82 0xd4c24b89ae8073 0x177c2f288ef0452 0x22fc44880390cae))) (q (q (w 0x2644e182790ef6 0x1fac1b68abf0382 0xc740d080c111c6 0xa3a060c25504f2) (w 0x169c100845308e6 0x3dc226823f0b16 0x177c541822906a6 0x70404c80390cae)) (q (w 0x232444e836d157e 0xc7426787870fe2 0x271c474886704aa 0xe61ec83cf0182) (w 0x9cc33b860b1165 0x170449c867b0aae 0x232444e89208183 0x39c20c80cd0182)))))))) (q (q (q (q (q (q (w 0x21641c3838904ee 0x1940d889510096 0xc2e086590a4e 0x249435e85991502) (w 0x1bcc37a86f7056a 0x133c09182eb075a 0x19ca001c00104f2 0x19ec2ab8273010e)) (q (w 0xc7400189c3138e 0xe43c083cf04f2 0x14e4454400393a6 0x19ec0b2823504a2) (w 0xe63c5859b0aae 0x9d405980491219 0x1af41c383891206 0x105437986f7056a))) (q (q (w 0xe447a81bf119a 0x70404780990e9a 0x241c3c58abf11d6 0xf3c43483d9102a) (w 0x146c3f980010f9e 0x2240d3831d0006 0x2240d3800312e2 0xec41ff859a8007)) (q (w 0x1b438580e50c52 0xe618f877901de 0x1834372859b04a1 0x193418f866f0ce6) (w 0x54c2f685f88093 0x21e00f882a8097 0xc035408984f2 0x2ce30380b48133)))) (q (q (q (w 0x20ba060c01f1061 0x91c0b440cd803e 0x20842e087d51052 0x39e06080cd003e) (w 0x46e11a89f91349 0x22404c800301cd 0x7c41940998006 0x11d2001c0030132)) (q (w 0x16d420a4099880a 0x22da073c1b70002 0x1af426a812d08be 0x105437a86f71246) (w 0x34c0db800101ce 0x222c3f940038006 0x25c10689d28297 0x116c27f80430356))) (q (q (w 0x267c30685570cf6 0x21420cac67b1512 0x39c0ca41a184f2 0xc315862f1332) (w 0x6560d0884910a2 0xc0d0c6430abd 0xa0408d4195832a 0x10c34487cb0b36)) (q (w 0x2a2430685571332 0x39c001862b0cf6 0x18ac2ab899902f2 0x65408dc0030c5e) (w 0x69e2dd88ae832b 0x190c0ca82790911 0x65600181a10006 0xc0ca86430c29))))) (q (q (q (q (w 0x5e63178178832b 0x654035811b0111 0x20ca044c1950182 0x22600f8089032a) (w 0x239404485bb1159 0x22400188290c86 0x23e4321882e8007 0xe00f80028113)) (q (w 0x214a08dc50f09ed 0x3ac1a941958006 0xc741148141159a 0x103c4e283cf06da) (w 0x1f440ca81970f1e 0xc45c800301ce 0xc4c5800300fa 0x22e2073c0031216))) (q (q (w 0x190c47f80030b76 0xc03e800301ce 0x1f610f893a8007 0x15e02b8223006d) (w 0x123c24a830702ce 0x1d404b83030566 0x9f4142882502a2 0xe5458683970e2a)) (q (w 0x39e077875913b2 0xaca075c55d0cf1 0x11bc13e81510666 0x3bc4ec8395072e) (w 0x15dc54786dc8283 0x4c3c5847f077a 0x1244fc80110012 0x94c1cf8557083e)))) (q (q (q (w 0x59e1de86dc8093 0x4400480130f16 0x166c3be86e4832b 0xe7c01283ff032a) (w 0xc7c1cf84cf0072 0x18fa01cc0030092 0x17342e881978186 0x1d3418281948343)) (q (w 0x15642b681a10c4a 0x14e405a89f90c0e 0xe20d0c39f0a82 0x48c02481a10a16) (w 0xe618f8003099e 0x39431f8ad50099 0x2d40c685d301ee 0x1b942c084b50142))) (q (q (w 0xe7c26781950b36 0x155c337841f063e 0x2632024c99f07fe 0x124149804d8432) (w 0x1260af899f07fa 0x211a050c3730411 0xe7c267802507fa 0x1242fd831f0006)) (q (w 0x2b52012c0390006 0x5c41aa8221032a 0x175c31f839b0992 0xe7c2ab866f0ba6) (w 0x14e418f8541016a 0xe600180250742 0x88452381710f3d 0x150429c80b50072)))))) (q (q (w 0xc7c001839f004a 0xc6c22b849e804b 0x15f427689f30073 0x3425a80730656) (w 0x166c04b80b50b26 0x740a885d708da 0xe541cb867905b6 0x2ba00ec557083e)) (q (w 0x162c132820104c2 0x24ec10b86c30072 0x62407b80e5071e 0xc7c25a8073031a) (w 0x17742d2831a8073 0x24ec10b82890b22 0xc7c07b80e508a6 0x93))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46733606772761),(1,46733606748185),(2,105793405856184085258682384),(3,304924906046613268183624377838170981662860),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,131952268165252),(14,1563332546183361356109825576706792132855057222690806145158),(15,53),(16,77380661420818231043907746),(17,75565722854139123649912966),(18,2854842514969503452700758255796641395190013977),(23,15302434957),(28,102856289206526956753422076765218096961914869342879634712947728518),(29,37388959412266333352462608167037206662),(30,21376970576556754378638333863338990422802821808156),(31,125355869667372),(32,1053962173263577112),(36,187094500154738281486930527336824384853499566330388614),(37,68009014171367253600346259),(38,4949465072832683501640229765611548),(39,2843651302171279304332775293725451191717298204),(40,122606016749714),(41,1099008067222937764),(43,59243748495756043683463301),(46,8523220013704623079557),(47,92370050875529),(48,515036255277607906321127014532),(49,92369178460297),(50,8117522257818525302825),(51,742796666782169733297973993489),(52,25942680003081725013854013281011702741382419578886),(53,1491124),(54,73751411787513495148535941),(55,340316931007193313763440874919893052563589),(59,8523359633541422145688),(60,2843652663799146634325401487401011728016908332),(61,106115087376541),(62,5071206584869770567584619883970692),(63,5071072874651806568499332561125404),(64,141304358772918),(65,5071072874954259469909063918518300),(66,7010587006259187490940),(67,15033860192),(68,134705610260532),(69,14351918195407746891782),(75,95668115996806),(76,77077286146200209800552631),(77,8449455562006669271173),(80,4949465073135099428492614849503260),(81,65289927187904619238072468),(86,1153054011731837073),(88,9003042556543971393685),(89,631424986902366461408700891314),(90,9224471043821346062514),(92,85770296107069),(95,534854480019640030567171694740),(96,1966260),(97,117661972979867),(101,1884388),(102,1884340),(103,8006711184589094887577),(104,563003283292266521),(106,9224471039423098011795),(107,9002857885317668905129),(108,1040434330542137494),(109,4949380892003280824068868993654932),(110,102266661511229),(111,729669461565677620),(113,98967589756989),(115,41542228991625293540624090275702349876),(117,9408965508355027615903),(119,102815948365981),(121,139642339303453),(124,10201374744),(127,8634089658472852021461),(129,41543324246695953377677819167976243332),(130,11806208965891655467037),(132,17047027813),(133,77380661420837475383206071),(135,563003286044024861),(139,7748456757111532191891),(141,69521499769103528429764760),(142,77077544224957612397109392),(143,963857191877664914),(144,963870386419859607),(148,1148544363917926613),(152,73752592523266992284795013),(153,2787906245154598166671523311970816160515244184),(155,14794640053176776130566),(156,472949921383446610264605212812),(158,5192893613644031812848207485083782),(159,23295470270262232850828415841549638173888617840764),(160,340321583305178561271559557060686016389254),(161,869299743725060230),(163,619043772751798809598004445346),(164,596743320664445209532875218972),(165,564551437373786645957305409561),(166,1148547113099509926),(167,1966248),(171,4949383369092322121448492765479060),(176,633898146602641110428921700497),(178,77380144799411771899379857),(179,51989787646107058159755325),(180,9408924972110761877670),(187,5071206572175938709104579811786884),(188,1103508367442894998),(190,129207650459860),(191,71032730632416633300484259),(192,562996686625153049),(199,75564874335441879613857942),(200,1585320401322631191),(201,815244452360765564),(202,94567060217917),(203,75566866754953471438766235),(204,475425801314537999865289572500),(206,797232802361991302),(211,15033213024),(215,105015240040582),(218,9408663734191557648528),(224,631414406587574302241830600838),(228,869290396399902854),(230,869299743725289516),(232,4612172442925433061408),(233,8670825501389309190301),(236,77078245444448234184827047),(239,8744815141316982169778),(242,1008911880453062808),(244,569509848800016688719550759062),(246,68915450200581002192322588),(252,77078282319926383355723922),(253,972894631258988677),(258,115152582665261530910760982),(259,9408970009756571443397),(261,140204578832588),(264,15033761888),(265,73752924452054386326397076),(266,55616971036922052972101768),(270,9408924975958851068087),(277,73752924434040536968634501),(280,72846230087339015056490629),(284,999917328870719511),(285,7859159753297432559769),(286,12282290277),(294,819750800968704165),(295,1035923583082487970),(298,100617461751848),(299,9408938480159858057399),(305,1085464828586475654),(309,9408875429215654568089),(310,6789163018732612812932),(311,596756921190862108112477814918),(317,959372835784401053),(319,73751411787513494074523688),(323,9002857884217955819644),(325,569510151031485099876788936854),(328,4787228079226556281432398798012556),(331,9408897949412680679602),(335,9224471039423366471827),(340,1153054011731583152),(341,125355600453672),(342,77380661308244735987212448),(344,1053967671761666148),(346,3383611),(349,1031427131153162388),(350,9408915964911037284485),(353,9002857885317668741268),(354,783714856385847430),(356,7084364974254185283648),(361,959366238043398301),(364,6789226075724599992467),(366,55616823408919120069165201),(367,604181237950387018668943917188),(368,73753109104167449840492708),(372,8449581680390569140357),(374,140204578537530),(378,6530926617748053295238),(379,9002835366218879410324),(380,73751264213560904868110469),(381,7822234731705210650708),(382,12885729344),(383,125358554021972),(384,8523156962210663760006),(390,1153061708313092311),(395,1080969475564863656),(396,7859159753297432559773),(407,8264956589474239889504),(410,619043770685479711927098720388),(411,1035946675981164694),(412,73752887684684622807212180),(413,6936804533563372544133),(422,846777897163456660),(427,7932928714643804045465),(431,11544100908),(435,8523251546599669833878),(444,7859159751647963676829),(446,100067101384765),(454,1031423831544315944),(456,140204578537635),(464,117659287429181),(465,102266124640317),(468,1376391),(474,11806776430440088936477),(475,105563585749045),(476,1035953820524650642),(481,6936804533563640979589),(484,1153061708111863998),(491,1053963823134769180),(494,11806479210458210877469),(500,8449455562006669369497),(503,631425289133789834371581780132),(504,9408668240540568117401),(508,99516071190556),(509,6936804533563641110676),(516,64383085249239957564981382),(517,9002839869818506780819),(518,1144013822027309205),(520,1053965472738410592),(524,19647332181193240051105812),(527,8302034752697527656605),(528,604184563086785859995896578194),(529,604181238061297200779406622854),(530,9224227824150619988131),(535,9224227824150620053674),(537,8892402629995650212011),(539,9002857885317668872340),(540,887298196832829572),(541,109412279795844),(542,950348591616016516),(543,1022406185653944452),(550,1080963427244155029),(552,125358554316997),(554,125358017388676),(556,1753287),(557,1884359),(566,131403183644834),(567,923326993851793540),(570,1008928926708973726),(571,55617339931263982684496008),(572,986377388634980484),(573,1058434982672908420),(587,129757741490339),(589,1031441426414936228),(592,6715430083433810010258),(595,1080963427713982610),(598,7896030721796641939608),(605,815240602996146204),(606,959370087072440467),(607,465521675725584822268471689356),(613,6715430083433273114652),(625,990910679573102740),(629,999917878961954963),(637,118761685926023),(648,2877899257575767162896),(651,4949373465269887063959373296762908),(652,1148520721598955670),(660,1966181),(675,123160135106716),(677,1711436584387616797),(678,1884328),(680,192420910940190),(687,1966308),(689,855784546662293651),(697,1148522920622030982),(698,563000536660934676),(699,815242252061605928),(708,1099010816002007204),(710,229256563753020),(714,1058449279075770522),(717,1013405584475791494),(721,1085493419445756077),(724,1711436583582310429),(725,73752924434039987816833157),(726,1022407834921386116),(739,1867958),(746,6715430083433810010140),(749,126459139874987),(756,1035927430970384412),(769,9224218816401341014189),(772,1490985),(780,74053606357933454424907910),(781,1076490616761196721),(784,65289927187904619238072341),(816,31739131955413126791725489957255676049),(826,8449568153097066619037),(833,73752924623192820829962373),(836,968374536876777616),(838,70730314890238214372827176),(840,855786745081102380),(845,3514709),(846,3547417),(847,3547437),(848,55617081717386495296479377),(853,12148170884),(854,68008866579398615341703318),(856,57430765657768410838335546),(857,9002826357370692771973),(858,9224218816401340883101),(859,1031427681110368419),(862,3449113),(863,8523220020303370723478),(864,8449478081654275063981),(865,9002857885867424686243),(867,3547421),(871,8523251546600475345065),(874,193133457167108237248782532614),(876,7859128216003466666008),(877,12885426217),(878,774708206148550700),(879,4949472509238775234862699766775945),(880,7932955736791659724947),(881,756693807639068712),(882,1148522920890466438),(887,139648849559684),(888,1026909785281298532),(893,3547457),(894,887299847174111366),(896,596758432495665543542104752262),(897,73751411801025942694109268),(898,126454710026372),(900,77380661366789881808347326),(901,117658617004164),(904,73752924434039987816964244),(905,1080981020705308821),(906,810737003167514676),(907,864780198695960640),(909,100066430959748),(911,3514721),(912,729666712316706840),(913,1008895386771816544),(915,954852191243370580),(916,1035945024431603861),(920,9003096601389707141316),(921,959369537115160733),(922,1053962173800874068),(924,9224471041072029909155),(926,4612172460518827106333),(927,117658147291287),(931,8707894651364685938852),(932,1148521271623344298),(943,69822587350213885338714246),(944,9408852906269715636422),(945,15302197288),(946,9003074083391570346188),(949,1148520721598988442),(950,604184563013161039129321316486),(951,9224430508675585163442),(952,8744815141316914987162),(954,71333523232275341860118673),(964,968378385771700377),(971,64080079026581605446918228),(972,14227906644),(973,56523776100114064710279313),(1007,9003042556543971393668),(1024,9224471030624521855139),(1027,869292046204256390),(1042,1053962173263806516),(1054,9002857885867424587923),(1057,604185469744401222200643002516),(1069,815240603533221972),(1080,1053962173263904832),(1090,9002857885867424719011),(1097,1531277205324406809),(1099,128657491853494),(1104,9408970009754893353000),(1106,1053962173263708200),(1112,1867817),(1117,11806353092076257116185),(1125,131957100593356),(1161,1148550411634622630),(1162,1491112),(1170,3416445),(1172,176480005619772),(1176,619034704184649047666267979927),(1177,9003051565391419908265),(1180,15033172009),(1181,75566866538752097593114756),(1189,604172774547398091968487817364),(1190,9002880406064719110292),(1191,130857387729062),(1192,153933775577095),(1194,4612122919274463854624),(1195,64684320575458385446764690),(1198,9224471044370564792483),(1200,7859114700806403817619),(1201,756640475620114461),(1202,15302197372),(1203,11806353092076257107997),(1204,9002857885867424555155),(1206,9002880406064719110308),(1213,828762948092846230),(1215,9408668240540568117398),(1216,819743653069250706),(1217,1099008066954502340),(1221,2080936),(1222,9002853382267797348521),(1223,1148520721666203798),(1224,15436906537),(1226,1966121),(1227,9408938480160462266546),(1228,9408965510005369086167),(1231,9445881521098324631742),(1232,14227767337),(1234,128658297274572),(1236,1008900880973963325),(1237,1376380),(1240,9224227823600461521050),(1243,9408708773487305965718),(1245,3449173),(1246,1053968221517553861),(1247,141302545809504),(1252,104465887019143),(1255,9445881516150924820670),(1256,9408924972110828724393),(1257,1277980),(1259,8449478083853298245780),(1260,9224227824150619857043),(1264,7932955736791659724959),(1265,9003042556544038502533),(1266,1031448573777354885),(1267,9408965506706834178238),(1269,23576378033472625478598662),(1270,9002880405515030405284),(1271,130857387352227),(1272,11806353092076122800153),(1274,9224241334949502181530),(1275,128657491935436),(1276,1153061708514549982),(1278,119859250946199),(1279,72845344643625127272284317),(1280,855785096552456355),(1285,7932955736791659724953),(1286,1099008066954502308),(1288,11806208975238779346969),(1289,968375087236694163),(1291,8449478083853298319529),(1292,8523251547150365376681),(1297,9224471044371974340786),(1300,7896035226495780937880),(1301,9003002018649968648388),(1302,1040435979809480854),(1308,7121271974300132548756),(1312,1085494519158710445),(1313,5071181814282179479670321510105242),(1315,9002853380617992962196),(1317,139650862129205),(1318,7121289988698977632404),(1320,73752740128746430700650644),(1324,1148550411634622662),(1327,1873515038850072596),(1335,1148550411634647238),(1338,230905831194684),(1343,1067476271821963476),(1352,1148550411634393254),(1354,135),(1356,1523770),(1358,8892199937773231456420),(1359,7969822189595405746312),(1366,77076105410448359314260124),(1369,828755251310133393),(1372,1040432681274597526),(1375,9408668240540568248489),(1378,77078245372373047088341154),(1379,1144013822497169554),(1380,8449437544858776567941),(1381,37782916796570231319535641),(1383,101167352135815),(1390,619043772456596853526675996818),(1394,116561924366485),(1395,828762948696850591),(1397,999917328065290387),(1399,130857387237539),(1400,1711436584387567645),(1401,1040457421293019305),(1407,73751264213560905203613829),(1413,15302312104),(1414,8080529691580627828893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2366294 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c113821702ed 0xe405a804906aa 0xffc33286e50b36 0x107c33d831f003a) (w 0xb6c33c401d8aae 0xe8201cc3ff072a 0x65401284cf003a 0x13200ec003073e)) (q (w 0xc1cf829301ae 0x165449d404982be 0xc7c07b80e502e2 0xd54114855e809b) (w 0x150429c80b5009a 0x19ec0248195003a 0xc7c001839f004a 0x960b384ba803b))) (q (q (w 0x15da024c39f0141 0x1361298193077a 0x25c030c4b500c1 0x5440b78317016a) (w 0xe541cb867b0512 0xe42cd841f133e 0xff402440a18aae 0xe7c20781230142)) (q (w 0xc7c072893b02be 0x286001819501ee 0xe5458681ff15b9 0x7dc0cb839a81af) (w 0xff41c0834f03e6 0x39449d80a101ae 0x133c207812301ee 0xc0ca831f073e)))) (q (q (q (w 0x19e42ab813e8143 0x2c3401d846d077a 0xff43a486b50d22 0xe7c20783510702) (w 0x2840ca8561063e 0xee00184cf0246 0x10c02285190091 0x1b4025893b0006)) (q (w 0xe7c00e803b01de 0x7618f815f0006 0x94361836d06f9 0x57c1cf80f701ca) (w 0x27c0c3403b8006 0x5f414640498316 0xe6c1ff86e50092 0x85c026815313b2))) (q (q (w 0xe7c267803b06aa 0xee0018195063e 0x10641de82eb04fd 0xe040c7810700f2) (w 0x35c0f981ff069e 0x133c2078123072a 0x31c18f839f0002 0x57c07280f7004a)) (q (w 0xff41be40018006 0xc4d481bf0002 0x77c31140018076 0x24405580a9051a) (w 0x10ca012c46d03ce 0x151453f828d091a 0x1a14012818d02fa 0x24ec236802d0ce2))))) (q (q (q (q (w 0x1ad44ec8b0d03e6 0xd441c083fd0e92 0x48c01d80011296 0xc7c1cf84cf081e) (w 0x2632000c003032a 0x57c12982210a2e 0x96001839f0526 0x10c02285190eb9)) (q (w 0x1b407780e51276 0x418f8003073e 0xff44e481028077 0x9401d83510702) (w 0x1b4077840f0246 0xc7c001839f0002 0xff40354001803a 0x39c192806a803b))) (q (q (w 0xc071839f003a 0x1bc4ff401d8002 0x98c38a8825096e 0x74c35889d9161a) (w 0x180c1fe87490d6a 0xe0c418806b064a 0x38c3ac80ef003a 0xe7c20781230002)) (q (w 0xe52000c3850006 0xa00ec631158a 0x155c00e402586fa 0x1ad44ec8a01023e) (w 0x941b6898f07fa 0x4001839f0246 0x12c07784a08077 0xf2021c003073e)))) (q (q (q (w 0xe54586827d050a 0x3bc2b0863102be 0xec001839f0096 0xc0c330403d8002) (w 0x5e2022c0970b36 0x1d74022406d8aae 0x10c01e83ff0802 0xec1108003073e)) (q (w 0x2afc1fe804e807b 0xec149803d06da 0x4318815f099e 0x1cc030403b8ac2) (w 0x19ec00c8097062e 0x19cc1448151001a 0xe545868397003a 0x7631880390b36))) (q (q (w 0x741de855711d5 0x65401283fd0d22 0xc1cf840f0246 0x7601d85610002) (w 0x12840cc822d0e35 0x12c077840f0246 0x13a01cc003073e 0xff42b0815f099e)) (q (w 0x7414980390c06 0x76001839f0076 0x1d402b84950281 0x132c38d8897012e) (w 0x2764077815f0eba 0x9f44d88151161a 0xc1cf8395050a 0x57c2ea40398c62)))))) (q (q (q (q (q (w 0x1c6c22880568077 0x118441f403d899e 0x1aec38e812b0ad2 0x249432a4043837e) (w 0xf406281070086 0xe3c01d80490932 0x1c43ba879b0bbe 0x1d7429680970606)) (q (w 0x18c4001839f1092 0x88407786430c5e 0xe4428840107fe 0x76012801d0002) (w 0x400e86431615 0x280403f834c803b 0x27640af836d009a 0x96001839f07fa))) (q (q (w 0x259400183bd007d 0xa4c0414025804a 0x57c1fe8003073e 0x400e8643004a) (w 0x27641188714803b 0xff435a86191062 0x1d6432380ef00d6 0x133c000801d01c6)) (q (w 0x600f8003073e 0x20da00ec6850ce1 0x44288003074e 0xe60c88510804b) (w 0xc00083a71531 0x12b455981c08077 0x2afc1a684bb047e 0xc74091822106da)))) (q (q (q (w 0x524483403d8f16 0x57c1cf803d0fe6 0xc06e80250746 0x4ca000c0010076) (w 0x19ec4cf86710c16 0xa012c3fd084a 0x4428803b8172 0xff418f8084807b)) (q (w 0x52c45b403f9066 0x23d448187cf1482 0xf401f8907004a 0x20cc3e783bb102a) (w 0xedc1cf81230076 0x96001840f0002 0xee1df83a70f71 0xec43483a50f9d))) (q (q (w 0x60018001004a 0xe9c000864d1531 0x18dc14340258006 0x21a41d287cf0c56) (w 0x432680dd004a 0x214c000c003073e 0x3dc07286ee804b 0xf61b683fa8077)) (q (w 0xec15d88ff0212 0xef440b80ef004a 0x242c0008003073e 0x3cc3e840258002) (w 0x960008003004a 0x9443583a71215 0x20d2012c0010006 0xc20780251496))))) (q (q (q (q (w 0x14043b040018002 0x237c2f288d88007 0x190431983ee804b 0xfe1238a908077) (w 0x9a2021c9bd0e61 0xab2022cab305ea 0xca437040498a02 0x13629c87348097)) (q (w 0x2112027c5ef00a5 0x193408540538002 0x4f4026816480af 0x1afc22d404d83ae) (w 0x18618e811915d6 0x267c133835d00d9 0x40431580271332 0x18417d834d069e))) (q (q (w 0xc4402b804d07b6 0x2afc2ab81c113f2 0x48c46a831d06da 0x92013c001081e) (w 0x1e5a026c5df02c2 0x1d1437d88bb07be 0x237202bc31d0002 0x2372013c001004e)) (q (w 0x235c02b8657009a 0x95455f81c1004e 0x20241de831d06da 0x9e029800111be) (w 0x4013801f104d 0x1934010876a804f 0x401388d48043 0x433d88dc804f)))) (q (q (q (w 0xc741fe8796809b 0xd4c24b885a80a7 0x177c01286430452 0x217457886570f86) (w 0xc741b6805700a6 0x209c00088df077a 0x211402688d7003e 0x960008809004e)) (q (w 0x116c25c830102d1 0x3fc024857b033e 0x13e427d800313f2 0x213c28085570982) (w 0x225a001c025108e 0x182c1e4830d0552 0xf7c4f882e3109a 0x3ec38484e4804f))) (q (q (w 0x1edc293860b139e 0x24942a58659109a 0x206432280270dea 0x9e1ef84c1003e) (w 0xc3411485891379 0x182c42580fb09d2 0x21342f287b70a4e 0x249432b854b0cb2)) (q (w 0x130401388bb0dea 0x213c00f88190c8a 0x1fe41be8849108e 0xe4288003004a) (w 0x279401d86ab0c7d 0x212c11485870b12 0x191420786850b76 0x2134260883f0102))))))) (q (q (q (q (q (q (w 0x9400f88471032 0x284c22c40038006 0xc741b58360804f 0x7c40fa83608077) (w 0x13611482708093 0x14e26284c302b9 0xc741a9836f0a19 0x11542ce863e80af)) (q (w 0x2ba030c4710c96 0x7c411b825d04be 0xd8c1b28acf0ae6 0x6344fe83d9067a) (w 0x51a036c31d030a 0x1be23a851d08fa 0x1432038c64b0a49 0x139416f89610232))) (q (q (w 0x166c2048227042e 0xd4c0b5817b058a 0xdb421b8abf04aa 0x3ec18e864504a6) (w 0x5ec098823680eb 0x19141a8835307b2 0x174c33c407981f6 0x5c1ad86490c7e)) (q (w 0x1fe18e864512c2 0x1a32040c6491445 0x143442140838a76 0xdbc07d86450102) (w 0x239c18e807500f2 0x10140cf81e880f3 0x183c0ec4085812a 0x7ec00788e7029a)))) (q (q (q (w 0x234047843d08ea 0x1e426184c50c6a 0xc7418c850d08b2 0x19e40fd82bc813f) (w 0x10140d18085087a 0x130c26286350126 0x5ec01a8a50810b 0x79c046809f087a)) (q (w 0xc74322850d010a 0x131403a80fb04f6 0x279c127409f80f2 0x20406540a186b2) (w 0x130429d8543001e 0xd42cd809f14a2 0xc743228009001a 0x2be201836f01f6))) (q (q (w 0x116405cc14d11cd 0xe4400c863f0982 0x166c528853b0a86 0x191411b801303ee) (w 0xdbc03a80fb063a 0x4e05783590806 0x10ec49d866b09fd 0x2340b684c112c2)) (q (w 0x19140f38a51013e 0xdbc07d827b063a 0xb4c057835b080a 0xea42cd40138026) (w 0x4e20180750026 0x540d78291046d 0x12540c5815d0022 0x115423884730a86))))) (q (q (q (q (w 0x3ec0578013005e 0x100c1fe833d00ea 0x2cc3424013880a 0x23633c86730a86) (w 0x1fc11b81730e01 0x3ec41e8379086e 0x173400a80110016 0x1914324863f0bb2)) (q (w 0x14ec00b84c5063a 0x434286409f8a86 0x14fc07d817512c2 0xb0c28640af863a) (w 0x14fc07d8645015e 0xb041858900815f 0x5d41bc8437046e 0x2bc08c896102e6))) (q (q (w 0x20431f85cd0bb2 0x14ec2a180170c92 0x13142b984e909ce 0x19140058011002a) (w 0x72057c31d01f6 0x2a405580130c46 0x174c2ec8749097e 0xb4324863f0b9a)) (q (w 0x14ec29f827b001e 0xc7418c83790a86 0x200200ec64501f6 0x23c00e40b38722) (w 0x1a00ec4c10016 0x1d2400e857301d6 0x130431f85d30bb2 0x1914161853f04f6)))) (q (q (q (w 0xb4004800b01f6 0x3c324831d06f2 0x19e2003c5430a76 0x1d240ae81390352) (w 0x1e42e985d90306 0xc7407d86450c7e 0x76324853b0a7e 0x27f40d480a106d1)) (q (w 0x101435a80850306 0x23203cc649012a 0x12fa042c53b0a7e 0x11d404283fd0026) (w 0x192400e84d900f2 0x2c007802d000e 0x150c29d853f04f6 0x191407d843706f2))) (q (q (w 0x19ba009c31d0632 0x27c31f86850ba6 0x2d429f827b098a 0x191418e85430a76) (w 0x4e009870a803b 0x240203cc5b311cd 0x1e4046c6070c1e 0xde400e801303ee)) (q (w 0x2141ac8543016a 0x9ec29d853f08ea 0x4e18e83190c8a 0x87c3b784c50e15) (w 0x150c05a80130136 0x14ec322831d06f2 0x14ec32489f68027 0xb419a401d8a86)))))) (q (q (q (q (q (w 0x6b40c1896106d2 0x101404281a30352 0x191400e80130126 0xc741bc80fb04f6) (w 0x153c11c82048027 0x6fc21d89550cb2 0x21c4020800f074e 0xbb41eb80830822)) (q (w 0x14fc293815f0c92 0x7626085430a76 0x2043b780070e09 0x14ec13d801d016a) (w 0x2cc07d84370586 0x150c1bc80130982 0x2402003c645063a 0x17342ec82c104c6))) (q (q (w 0x258431f823702e6 0x46432480810ede 0x2c0088117002e 0x4c26080b3000e) (w 0x3ec3228379086e 0x1e2a1853b063a 0x2bc08c806f0109 0x3ec322811712c2)) (q (w 0x5d429f827b063a 0x3ec19c400b800e 0x46423a40138c8a 0x3ec08b896100fe) (w 0x150c29d853f063a 0x82a00ec00702ea 0x64319843b14b2 0x20400b80b5001e)))) (q (q (q (w 0x1be32481f88083 0x1fe18e836d15fd 0x20e07d86450a9a 0x1bc382895d0169) (w 0x1374009406f8082 0x7432483530016 0x20c0378015002e 0xc7429d85430082)) (q (w 0x6a005c64501f6 0x10ec009c70514de 0xa5c00b800f0032 0x150c29d831d0016) (w 0x23942de87e88017 0x74119807c803b 0x3ec1a98acf0812 0x2c31a84c50982))) (q (q (w 0x19ba037c645063a 0x172c34286710132 0xcf400e87470bd6 0x136c05a806f06da) (w 0x2c31c86350982 0x14fc29d8543000e 0x1e13d831d0c8a 0x27644e480350b59)) (q (w 0xff4326873304ae 0x1914274831d079e 0x1d8a005c00701f6 0x1be1b6801d9162) (w 0x10f203ec9fd0309 0x26c4e48083843e 0x193439989d90016 0x2e18e83cf07fa))))) (q (q (q (q (w 0x113c32282330b49 0x18d4262893b0c72 0x15a042c31d0c8a 0x258403881190aaa) (w 0x10e44de806102aa 0x13a42728297089e 0xc7407d8645010a 0x11c0094057800e)) (q (w 0x1bc02b80110012 0xa5c103863e8013 0xb6c147401189d2 0x1164100814d0b72) (w 0x13042a6858b0492 0x242c5821f0022 0x191403786750016 0xdb4003831d01f6))) (q (q (w 0x1b403a801c8013 0xbc22a84710916 0xd41a883cf000e 0xc74322800906a6) (w 0x1314008400b81f6 0x2c10f859d0dfa 0x3ec3228353000e 0x2e18e8009159e)) (q (w 0x612008c2330105 0x4e0e3897f0e7e 0x14c08f86ad0309 0x1314260850d0026) (w 0x33c03e813a8027 0xa40168013005f 0x4420483d9046e 0x130c1a98acf098a)))) (q (q (q (w 0xf3c00584e309d2 0x1c004864506a2 0x2d2009c0fb063a 0xbc22c80730172) (w 0x15cc1b28957026a 0x130c009804903e2 0x138c31a84c1098a 0x2b3c1e7800b09d2)) (q (w 0x1c004835106a6 0x1e07d8645063a 0x2637a89250a95 0x81401c80c90259) (w 0x15a43e9809d04b6 0xc7434e871f0d9e 0x20443fc87450e86 0x27c429881bf0a96))) (q (q (w 0x1fdc40283bf0012 0x27c416583df01a2 0x58a005c3bf0012 0x1544289838b052a) (w 0x254409b89eb0e32 0x66c15a869d0d8e 0x43c39d87450946 0x6fc00582ef0a96)) (q (w 0x244f882cb0a62 0x1c3c002400b877e 0x4dc04585c10e32 0x25442b4809d0daa) (w 0x128c0cd869d0e3e 0x152c08787450e86 0x27c41658531037e 0x2c14983bf0012)))))))) (q (q (q (q (q (q (q (w 0x2e11f8214800b 0x4e238847d0bfd 0x1a413a82e50539 0x1d14363869f00ce) (w 0x14c41d785e50cb6 0xdb438840298372 0xc84211402d863a 0x29d2017c4c10c7e)) (q (w 0xd629a88931376 0x1d0c069869b09ad 0x20a201cc5350caa 0x2dc4c04047803e) (w 0xfcc3c44053825e 0x192c32489a480af 0x236c00087a880c3 0x6d2033c0fb01da))) (q (q (w 0xdd4086832905ba 0x8fc35081b480d3 0x1c12036c375064e 0x2642037c6b3042e) (w 0x1c14038c7ef0d6e 0xd444b4803100de 0x1ce1b7831d069e 0x3c4070806d0e09)) (q (w 0x4c31140758696 0x12bc4c7866502b6 0x1cf40868563018a 0x85c11385e50e0a) (w 0x1d401e834d1022 0x1fbc0da808f0622 0xdbc18e815f1322 0x190c31780010f52)))) (q (q (q (w 0x4e19889030112 0x1a410b82270e09 0x16f43f7403d81da 0x3b41a6803d00d3) (w 0x22434280130f96 0xdbc2b0833100e6 0x4e43d80010f52 0x54086828b06c5)) (q (w 0x23e2039c36f063a 0x22203ac5bd0772 0x204203ec3310b7a 0x2644082858b0b46) (w 0x16343e586f50376 0xbe41a9870500ce 0x14b4039807500fa 0xc743f789011206))) (q (q (w 0x21ec00087a906de 0x99a033c013073e 0x23e41108083847a 0xf6a042c36f009a) (w 0x1bc01e810d131e 0x23e40428083068e 0x15843428311009a 0x6d402d836f0026)) (q (w 0x21ec00087a9063a 0x176c3b5401380ce 0xf6c4c78257017a 0x89c38284bd098a) (w 0x19141148221042e 0xf7201ec36d000e 0x1ea4026c0050012 0x240c01e835301ea))))) (q (q (q (q (w 0x191443d831d06da 0x4c46d80070f96 0x1400488ba80cf 0xe7c07a87a91206) (w 0x191418e834f06a6 0x240a002c0070f96 0x141b787a9009a 0x1c12002c0070f96)) (q (w 0x8cc10f87a900e6 0x144818991009a 0x1c3e580670fde 0x1643d801311b6) (w 0x31c07a857511b5 0x1cc32183b906a6 0xdbc18e82531322 0x2ab2009c531077e))) (q (q (w 0x102c3828a010016 0xdbc32183e90d66 0xc740da805b011e 0xb8c49484168017) (w 0x19e500806d07be 0xff401080510ce5 0xc0c042402187b6 0xbe41a6862b0042)) (q (w 0x19c002870501e2 0xc740da805b02be 0xefc29880130fde 0x21ec481836f0376) (w 0xf6c0ce8084800b 0x18bc4c780c50276 0x384205810d069a 0x2afc0af8785000a)))) (q (q (q (w 0xc740da805b06de 0x21ec48180130fde 0x1411480ca800b 0x240c43d80130fde) (w 0x51408a8508800b 0x6d4162805b05ba 0xdbc18e8785157e 0xd4a009c00701da)) (q (w 0x1cc03a831d00fa 0x1f2c07680130fde 0x162b0836f000a 0x236c02680070f95) (w 0x240c00287a90002 0x9b2002c90510f6 0x28a43944013847e 0xb411481290016))) (q (q (w 0x14478854d06da 0x2e48280070c8a 0x3d407480130e09 0xdb401e835301fa) (w 0x191400589910fde 0x239a005c905063a 0x241400288f104d6 0x236c43d80010f52)) (q (w 0x26443f740058016 0x38423b400b8772 0x1402b89048027 0x1bf405989048043) (w 0x139424983370232 0xc743c2835309ce 0x1304002864506d6 0xec0fe863e807b)))))) (q (q (q (q (q (w 0xc7448283f300c2 0x1c142608645000a 0x19e01e80fd01d2 0x19e03384490195) (w 0x23c447c820f0051 0x18424c853d0e8e 0x28040fe87ef0c7e 0x22643c183f30076)) (q (w 0x1ea41b5831d118a 0x1f2c26086450042 0x7ac063800504f6 0x241407e80e90e0a) (w 0x240c40880671456 0xf1c1e9834510ca 0xa601e80050c8a 0x124030c3f31209))) (q (q (w 0x19141b5831d069e 0x3f40748705000a 0xb2014c029007a 0x118447c8125018e) (w 0x41c45985bb0a9a 0x1a7438f84ff0ad2 0x25543a287430a9e 0x130432283b315e2)) (q (w 0x843d481b908b6 0x1413d87cb0a62 0xa6014850111e2 0x1241a880fd0e09) (w 0xf9c4f683c70096 0x1914002836b063a 0x21940148902807b 0x1b0c0384029807a)))) (q (q (q (w 0x54006810107aa 0x84014800506d6 0x840c087a8802b 0x240a01ec02911b6) (w 0x236c00a85e90302 0x5601087a90052 0x12c01880490e09 0x5443283e713da)) (q (w 0x2a00ac00506d6 0x2e0248705044e 0xc741b583530096 0x140308005002a) (w 0xc60308004802b 0xf1c01ec03d10c9 0x240c51c8a4d0f96 0x46a024c00506d6))) (q (q (w 0x78402589f500a2 0x1a244f088070852 0x17a407b803d06c6 0x90c38280490692) (w 0x8418e87851402 0x240c317862b0052 0xc4025803b002a 0x224034800506d6)) (q (w 0x12c0058331002a 0x239c002836b0062 0xa94167828c800b 0x5607e834c8017) (w 0xd341a7863b0161 0x16002884c8043 0xa6260850309c9 0x332018c0591591))))) (q (q (q (q (w 0xf62c38005800a 0x12024c60b0009 0x16cc002404b8b62 0x1862db800480a3) (w 0x12033c5b90009 0x163c0024069848e 0x1be302800480db 0x12038c6130009)) (q (w 0x90400240738492 0x1f62d7800480eb 0x12041c2450009 0x27bc00240858496) (w 0x22e3af80048113 0x12049ca6f0009 0x28b40024099941a 0x27652080048137))) (q (q (w 0x1204fc4210009 0x24cc002405d80ba 0x2be4c180048143 0x12058c3670009) (w 0x253c00240b384de 0x2e608e8004816b 0x1203bc0770009 0x36400240bd9572)) (q (w 0x32e57980048193 0x12066ca190009 0x1afc00240d18d9e 0x366577800481af) (w 0x1206ec76d0009 0x244c002403f807e 0x206040800481c7 0x12073c9d10009)))) (q (q (q (w 0x11e437786ab0082 0x1c54322843d08de 0x2a540008727003e 0x20c418e884e800b) (w 0x2a5404b4041803e 0x3ae54a8142812f 0x10f2077ca9508dd 0x2a5423d40f3952a)) (q (w 0x40654a847881ff 0x10e2081ca95087d 0x2a540454105952a 0x42654a88068117) (w 0x2ca011ca950045 0x2a540e440b3952a 0x43e54a84088217 0x11206eca9501b9))) (q (q (w 0x2a540174045952a 0x4654a8010805f 0x25a08bc4c10c7d 0xb440cf80a98152) (w 0x3d4014411b885a 0x4761ba80cc8053 0x12f4391832f0029 0x496024866e802b)) (q (w 0x16aa094c5030145 0x1e22095c36f063a 0x265c4de412d87be 0xfe22c803e825f) (w 0x842098c11511c5 0x4c41b2413380d2 0x20ac18e836f0266 0x19da098c849003e))))))) (q (q (q (q (q (q (w 0xdac4db83f309ea 0x212433e8049063a 0x20ac47b809311c6 0x69c47788f3003e) (w 0x1b403a80e28267 0x1fac034884881c7 0xdb41a941359272 0xdb41b04137863a)) (q (w 0x94c47b800307fa 0x7c415831f026a 0x4c43d2813310ee 0x1c00141358422) (w 0xdb41ed80148273 0x23dc00180e30272 0x235c09a89390fd6 0x23cc09988770002))) (q (q (w 0x7c41581310f4a 0x1a457380448007 0xc110831d06da 0xb62001c0871092) (w 0xc10840158652 0x190411280988007 0x38e33f8002810f 0xa098c5070005)) (q (w 0x19ec00141338a7e 0x4e629e8002826b 0xa09ec4b30005 0x1554001413f8aae) (w 0x50e2ac80028283 0xa0a3c5710005 0x141400141498972 0x53628080028297)))) (q (q (q (w 0xa0a8c5370005 0x72c00141538af2 0x5760ee800282ab 0xa0b0c57b0005) (w 0x160c00141638afe 0x5962b085468007 0x1a120b3c56103c9 0x158428641698ac2)) (q (w 0x5b62b0854482d7 0x14220b7c5610a91 0x11c402141718ac2 0x5ce09f89f88087) (w 0x2ae0b180ab02c1 0x4f609e813902c1 0x1304040803d025d 0x586114840a825f))) (q (q (w 0x344034841d04d1 0x5d618e8229142e 0x5de3c980010ff9 0x5e629085230c7d) (w 0x9a0bdc0690169 0xba013c0cb00d2 0xc7431f402f81ba 0x3761ea883c8197)) (q (w 0x5f6320858905c1 0x4ea0c0c0850075 0x1e6446c405580aa 0x17ac2f887348307) (w 0x190c34187de830b 0x28420c3c03d0452 0xc141344189877e 0x62e110836d00d2))))) (q (q (q (q (w 0x920c6c31d07e1 0x122c3b2402584a6 0xf432180af0c3e 0x612057c0490306) (w 0x1240578459061a 0x2be47081830126 0x60e2cf848b0c3d 0x51454f82d10151)) (q (w 0xcc1bd8031030e 0xf411485a50056 0x2bc46e402b8c86 0x190c1bd81608067) (w 0x23b418e83568153 0x2be1bd885300d2 0xc740348ae70165 0x284c5638a9c8167))) (q (q (w 0x214c1b688ed00d2 0x35a0b0c8811212 0xc7435e8127020e 0x6241ef80cc830b) (w 0xc741b681850dee 0x3ec3e880c7036e 0x44708645026e 0x214c0b080af0f5e)) (q (w 0x1a450988ec815f 0x2bc563885306da 0x140c17440af9216 0x35619180d482c3) (w 0x1ee40c807b0f6d 0x25a0c2c4c501e5 0x16320aac15d02aa 0x191403f415d8a6a)))) (q (q (q (w 0x16e02d809680ff 0xfe476803f11d1 0x35a0c4c645026d 0x45405840d7863a) (w 0x1a41ab40b1807e 0x63e01f863d06ea 0x1a4033863b06ad 0xdd406b88350cda)) (q (w 0x4540c784ff0162 0x10ea033c01f007e 0xdd44bd8a1300ba 0xfc08a806700d2) (w 0x190c2df88fe807f 0x2f420688b901b6 0x6343fa8111063a 0x44418e836306de))) (q (q (w 0x52c051405d86de 0x1492033c36f063a 0x53401740b182f2 0x36e0d28524805f) (w 0x44625e80fd0db9 0x1f4a0bbc03f02ed 0x200c0bb818d8b82 0x1b0c088843682ef)) (q (w 0x200a088c36d0c8a 0x4440c6418f8b76 0x5dc40487f71006 0xb450080228223) (w 0x634322831d06da 0x4441ed83fd0c9a 0x205c003818f101e 0x200c0bb88090fee)))))) (q (q (q (q (q (w 0x2545214023803e 0x28aa04ac11f0e7e 0x7340114111829a 0x7c3fb831d01a2) (w 0x67c04b402386be 0x46e08d842a823f 0x82011c0230ff1 0xf42d240218c86)) (q (w 0x5ce09a817282ef 0x636260814d09c9 0x18e426280110b41 0x9c034809e831f) (w 0x45406f8054804f 0x4040b6400d801a 0x1b4081405581de 0x27e00087a680db))) (q (q (w 0x6400780170875 0x1f5401e80e681bf 0x16ec2e0882d1062 0x3be41a88191042) (w 0x1e42080c5f30045 0x16ec2e087a702f6 0x1eac3d780490f3a 0x5b632281168207)) (q (w 0x4920bdc22f0045 0x60a0c8c135027e 0xc8410941838be2 0xce01988268327) (w 0x129a0cac10509cd 0x129c1a64197897a 0x1b0c4b4801a8333 0x65e0cb87028037)))) (q (q (q (w 0x8a4321804106a5 0x14a447d801f1062 0x10407680c08083 0x1041bd80c08083) (w 0x66e1b6884e8083 0x213a0cec01f1062 0x1eac00088dd000e 0x19140cb41a18082)) (q (w 0x28e20cbc19d11ba 0x37436184a7089a 0x30206ec3d5033a 0xf540604197832e) (w 0x20c20cbc4cf032e 0x65c43e801f0342 0x18c4068884e832f 0x2374000887d01ba))) (q (q (w 0x37602087ab032e 0x21f406e83f3109d 0x1eac0cb88dd0002 0xf6c48480c10082) (w 0x3762c8817e8083 0x1b410082a704d1 0x3f40748713047e 0x884427831d026e)) (q (w 0x7c41886450082 0x1eac01f884e8083 0x237443e806d8002 0x7c418819b0082) (w 0xdec19d801a8083 0x12f438981988037 0x446e819b0d86 0x7c418801b0f56))))) (q (q (q (q (w 0x191403688dc8037 0x10400f88310036 0x5d42af401b90fa 0x304427801b06ee) (w 0x1061fe80cc8037 0x2422036c04d10f9 0xc7c427836d0082 0x6e00d801f1062)) (q (w 0xf640114041829e 0x33611080228183 0x8a0a7c21b0045 0xa4c1ed417f879a) (w 0x6662fb8022832f 0xa320cdc293051d 0x17bc011419d8526 0x68e15b80228343))) (q (q (w 0x8a0d2c2930bf9 0x1b0401141a7948e 0x6ae4d880228353 0x8a0d7c49b0045) (w 0x114011404f809e 0x55e0ab8022808b 0x8a06ec0dd0045 0x2214011409d813a)) (q (w 0x28605080228363 0x8a043c0870045 0xa4c01241b38786 0x8e0c58022804b) (w 0x138204ac2930129 0x21e20c5c4950932 0x14390409f813e 0x6f600b800f036b)))) (q (q (q (w 0x1e5204fc09f11b1 0x70641c88450002 0x1fc20dec0190379 0x445541c78036) (w 0x2bc4c541c98f3a 0x4a057c01f106a 0x1640a2401386de 0x1436c41cb81e2)) (q (w 0x73607a80e901fa 0xc8439c41d3895a 0x7660a684ea83af 0x7320eec3b30cb1) (w 0x19140ab83810362 0x64e321819282af 0x15d2099c13313a5 0x24c0e341b18a5e))) (q (q (w 0x77e3f085bb0fda 0x1fca0f0c5030fd1 0x6ec1ef84150012 0xc743f4814b1416) (w 0x198c31341bb92c6 0x1fa40e3807d01aa 0x1f601e864303be 0x29403e823d0fd9)) (q (w 0x541b180b9014e 0x5618e810d0026 0xd5c00680730dc5 0x33c00a87e90172) (w 0xcc405781bb13a6 0x15c3eb400d863a 0x1f6c05787e90f22 0x192c0c188a4802b))))))))) (q (q (q (q (q (q (q (w 0x1243f686330c56 0x71c0b985bb0322 0x1f8405787e901c6 0x274c00a80d30362) (w 0xe7c3ed83d50fe6 0xdbc0068620802b 0x1e443eb84d3063a 0x16a202bc9bb0002)) (q (w 0x1fcc29a80570e82 0x28a02bc7e9002a 0x1f5c18e836f001a 0x1fa402b89d301da) (w 0x3600a80010f22 0x1f9c4e980070fad 0x1fa200ac0af001a 0x259c3c887d7025a))) (q (q (w 0x543f98009009a 0x1d1c0c588a48013 0x1fb401e812f132e 0x130404087e10b76) (w 0x53409f81d90aee 0x2400687e70c8a 0x103c00a815f032e 0x1f5c18e80af070a)) (q (w 0x45c3f440098fd2 0x1f6401e80af0c9a 0x1f9c32285bb0fda 0x243ec831f001a) (w 0x5343f440098fc2 0x2bc024821c80af 0x25542a787d7038e 0x7843c885310372)))) (q (q (q (w 0x5400487db0fe6 0x15c1cf800d0fce 0x228202bc00d0fce 0x4fc0b98125027a) (w 0x5bc1a284e480fb 0x60c260807d02fa 0x24c01e8459061a 0x57c00687e70c8a)) (q (w 0x1f6c33e8057002a 0x1f8415580490012 0x274a004c1c7015e 0x1341c087e7000e) (w 0x1e3c8840f0002 0x1c3ed836b0fad 0x274a003c0af0fe6 0x1b6c3ed400d81f6))) (q (q (w 0x1f6c00087e6802b 0x14c0c6812080af 0x21408f4053833e 0xba03ec36106c6) (w 0x214028402f8c8a 0x21609f80ae8103 0xbfa049c135015d 0x7c41388450046)) (q (w 0x943d040a38082 0x211405180af007e 0x39c422402585fe 0x1f9c012803d015e) (w 0x3ba012c0411342 0x11cc02140a3803e 0x46c1b140438c82 0x2e61b5831d0076))))) (q (q (q (q (w 0x2ba067c11708b1 0xf403c40e78282 0x3b6012887280f3 0x342005c1f30015) (w 0x190c01640d1863a 0x3ee321812a805b 0xa203fc0fd00fd 0xdc40ba40298c8a)) (q (w 0x47e1bd81ca8237 0x61a090c64303ad 0xdb4059412586f6 0x2fe08780be8167) (w 0x63a013c03f004d 0x1934057412b8c5e 0x4be32480ae825b 0x2ba09ac64b015d))) (q (q (w 0x198c057413f8cbe 0x5be33e80ae8283 0x2ba0b9c3fd015d 0xfcc05740498092) (w 0x1c603880ae82eb 0x2ba0c3c55d015d 0x1014057418b8ab6 0x64620180ae831f)) (q (w 0x2ba0cfc3f5015d 0x184405741b187ee 0x23604680ae8377 0x2ba071c0e3015d) (w 0x19c405741438286 0x75e33980ae8397 0x2ba0ecc66f015d 0x150c4e940af8cf2)))) (q (q (q (w 0x39607289d283bf 0x274a0f0c3d513a5 0x7544e941cf839e 0x3de07b89d283ab) (w 0x274a0e2c1c513a5 0x3044e941c38386 0x56e0af815a8183 0x5920acc15f02b1)) (q (w 0x57c0b3416582be 0x78e0af81e282cf 0xd20afc15f032d 0x30c1cb4035878a) (w 0x5cc05740c38c7e 0x21427c40af825a 0x1820cbc4c1029a 0x6b406d40618092))) (q (q (w 0x4bc06f804a81b7 0x57a06fc633026a 0xf406541ad82e6 0x4bc15841e58c86) (w 0x6f443841e7826a 0x7ae04981d883d3 0x67e0d8819f012d 0x6400b80f30329)) (q (w 0x4c407a8645001e 0x2140ec400f82a2 0xe0428002802f 0x732079c4df15c9) (w 0x85c1aa41958d86 0x23c0ac41b18642 0x5bc0e5408f873a 0x5bc21841ef8092)))))) (q (q (q (q (q (w 0x5c22c41f18626 0x18c44f141f38096 0xc8c0da82330c76 0x103c00080ed0642) (w 0xc742e380a30246 0x37c0f741b58146 0x72a0cfc049033e 0x22c43f641cb82ea)) (q (w 0xfe4006809e83df 0x27c0f681ee83eb 0x1bec1ee41ed881e 0x77428f874503d6) (w 0x124062886302b6 0x18ac31783df02e6 0x3844b48563021a 0x3340a7805d0de2))) (q (q (w 0xdbc0d9831d11f6 0x14d4207809f1096 0x31601288fd03da 0x1bc447281150179) (w 0x6cc062834d01c2 0x103c04f884b06de 0x5240a58002817b 0x259c04b809302aa)) (q (w 0x23943c483df0322 0x1d1437d802300ba 0x5fc29a886303ba 0x23ec42580bd0182) (w 0x23f42078025013e 0xdbc09488e48007 0x2b9c022402381ea 0xdb409b81cd047e)))) (q (q (q (w 0x1160668645063a 0xe0f780031096 0x73c04b819100f9 0x2f60c8836080fb) (w 0x31611382170de1 0x3860f7803f1095 0xdb40348a1311c9 0x7d44258189018a)) (q (w 0x7bc20780e1013e 0x38602688fc818b 0xc7407080230f4d 0xd8a011c0c51096) (w 0x26fc00b412982e6 0x2394260863f0ba6 0x19143d381b503ce 0x8c0a881390562))) (q (q (w 0x2394033884a8297 0x8e011814b01ea 0xa6011802911c9 0x26fc0eb813d03cd) (w 0x10541ef80e111f6 0x41c09386bd0dee 0x13040db83bb09f2 0x19c070814c80cf)) (q (w 0xa43d38003018e 0x3840c64067818a 0x1e9c011864500ce 0x212011c0c50052) (w 0x1e9c062802301c2 0x1fb2011c8e50052 0x239401f8789076a 0x1bec425840f013e))))) (q (q (q (q (w 0x14d41dd86590e8a 0x314011802511fa 0x5d405c40038006 0x5d406881ee8047) (w 0xe00188791096 0x189c1548149033d 0x4b40eb40258092 0x17e052805e8053)) (q (w 0xe001801f1059 0xc3c012c0e30049 0x1ac08a819680cf 0x1bc00b4047808e) (w 0x2ac0f14017825e 0x4d40a880db02c6 0x53409e801703d2 0x5e04281970982))) (q (q (w 0x6f2007c139001d 0x182037c135025e 0x90c05e406180d2 0x27e17e800280d3) (w 0x29600e803f0b8d 0x294055c5bb0391 0x76205cc09f0006 0x54c0a3812f0376)) (q (w 0x13940a2800f02aa 0xdec07a810f0dbe 0x2e4098801d0c8a 0xc07c80b9008e) (w 0x11e0d680d0801f 0xdb43228195086d 0x11640308846817b 0x1914006818d0036)))) (q (q (q (w 0x2e400e81330146 0x19140e9813680c3 0x5c09180cd108e 0x48c051801b0126) (w 0x7441ef80d0818b 0x24c00b80c7908e 0x3142f280a30036 0x7403083bf036e)) (q (w 0x3c09180030172 0x634475400f813e 0x5e3228133001a 0x2f400b80470089) (w 0x7c007883310a2 0x3e05c809f003a 0x2140cb805302c5 0x4b42174017829a))) (q (q (w 0x19c2af4045878e 0xd52007c00f003a 0x1e52023c1b10592 0x70c04b40538206) (w 0x46406b4061839e 0x2fc10b816b000a 0x6d41b6807f0312 0x342dd879d107e)) (q (w 0x6fc06340058156 0x28a029c3bd00a6 0xc04f80a5000a 0x16a002c01d001e) (w 0x2cc08e8069031e 0x742e3837b063a 0x1343ce405b8146 0x6c02d85bb116e))))))) (q (q (q (q (q (q (w 0x3c002801d0006 0x3dc07f4005813e 0x72c41f400f81ca 0x1f8200dc04902de) (w 0x6c06f82a9061e 0x71c024816f0b76 0xc2de8003000a 0x160c381588007)) (q (w 0x1c5a00dc1df1195 0x60404b401d839a 0x16e0e281d501d6 0x404043809d0fa9) (w 0x12bc56540678006 0x2b401286270bbe 0x1240b7819f0626 0xf4021807b078a))) (q (q (w 0x9600181c700ce 0x93422c818b02f9 0x14402581d90122 0x1240b7819f01be) (w 0x146001803d0086 0x190418f812d022d 0x213a033c003007a 0x96012825300a2)) (q (w 0x190400680c11295 0xd52028c00302f6 0x27941148047036a 0x11e001803d0c82) (w 0x3409180c100a2 0x14c037811680a3 0x177c22488390d56 0x279411480990b4a)))) (q (q (q (w 0xc091803d0c82 0x2340d240538fae 0x169402584490092 0xf432082290132) (w 0x11643eb80698006 0x19040298133031a 0x18240018051001a 0xa7c090810480a7)) (q (w 0x13c0f481350986 0x19044f280a1035e 0x13e001817b007a 0x1f6c00481b502ad) (w 0x27402789950246 0x20e2027c0030246 0x4fc06c404d809a 0x3cc082802f002e))) (q (q (w 0x19c0af804701d2 0x1a42d284590892 0xf432089e50452 0x1343eb80030246) (w 0x3bc029804f0c12 0x130c0584017804a 0x190409a80e702a2 0x33c02540258006)) (q (w 0x1904024804301be 0x241c017c003007a 0x5e00b88508087 0xc8422c81610875) (w 0xbc025863d0646 0x104001803d0092 0x5e00b88190f2a 0xc00484bd0719))))) (q (q (q (q (w 0x1904004896d008f 0xa026c00306d6 0x190c001404f8c82 0x1a6114800280a7) (w 0xa037c44f0005 0x87c001407b8332 0x216119800280ff 0xa043c5a50005)) (q (w 0x285c00140918342 0x2863a38002813f 0xa052c76f0005 0x8ac00140ab93ae) (w 0x2c635b8002815b 0xa059c9bd0005 0xb400140b9871a 0x460088002805b))) (q (q (w 0xa04ec09d0005 0xf400140218042 0x26604c8002807b 0xa05ac0b50005) (w 0x3ec00140bd8236 0xc60188002817f 0xa060c1250005 0x60c00140a98152)) (q (w 0xae0158002818b 0xa063c12b0005 0x9c00140cd82ee 0x33e0d48002804f) (w 0xa068c17b0005 0x1e400140d78326 0xe0f2800280f3 0xbc05e89950099)))) (q (q (q (w 0x13600b80ef063a 0xd3a003c36d000d 0x1c01380470012 0x72003c31d009e) (w 0x1ec050401d81d2 0x292023c0b303d2 0x11c048812f018e 0x344028806d004a)) (q (w 0x14618e802f007a 0x2ca003c995000d 0x13c00184e9025e 0x1bc02780cc80db) (w 0x1b426281850022 0xc74012800d0266 0x23c031400d807a 0x12740648037033a))) (q (q (w 0x562008c1e9012a 0x2343b880af0286 0x31c0c2806f0022 0x19c0b980cb098a) (w 0xb41aa815f025a 0xf418e8025009e 0x3f400e400d801a 0x4bc09c81e88023)) (q (w 0x2140c2800300da 0x1440038025001a 0x4418e802f007a 0x3618e802f0f56) (w 0x13c09a84c30195 0x3740234011807a 0xb44ca8008803b 0x9618e802f01ae)))))) (q (q (q (q (q (w 0x26a013c36d004d 0x66c09681731262 0x1dc03c833f00e2 0x6405981390222) (w 0x1fc1008011009e 0x6618e8073007a 0x4bc046816d00f1 0xbc00380250032)) (q (w 0x4403f8073003a 0x1e006803d063a 0x4b4097815f0035 0x1fc0c2800300da) (w 0xdbc11d82f701a2 0x4400380f5017e 0x10c18e804f005e 0x5c077831d009a))) (q (q (w 0x20c05a4007803e 0x14c0348098801b 0x424089813a8023 0x3c4018805902e2) (w 0x21c0858105023e 0x2a4034808300ea 0x14c003803d0182 0x6604e8040802f)) (q (w 0x412006c0710019 0x2ac0588323015a 0x6e1bb8053013e 0x211442880390f29) (w 0x177c220801b03c2 0x1a40088017010e 0x14c003803d06ee 0x70200bc91500d6)))) (q (q (q (w 0x13c4025401b800e 0x1841a6813b0c36 0xf4043849507f2 0x57c0d1401d80a6) (w 0x743598021063e 0xac02c803102e2 0x3040548075020a 0x21c008800706f6)) (q (w 0x6c029803d00d2 0x24540358017001a 0x12404981f2801b 0x31406f4011807a) (w 0x18ac01e80490126 0x34008c0410022 0xf40388080801b 0x6e02b8790802f))) (q (q (w 0x19200ec053004d 0x2c05c8055008a 0x214072800f01c6 0x253401180b10852) (w 0x78402d817512da 0x2e029800706d6 0x3b400a80010205 0x28c00e800b000e)) (q (w 0x5043134001801a 0x116402f80a701aa 0x10ec086801306c6 0x12400b804b012e) (w 0xf402e807d0082 0xfc05f836f063a 0x41fc82f700fe 0x60518053001a))))) (q (q (q (w 0x2437180b71299 0x2144b6400b80a6 0x2602980090016 0xcc4019816f1329) (w 0x6e40ae8a5e8017 0x1c005810301a6 0x2408380cf078a 0x5d41b1803b00e6)) (q (w 0x4400e831d06d6 0x3b401a81028013 0xa2005c009000e 0x30c05d8179000a) (w 0x5fc0d381ab02d2 0xc005809d01a2 0x59c0328173025a 0xc74029803d02ca))) (q (q (w 0x7400080090036 0x44003800d0146 0x34051801d1356 0x5d40f880408007) (w 0xdbc18e808b03b6 0x25a4094815e800b 0xdbc18e8053021a 0x22421d804a800f)) (q (w 0x1c020803d0092 0xc00280bf0032 0x680a30002 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h44 h56 h58 h60 h64 h100 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,Z859,Z1595,(R Z2805 u126 126)⟩,⟨⟨(R u7 Z306 7),(R Z4078 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,(R u37 Z1906 37),Z3310⟩,⟨⟨Z488,(R (R Z4158 u51 51) u56 56),Z488,Z488⟩,Z1219,Z2250,Z3641⟩,⟨Z698,(R Z1445 u124 124),Z2485,Z3928⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,Z1638,(R Z2907 u116 116)⟩,⟨⟨(R u71 Z364 71),(R Z4100 u126 126),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1101,(R u37 (R u7 Z1962 7) 37),Z3352⟩,⟨Z544,(R u121 Z1270 121),(R u101 Z2320 101),Z3763⟩,⟨(R u71 Z739 71),Z1501,(R Z2589 u116 116),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4039 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,Z1712,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z428 65),Z4120,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1126,(R u121 Z2093 121),Z3439⟩,⟨Z596,Z1328,Z2370,Z3876⟩,⟨Z778,Z1518,(R u60 (R u52 Z2667 52) 60),Z3969⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4058,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1001,(R u52 Z1837 52),Z3240⟩,⟨⟨Z469,(R Z4139 u63 63),Z469,Z469⟩,(R u71 Z1175 71),Z2164,Z3570⟩,⟨Z675,(R Z1389 u123 123),Z2435,Z3909⟩,⟨Z804,Z1555,Z2758,(R Z3987 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,Z1603,Z2836⟩,⟨⟨(R u7 Z316 7),Z4084,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1067,(R u37 Z1913 37),Z3319⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4164 u56 56) u63 63),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1223,(R (R Z2270 u100 100) u124 124),Z3666⟩,⟨Z702,(R (R Z1470 u25 25) u61 61),(R u121 Z2519 121),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u43 43),(R u65 Z64 65),(R u65 Z64 65)⟩,Z905,Z1653,(R Z2911 u116 116)⟩,⟨⟨(R u71 Z368 71),(R Z4104 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1105,(R u101 (R u71 Z1997 71) 101),Z3382⟩,⟨(R (R Z570 u28 28) u44 44),(R u121 Z1277 121),Z2332,Z3810⟩,⟨(R u71 Z746 71),Z1505,(R Z2593 u116 116),(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z141,(R Z4043 u27 27),Z141,Z141⟩,Z958,Z1755,(R u121 Z3142 121)⟩,⟨⟨Z441,(R Z4124 u56 56),Z441,Z441⟩,(R u7 Z1132 7),(R u121 Z2106 121),Z3477⟩,⟨Z602,Z1333,(R Z2379 u126 126),Z3896⟩,⟨Z790,Z1528,(R (R Z2722 u49 49) u61 61),Z3974⟩⟩,⟨⟨⟨Z264,(R Z4063 u126 126),Z264,Z264⟩,(R Z1018 u116 116),(R u37 Z1880 37),Z3252⟩,⟨⟨Z476,(R (R Z4143 u43 43) u56 56),Z476,Z476⟩,Z1187,Z2168,Z3609⟩,⟨Z680,(R Z1393 u123 123),(R (R Z2461 u44 44) u64 64),Z3913⟩,⟨Z810,Z1581,(R Z2776 u56 56),(R Z3991 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4012 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,Z1614,Z2847⟩,⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R u101 Z1935 101),Z3326⟩,⟨Z525,Z1227,(R u37 Z2285 37),Z3708⟩,⟨(R u7 Z710 7),Z1489,(R u121 Z2532 121),Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z1657,(R u121 Z2934 121)⟩,⟨⟨Z387,(R Z4108 u100 100),Z387,Z387⟩,Z1112,(R Z2034 u56 56),Z3424⟩,⟨Z578,Z1288,Z2345,Z3823⟩,⟨Z758,Z1509,(R (R Z2641 u116 116) u123 123),Z3960⟩⟩,⟨⟨⟨Z161,(R (R Z4048 u27 27) u126 126),Z161,Z161⟩,Z969,(R Z1759 u100 100),(R u121 Z3150 121)⟩,⟨⟨Z452,(R Z4130 u63 63),Z452,Z452⟩,(R u71 Z1161 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3528⟩,⟨Z628,Z1337,(R (R Z2408 u43 43) u63 63),Z3900⟩,⟨Z796,Z1534,(R u101 Z2736 101),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,(R Z1022 u116 116),(R u101 Z1891 101),(R Z3259 u123 123)⟩,⟨⟨Z480,(R Z4148 u51 51),Z480,Z480⟩,Z1199,Z2205,Z3613⟩,⟨Z685,Z1425,Z2465,Z3919⟩,⟨(R u65 Z840 65),Z1585,Z2791,(R Z3995 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4017 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,(R (R Z1631 u28 28) u64 64),Z2887⟩,⟨⟨Z334,(R Z4093 u51 51),Z334,Z334⟩,Z1089,(R u101 Z1939 101),Z3333⟩,⟨Z535,Z1233,(R u101 Z2310 101),Z3754⟩,⟨(R u7 Z723 7),Z1497,(R u52 Z2554 52),Z3945⟩⟩,⟨⟨⟨Z88,(R Z4035 u27 27),Z88,Z88⟩,Z914,(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4113 u63 63) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1121,Z2057,Z3432⟩,⟨Z591,(R (R Z1313 u25 25) u58 58),Z2359,Z3868⟩,⟨Z771,Z1513,(R Z2646 u123 123),Z3964⟩⟩,⟨⟨⟨Z181,(R Z4053 u100 100),Z181,Z181⟩,(R u52 Z986 52),(R Z1813 u100 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z456,Z4134,Z456,Z456⟩,(R u71 Z1169 71),Z2144,Z3563⟩,⟨(R Z647 u69 69),Z1372,Z2418,Z3904⟩,⟨Z800,Z1543,(R u101 Z2745 101),Z3983⟩⟩,⟨⟨⟨Z293,Z4073,Z293,Z293⟩,Z1032,(R u101 Z1898 101),(R Z3263 u123 123)⟩,⟨⟨Z484,(R Z4153 u51 51),Z484,Z484⟩,Z1212,(R Z2219 u123 123),Z3618⟩,⟨Z691,Z1432,Z2477,(R Z3924 u43 43)⟩,⟨(R u65 Z849 65),Z1590,(R Z2800 u126 126),(R Z4000 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4005 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,Z864,Z1597,(R (R (R Z2831 u51 51) u56 56) u63 63)⟩,⟨⟨(R u7 Z311 7),(R Z4079 u100 100),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1056,(R u37 Z1910 37),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z490,(R (R Z4160 u51 51) u126 126),Z490,Z490⟩,Z1220,Z2253,Z3661⟩,⟨Z699,(R Z1446 u124 124),Z2486,(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,Z1639,(R Z2908 u116 116)⟩,⟨⟨(R u71 Z365 71),(R Z4101 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1102,(R u37 (R u7 Z1973 7) 37),Z3372⟩,⟨Z546,(R u121 Z1271 121),(R u101 Z2322 101),Z3795⟩,⟨(R u71 Z740 71),Z1502,(R Z2590 u116 116),(R Z3952 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4040 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z948,Z1726,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z431 65),Z4121,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1127,(R u121 Z2096 121),Z3443⟩,⟨Z597,Z1330,Z2373,Z3878⟩,⟨Z785,Z1519,(R (R u52 (R Z2670 u51 51) 52) u56 56),Z3971⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4059,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1002,(R u37 Z1873 37),Z3241⟩,⟨⟨Z470,(R Z4140 u43 43),Z470,Z470⟩,Z1182,Z2165,Z3589⟩,⟨Z676,(R Z1390 u123 123),(R (R Z2456 u44 44) u64 64),Z3910⟩,⟨Z805,Z1556,Z2762,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4009 u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,Z1604,Z2837⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4086,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1070 u69 69),(R u101 Z1932 101),Z3321⟩,⟨⟨Z520,(R (R Z4167 u63 63) u126 126),Z520,Z520⟩,Z1224,(R (R Z2273 u100 100) u124 124),Z3668⟩,⟨Z703,(R (R Z1472 u25 25) u61 61),(R u121 Z2523 121),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,Z906,Z1654,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z369 71),(R Z4105 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1107,(R u101 (R u71 Z1999 71) 101),Z3384⟩,⟨(R (R Z571 u28 28) u44 44),(R u121 Z1279 121),Z2335,Z3813⟩,⟨(R u71 Z748 71),Z1506,Z2632,(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z155,(R Z4044 u27 27),Z155,Z155⟩,Z961,Z1756,(R u121 Z3143 121)⟩,⟨⟨Z443,(R Z4125 u56 56),Z443,Z443⟩,(R u7 Z1137 7),(R u121 Z2109 121),Z3481⟩,⟨Z605,Z1334,(R Z2380 u126 126),Z3897⟩,⟨Z791,Z1529,(R u101 Z2729 101),(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4064 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1019 u116 116),(R u37 (R Z1888 u5 5) 37),Z3253⟩,⟨⟨Z477,(R (R Z4145 u43 43) u126 126),Z477,Z477⟩,Z1193,Z2169,Z3610⟩,⟨Z681,Z1421,Z2462,Z3914⟩,⟨Z811,Z1582,Z2780,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4013 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,(R (R Z1628 u28 28) u64 64),Z2850⟩,⟨⟨(R u71 Z327 71),Z4090,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u101 Z1936 101),Z3327⟩,⟨Z526,Z1228,(R u37 Z2291 37),Z3710⟩,⟨(R u7 Z716 7),Z1494,Z2537,Z3941⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,Z1658,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4109 u51 51) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1113,Z2051,Z3425⟩,⟨Z579,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2346,Z3854⟩,⟨Z764,Z1510,(R (R Z2642 u116 116) u123 123),Z3961⟩⟩,⟨⟨⟨Z164,(R (R Z4049 u27 27) u63 63),Z164,Z164⟩,Z970,(R Z1760 u100 100),(R Z3155 u126 126)⟩,⟨⟨Z453,(R Z4131 u63 63),Z453,Z453⟩,(R u71 Z1163 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3534⟩,⟨Z631,Z1338,Z2409,Z3901⟩,⟨Z797,Z1537,(R u101 Z2738 101),Z3980⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,Z1023,(R u101 Z1892 101),(R Z3260 u123 123)⟩,⟨⟨Z481,(R Z4149 u56 56),Z481,Z481⟩,(R Z1205 u56 56),Z2211,Z3614⟩,⟨Z687,Z1426,Z2472,Z3920⟩,⟨(R u65 Z843 65),Z1586,Z2792,(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z895,(R (R Z1632 u28 28) u64 64),Z2889⟩,⟨⟨(R u7 Z340 7),(R Z4094 u51 51),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1097,(R u101 Z1940 101),Z3337⟩,⟨Z538,Z1234,(R u101 Z2311 101),Z3756⟩,⟨(R u7 Z725 7),Z1498,(R u52 Z2557 52),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4036 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z915,(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z422 65),Z4115,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1123,(R Z2058 u100 100),Z3433⟩,⟨Z593,(R (R Z1314 u28 28) u58 58),Z2362,Z3873⟩,⟨Z774,Z1514,(R u60 (R u52 Z2661 52) 60),Z3965⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,(R u52 Z989 52),(R Z1814 u100 100),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z459,(R Z4135 u51 51),Z459,Z459⟩,(R u71 Z1171 71),Z2148,Z3564⟩,⟨(R Z649 u69 69),Z1373,Z2420,(R Z3905 u27 27)⟩,⟨Z801,(R Z1550 u126 126),(R u101 Z2746 101),Z3984⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4074 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u101 Z1899 101),Z3298⟩,⟨⟨Z485,(R Z4154 u56 56),Z485,Z485⟩,Z1213,(R Z2220 u123 123),Z3619⟩,⟨Z694,Z1434,Z2482,Z3925⟩,⟨(R u65 Z851 65),Z1591,(R Z2801 u126 126),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4006,(R u1 Z10 1),(R u1 Z10 1)⟩,Z865,Z1598,Z2833⟩,⟨⟨(R u7 Z312 7),(R Z4080 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1058,(R u37 Z1911 37),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z491,(R (R Z4161 u51 51) u63 63),Z491,Z491⟩,Z1221,Z2256,Z3663⟩,⟨Z700,Z1447,Z2487,(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1649,Z2909⟩,⟨⟨(R u71 Z366 71),(R Z4102 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1103,(R u37 (R u7 Z1974 7) 37),Z3373⟩,⟨(R Z568 u44 44),(R u121 Z1274 121),Z2325,Z3799⟩,⟨(R u71 Z742 71),Z1503,(R Z2591 u116 116),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4041 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,Z1727,(R u121 Z2982 121)⟩,⟨⟨Z436,(R Z4122 u51 51),Z436,Z436⟩,Z1128,(R u121 Z2100 121),Z3449⟩,⟨Z598,Z1331,(R Z2376 u126 126),Z3879⟩,⟨Z787,Z1520,Z2700,(R Z3972 u43 43)⟩⟩,⟨⟨⟨Z247,(R Z4060 u51 51),Z247,Z247⟩,Z1004,(R u37 Z1875 37),Z3246⟩,⟨⟨Z472,(R Z4141 u43 43),Z472,Z472⟩,Z1183,Z2166,Z3593⟩,⟨Z678,(R Z1391 u123 123),(R (R Z2458 u44 44) u64 64),Z3911⟩,⟨Z807,(R (R Z1579 u27 27) u63 63),Z2771,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,Z875,Z1605,Z2841⟩,⟨⟨(R u71 Z319 71),(R Z4087 u43 43),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),(R u101 Z1933 101),Z3322⟩,⟨Z522,Z1225,(R (R Z2274 u100 100) u124 124),Z3670⟩,⟨Z704,Z1475,(R u121 Z2525 121),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,Z1655,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4106 u43 43) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1108,(R u101 (R u71 Z2000 71) 101),Z3386⟩,⟨(R (R Z572 u28 28) u44 44),(R u121 Z1280 121),Z2341,Z3820⟩,⟨(R u71 Z749 71),Z1507,Z2636,(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z158,(R (R Z4045 u27 27) u51 51),Z158,Z158⟩,Z964,Z1757,(R u121 Z3144 121)⟩,⟨⟨Z444,(R Z4128 u126 126),Z444,Z444⟩,(R u7 Z1143 7),Z2112,Z3505⟩,⟨(R Z621 u5 5),Z1335,(R Z2381 u126 126),Z3898⟩,⟨Z794,Z1531,(R u101 Z2732 101),(R Z3976 u56 56)⟩⟩,⟨⟨⟨Z284,Z4066,Z284,Z284⟩,(R Z1020 u116 116),(R u101 Z1889 101),Z3257⟩,⟨⟨Z478,(R (R Z4146 u43 43) u63 63),Z478,Z478⟩,Z1194,Z2198,Z3611⟩,⟨Z682,Z1422,Z2463,(R Z3915 u100 100)⟩,⟨(R u1 Z817 1),Z1583,Z2783,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4015 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R (R Z1629 u28 28) u64 64),Z2855⟩,⟨⟨(R u71 Z330 71),Z4091,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1079,(R u101 Z1937 101),Z3328⟩,⟨Z529,Z1229,(R (R Z2299 u41 41) u61 61),Z3713⟩,⟨(R u7 Z719 7),Z1495,Z2541,(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4033 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,Z911,Z1659,(R u121 Z2940 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R Z4110 u56 56) u100 100),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1114,Z2052,Z3427⟩,⟨Z581,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2348,Z3861⟩,⟨Z768,Z1511,(R (R Z2644 u116 116) u123 123),Z3962⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R u52 Z980 52),(R Z1761 u100 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z454,(R Z4132 u43 43),Z454,Z454⟩,(R u71 Z1165 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3545⟩,⟨Z632,Z1339,Z2411,Z3902⟩,⟨Z798,Z1538,(R u101 Z2740 101),Z3981⟩⟩,⟨⟨⟨Z290,(R Z4071 u43 43),Z290,Z290⟩,Z1025,(R u101 Z1895 101),Z3261⟩,⟨⟨Z482,(R Z4151 u126 126),Z482,Z482⟩,Z1209,Z2214,Z3615⟩,⟨Z688,Z1428,Z2473,Z3922⟩,⟨(R u65 Z845 65),Z1588,Z2795,(R Z3998 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1634,Z2899⟩,⟨⟨(R u7 Z344 7),(R Z4095 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1098,(R u101 Z1941 101),Z3339⟩,⟨Z540,(R u121 Z1265 121),(R u101 Z2316 101),Z3759⟩,⟨(R u71 Z733 71),Z1499,Z2577,(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4037 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z942 u27 27) u51 51),(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),(R Z4116 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,(R Z2059 u100 100),Z3434⟩,⟨Z594,Z1325,Z2366,Z3874⟩,⟨Z775,Z1515,(R u60 (R u52 Z2662 52) 60),Z3967⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4056,(R Z189 u100 100),(R Z189 u100 100)⟩,Z997,(R u52 Z1830 52),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z460,(R Z4136 u56 56),Z460,Z460⟩,(R u71 Z1172 71),Z2154,Z3566⟩,⟨(R Z651 u69 69),Z1384,Z2427,(R Z3906 u27 27)⟩,⟨Z802,(R Z1551 u126 126),Z2748,Z3985⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4075 u56 56),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u101 Z1901 101),Z3299⟩,⟨⟨Z486,(R Z4156 u126 126),Z486,Z486⟩,Z1215,(R Z2221 u123 123),Z3620⟩,⟨Z696,Z1437,Z2483,Z3926⟩,⟨(R u65 Z853 65),Z1592,(R Z2803 u126 126),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z866,Z1600,Z2834⟩,⟨⟨(R u7 Z315 7),Z4083,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,(R u37 Z1912 37),Z3318⟩,⟨⟨Z493,(R (R Z4163 u56 56) u126 126),Z493,Z493⟩,Z1222,Z2262,Z3665⟩,⟨Z701,(R (R Z1469 u25 25) u61 61),(R u121 Z2516 121),(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z904,Z1651,(R Z2910 u116 116)⟩,⟨⟨(R u71 Z367 71),(R Z4103 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1104,(R u101 (R u71 Z1988 71) 101),Z3380⟩,⟨(R (R Z569 u28 28) u44 44),(R u121 Z1276 121),Z2329,Z3801⟩,⟨(R u71 Z745 71),Z1504,Z2592,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4042 u27 27) u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,Z1735,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z440,(R Z4123 u51 51),Z440,Z440⟩,Z1129,(R u121 Z2102 121),Z3458⟩,⟨Z599,Z1332,(R Z2378 u126 126),Z3881⟩,⟨Z788,Z1527,(R u37 Z2710 37),Z3973⟩⟩,⟨⟨⟨Z261,(R Z4061 u56 56),Z261,Z261⟩,Z1017,(R u37 Z1879 37),Z3251⟩,⟨⟨Z473,(R (R Z4142 u43 43) u51 51),Z473,Z473⟩,Z1184,Z2167,Z3608⟩,⟨Z679,(R Z1392 u123 123),(R (R Z2460 u44 44) u64 64),Z3912⟩,⟨Z809,Z1580,Z2773,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4011,(R u65 Z23 65),(R u65 Z23 65)⟩,Z877,Z1606,Z2843⟩,⟨⟨(R u71 Z320 71),(R Z4088 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1073 u69 69),(R u101 Z1934 101),Z3324⟩,⟨Z523,Z1226,(R (R Z2275 u100 100) u124 124),Z3689⟩,⟨(R u7 Z707 7),Z1487,(R u121 Z2529 121),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4029 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,Z1656,(R u121 Z2933 121)⟩,⟨⟨Z386,(R Z4107 u100 100),Z386,Z386⟩,Z1109,Z2011,Z3403⟩,⟨Z573,Z1282,Z2342,Z3821⟩,⟨Z754,Z1508,Z2639,(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z159,(R (R Z4046 u27 27) u56 56),Z159,Z159⟩,Z966,Z1758,(R u121 Z3149 121)⟩,⟨⟨Z450,(R Z4129 u126 126),Z450,Z450⟩,(R u71 Z1158 71),Z2117,Z3506⟩,⟨Z626,Z1336,Z2382,Z3899⟩,⟨Z795,Z1532,(R u101 Z2734 101),(R Z3978 u126 126)⟩⟩,⟨⟨⟨Z285,(R Z4067 u100 100),Z285,Z285⟩,(R Z1021 u116 116),(R u101 Z1890 101),(R Z3258 u123 123)⟩,⟨⟨Z479,Z4147,Z479,Z479⟩,Z1196,Z2201,Z3612⟩,⟨Z683,Z1423,Z2464,(R Z3916 u100 100)⟩,⟨(R (R Z833 u25 25) u49 49),Z1584,Z2786,(R Z3994 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4016 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,(R Z1630 u64 64),Z2856⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4092,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,(R u101 Z1938 101),Z3331⟩,⟨Z531,Z1230,(R u101 Z2304 101),Z3739⟩,⟨(R u7 Z722 7),Z1496,(R u52 Z2553 52),Z3944⟩⟩,⟨⟨⟨Z87,(R Z4034 u27 27),Z87,Z87⟩,Z913,(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4112 u100 100) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1117,Z2053,Z3428⟩,⟨Z588,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2356,Z3866⟩,⟨Z770,Z1512,(R (R Z2645 u116 116) u123 123),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,(R u52 Z983 52),(R Z1762 u100 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,(R u71 Z1167 71),(R (R Z2143 u44 44) u58 58),Z3548⟩,⟨Z635,Z1340,Z2414,Z3903⟩,⟨Z799,Z1540,(R u101 Z2742 101),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z291,Z4072,Z291,Z291⟩,Z1028,(R u101 Z1896 101),(R Z3262 u123 123)⟩,⟨⟨Z483,(R Z4152 u63 63),Z483,Z483⟩,Z1210,(R Z2217 u123 123),Z3616⟩,⟨Z689,Z1431,Z2476,(R Z3923 u43 43)⟩,⟨(R u65 Z847 65),Z1589,Z2798,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1637,(R Z2906 u116 116)⟩,⟨⟨(R u71 Z362 71),(R Z4096 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1100,Z1957,Z3351⟩,⟨Z541,(R u121 Z1268 121),(R u101 Z2317 101),Z3762⟩,⟨(R u71 Z736 71),Z1500,(R Z2588 u116 116),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4038 u27 27) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,(R u101 (R u65 Z1704 65) 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z427 65),Z4118,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1125,(R Z2060 u100 100),Z3437⟩,⟨Z595,Z1326,Z2368,Z3875⟩,⟨Z777,Z1516,(R u52 Z2663 52),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4057 u43 43),(R Z190 u100 100),(R Z190 u100 100)⟩,Z999,(R u52 Z1834 52),Z3239⟩,⟨⟨Z467,(R Z4138 u126 126),Z467,Z467⟩,(R u71 Z1174 71),Z2161,Z3569⟩,⟨Z652,Z1388,Z2430,Z3908⟩,⟨Z803,Z1553,Z2753,Z3986⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4077 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,(R u101 (R Z1904 u69 69) 101),Z3300⟩,⟨⟨Z487,(R Z4157 u63 63),Z487,Z487⟩,Z1217,(R Z2222 u123 123),Z3635⟩,⟨Z697,(R Z1444 u124 124),Z2484,Z3927⟩,⟨(R u65 Z856 65),Z1594,(R Z2804 u126 126),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
