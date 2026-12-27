import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (lf 57349) (lf 7181131819) (lf 1826911) (lf 3342673)) (node (lf 630797) (lf 833265998702641304) (lf 16712016073) (lf 11275395112)) (node (lf 84023517438318590189256710) (lf 8486466157489704943750) (lf 696373) (lf 126455917625396)) (node (lf 6509830161) (lf 12544200349672429617172) (lf 3227927) (lf 16643981391))) (node (node (lf 872488965) (lf 11745452199) (lf 12986944728738600517664) (lf 3342687)) (node (lf 927837191354318982) (lf 1564735) (lf 8389501035) (lf 15435874311)) (node (lf 88520954912905) (lf 1695949) (lf 141304224653501) (lf 138550679928886)) (node (lf 3557105701) (lf 53332287348821) (lf 3359007) (lf 131956428636256))) (node (node (lf 73735) (lf 97318457376912) (lf 15839592644) (lf 3285391)) (node (lf 10403094675) (lf 105015844192414) (lf 7584211047) (lf 116558433779736)) (node (lf 119859250970779) (lf 14027432133) (lf 141303956250849) (lf 14227767363)) (node (lf 56628540203047) (lf 53332287234073) (lf 3359031) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 170428463505446) (lf 66527500755017) (lf 3187075)) (node (lf 99516071190661) (lf 46734412128261) (lf 13577312604388730732592) (lf 117659019165736)) (node (lf 10805829783) (lf 44535388905489) (lf 3449251) (lf 117661166649416)) (node (lf 89464347790445215167578120) (lf 6510321749) (lf 3547567) (lf 89464347790445215167578120)))) (node (node (node (lf 9518817198302440767492) (lf 129205167022243) (lf 6510338079) (lf 3359063)) (node (lf 385041) (lf 34638576050203) (lf 136905372803241) (lf 12214919222)) (node (lf 100615985504407) (lf 99135754527527676485877828) (lf 2039991) (lf 102266795671606)) (node (lf 123156108132496) (lf 14295793812) (lf 3375385) (lf 117661971955796))) (node (node (lf 4630618117) (lf 401455) (lf 123710025212065) (lf 3473761)) (node (lf 5435957257) (lf 516151) (lf 13429788193594314408012) (lf 16644104312)) (node (lf 720660063086346376) (lf 1794255) (lf 140754468831420) (lf 12482895930)) (node (lf 11342749859) (lf 53332287348809) (lf 3309863) (lf 136354877866086))) (node (node (lf 1122439) (lf 1482805) (lf 129757942939812) (lf 3441009)) (node (lf 29138736029715) (lf 21475344432) (lf 7449960495) (lf 131951596797976)) (node (lf 6241296397) (lf 15906611405) (lf 3187075) (lf 15033172035)) (node (lf 100616656707747) (lf 6376104027) (lf 3506487) (lf 100616656707747))) (node (node (lf 92919001325701) (lf 12819308727) (lf 66528037642281) (lf 3416479)) (node (lf 810731505810817156) (lf 14295834821) (lf 141303419117745) (lf 136350717116456)) (node (lf 8191210140627843104918) (lf 62128917192777) (lf 3383707) (lf 136352864600136)) (node (lf 97318121824421) (lf 8389369941) (lf 3375433) (lf 97318121824421)))) (node (node (node (lf 1597573) (lf 1351106279309082636) (lf 123710025195735) (lf 3490135)) (node (lf 1302673) (lf 104466222637226) (lf 1925227) (lf 13422878792)) (node (lf 1253401) (lf 1044949476249747652) (lf 2039929) (lf 12214460470)) (node (lf 11208532131) (lf 52232775720983) (lf 3490073) (lf 136353669906516))) (node (node (lf 10000343173) (lf 7583703081) (lf 1153045214564942032) (lf 3359079)) (node (lf 14026940553) (lf 34638576148511) (lf 16980517101) (lf 98966247473176)) (node (lf 828750302635262088) (lf 1925339) (lf 7449862207) (lf 123157785346106)) (node (lf 11342749829) (lf 48934106505241) (lf 3309867) (lf 138555109113976))) (node (node (lf 1122313) (lf 103915996881045) (lf 1612349146718330918) (lf 3178869)) (node (lf 5704458261) (lf 21475229728) (lf 132507192090799) (lf 100066832859176)) (node (lf 1279072873855746060) (lf 909391) (lf 3252619) (lf 16107724912)) (node (lf 6715398561535624495238) (lf 14967087323) (lf 3522875) (lf 6715398561535624495238))) (node (node (lf 110512261177481) (lf 136901614297269) (lf 16712016103) (lf 3408255)) (node (lf 47830433718291) (lf 14295801989) (lf 9445818464107209818288) (lf 12080144436)) (node (lf 270361) (lf 101553901283135817486237712) (lf 3244303) (lf 14362001487)) (node (lf 8560118009301034123428) (lf 139103322218715) (lf 3162443) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 11879702699) (lf 1843297) (lf 3211615)) (node (lf 1433735) (lf 139100906021045) (lf 15906726059) (lf 14228185172)) (node (lf 10330573015638421454856) (lf 1044949476249731208) (lf 2072701) (lf 123157516910646)) (node (lf 1351717) (lf 1540279456911376406) (lf 3391773) (lf 131955757547606))) (node (node (lf 13221666949) (lf 7583703081) (lf 1153045214430625952) (lf 3539303)) (node (lf 7674638256168252833928) (lf 4228309039) (lf 1135039063399416012) (lf 13087473688)) (node (lf 10404369013426501148690) (lf 6241787981) (lf 210014103650366) (lf 138550948364346)) (node (lf 30239321546787) (lf 53332287332377) (lf 3375413) (lf 30239321546787))) (node (node (lf 22541666164741) (lf 103366241058964) (lf 1908841) (lf 3449251)) (node (lf 5704687637) (lf 1630403) (lf 1974385) (lf 109962437656616)) (node (lf 6375596059) (lf 1958095) (lf 3326211) (lf 16913031292)) (node (lf 26940786663433) (lf 53332555817045) (lf 3440961) (lf 26940786663433))) (node (node (lf 7379454313395251101828) (lf 101716973658265) (lf 128108608430249) (lf 3539327)) (node (lf 30238650327059) (lf 98531217785703672605851654) (lf 991317) (lf 13893009460)) (node (lf 794657) (lf 8265082710607389065360) (lf 3440913) (lf 15435874383)) (node (lf 8560118009301034107016) (lf 139103322218701) (lf 3293515) (lf 8560118009301034107016))))) (node (node (node (node (lf 155653) (lf 10994736881380318601250) (lf 6510338139) (lf 3375445)) (node (lf 13691388045) (lf 1116994424628740264) (lf 16712016041) (lf 12080021511)) (node (lf 87421443301523) (lf 1646665) (lf 1675407239156498484) (lf 131953475846196)) (node (lf 123705863954585) (lf 121510330671253) (lf 3277079) (lf 16644694136))) (node (node (lf 1409359877) (lf 12819226795) (lf 12986944728738600452128) (lf 3375457)) (node (lf 1187857) (lf 4228341815) (lf 8389533805) (lf 15436144742)) (node (lf 101715631349909) (lf 1679555) (lf 141304224522429) (lf 12482797626)) (node (lf 2751766533) (lf 48934106603593) (lf 3211559) (lf 136354475212896))) (node (node (lf 188423) (lf 131953275027624) (lf 15839592612) (lf 3342703)) (node (lf 10403111059) (lf 105015844126878) (lf 62129856897071) (lf 117657945423896)) (node (lf 2214813717) (lf 14832771277) (lf 141304157634800) (lf 14228676692)) (node (lf 88858040197222780681601030) (lf 66526963769369) (lf 3408183) (lf 88858040197222780681601030))) (node (node (lf 40134926016521) (lf 170428463505430) (lf 66527500754985) (lf 3219847)) (node (lf 117108257235077) (lf 11953832472922519257092) (lf 141303419347153) (lf 123156577386536)) (node (lf 12819112095) (lf 62128917192781) (lf 3482023) (lf 123158724870216)) (node (lf 10920940888539839889416) (lf 6510321741) (lf 3227973) (lf 10920940888539839889416)))) (node (node (node (lf 1106053) (lf 128654538793122) (lf 6376087639) (lf 3408215)) (node (lf 647185) (lf 172627486793770) (lf 132506789159081) (lf 12483354682)) (node (lf 118209782161559) (lf 99135754527523827993837576) (lf 1892567) (lf 12214362166)) (node (lf 1335331) (lf 120960574849172) (lf 3408153) (lf 123159530176596))) (node (node (lf 2483200005) (lf 3288719401) (lf 141302345474257) (lf 3490145)) (node (lf 82209907429036952849055752) (lf 516143) (lf 16175177963) (lf 16912449543)) (node (lf 828750302635278484) (lf 1925327) (lf 140754468700348) (lf 13893058618)) (node (lf 12148056227) (lf 66526963769431) (lf 3375401) (lf 138553901154406))) (node (node (lf 1237127) (lf 169328347742228) (lf 1892455) (lf 3457393)) (node (lf 5704425491) (lf 21475344416) (lf 7449927727) (lf 136349643374616)) (node (lf 1279039888104259596) (lf 663631) (lf 3195139) (lf 15033983072)) (node (lf 127004935774371) (lf 6241869851) (lf 3522871) (lf 127004935774371))) (node (node (lf 110512261111941) (lf 855785096552431766) (lf 62129453998121) (lf 3506557)) (node (lf 954846693886673028) (lf 117111478853765) (lf 9445818464107210014928) (lf 138549740404776)) (node (lf 1318945) (lf 53331750363153) (lf 3326217) (lf 138551887888456)) (node (lf 101716705222821) (lf 8389369933) (lf 3424585) (lf 101716705222821)))) (node (node (node (lf 1204359) (lf 1351139265060618276) (lf 123710025162911) (lf 3539287)) (node (lf 1433745) (lf 104466222637210) (lf 7315742763) (lf 1105999)) (node (lf 48929945346057) (lf 936859236700815496) (lf 206716307046488) (lf 13893025846)) (node (lf 11476967587) (lf 52232641372183) (lf 3522841) (lf 138552693194836))) (node (node (lf 11074084997) (lf 401425) (lf 1013431976714698912) (lf 3424615)) (node (lf 11879587985) (lf 4228341815) (lf 16175177933) (lf 100065759117336)) (node (lf 1269787) (lf 1053962173398220994) (lf 25636487262) (lf 126456320278586)) (node (lf 12148056197) (lf 66526426882073) (lf 3391789) (lf 12148056197))) (node (node (lf 13745036271621) (lf 103366442524836) (lf 1612345848116068390) (lf 3252619)) (node (lf 29138736029701) (lf 565315) (lf 1080995317913600174) (lf 102265856147496)) (node (lf 1302559) (lf 1712335) (lf 3285391) (lf 16643981379)) (node (lf 8486322024707295297670) (lf 14832853147) (lf 3350935) (lf 8486322024707295297670))) (node (node (lf 110512261243017) (lf 101717107875993) (lf 15638257865) (lf 3441023)) (node (lf 30238650343447) (lf 7822338331541218279556) (lf 9445818464106941382832) (lf 13087703092)) (node (lf 6509830169) (lf 132506252353741) (lf 3260687) (lf 14362992726)) (node (lf 8560081976655523119240) (lf 139103053766869) (lf 3195211) (lf 8560081976655523119240)))) (node (node (node (lf 1597603) (lf 11879702695) (lf 53332690018337) (lf 3277151)) (node (lf 1433759) (lf 12685099188) (lf 130857723322538) (lf 14362001415)) (node (lf 10330573015638421438472) (lf 876621) (lf 8389501021) (lf 126456051843126)) (node (lf 2751766563) (lf 12617996333166656798742) (lf 3440925) (lf 136353804124246))) (node (node (lf 13221798021) (lf 62125695639569) (lf 15906709669) (lf 3178861)) (node (lf 1204243) (lf 105015911309487) (lf 1957999) (lf 109961363914776)) (node (lf 102815008776339) (lf 7315529805) (lf 141304224751857) (lf 13422362691)) (node (lf 30239724216359) (lf 48933972287513) (lf 3391797) (lf 30239724216359))) (node (node (lf 40133852209157) (lf 846777897163456660) (lf 66528037642343) (lf 3473785)) (node (lf 99516071190675) (lf 1613893) (lf 13577312605488510992464) (lf 11274936360)) (node (lf 6375596055) (lf 1712209) (lf 3350935) (lf 13422420040)) (node (lf 57727649128487) (lf 6510321755) (lf 3473729) (lf 57727649128487))) (node (node (lf 139277) (lf 136901614280873) (lf 16712081641) (lf 10200743943)) (node (lf 47832446984211) (lf 98531217821735768159698950) (lf 991285) (lf 116560312827956)) (node (lf 2214797329) (lf 8855378520966094717072) (lf 3457297) (lf 15436734566)) (node (lf 1400875) (lf 139103053717709) (lf 3342667) (lf 1400875))))) (node (node (node (node (lf 286725) (lf 102816082649251) (lf 6510338135) (lf 3391829)) (node (lf 13691363460) (lf 1116994424628641944) (lf 15638012073) (lf 12080701492)) (node (lf 100615582834835) (lf 44535120453641) (lf 2040039) (lf 136351522422836)) (node (lf 123705863905425) (lf 14765695172) (lf 3293463) (lf 16912449615))) (node (node (lf 2483101701) (lf 8781505959783715651750) (lf 12986944728738332016672) (lf 3408225)) (node (lf 2214731785) (lf 516155) (lf 7584194637) (lf 16107233392)) (node (lf 101715094446217) (lf 1794253) (lf 139104127525053) (lf 13087752250)) (node (lf 3557072901) (lf 66526426882133) (lf 3227943) (lf 138553498501216))) (node (node (lf 319495) (lf 131953275027600) (lf 15570862244) (lf 3375473)) (node (lf 84672462880915) (lf 105015575691422) (lf 7584210991) (lf 123155503644696)) (node (lf 1812111373) (lf 14832738501) (lf 141304157569248) (lf 14362001475)) (node (lf 88859811084653856798556166) (lf 66526426767385) (lf 3424567) (lf 88859811084653856798556166))) (node (node (lf 40134926082057) (lf 170427993604118) (lf 57731273269289) (lf 3375485)) (node (lf 117110136316053) (lf 117111747322053) (lf 141303419347121) (lf 126455112319016)) (node (lf 10671579287) (lf 53331750395921) (lf 3514795) (lf 126457259802696)) (node (lf 10920940892388331929608) (lf 8389402717) (lf 3227975) (lf 10920940892388331929608)))) (node (node (node (lf 1204357) (lf 128655344124075) (lf 6376054815) (lf 3424599)) (node (lf 9961593105864873607174) (lf 172627486793754) (lf 136904835670185) (lf 1105987)) (node (lf 6715326495144419672198) (lf 99135754527527676485877768) (lf 1892535) (lf 13087719478)) (node (lf 2617548835) (lf 120960574849172) (lf 3424537) (lf 126458065109076))) (node (node (lf 4630814725) (lf 401449) (lf 141302345474209) (lf 3514795)) (node (lf 10805715081) (lf 516127) (lf 139104396091627) (lf 16912539772)) (node (lf 828746454143238280) (lf 1794243) (lf 139104060407996) (lf 116560715481146)) (node (lf 99517145063557) (lf 53332287348761) (lf 3424553) (lf 136355548954736))) (node (node (lf 1368199) (lf 103916265447589) (lf 61029942616103) (lf 3482023)) (node (lf 1677893637) (lf 175926021586976) (lf 110620845065368920025317422) (lf 138548666662936)) (node (lf 1279072873855795220) (lf 647239) (lf 3219847) (lf 15435874371)) (node (lf 100617059377319) (lf 6376087579) (lf 3359035) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 101717107974313) (lf 66527500509225) (lf 3359103)) (node (lf 1237015) (lf 13490495621) (lf 9445818464107210014896) (lf 100067638165556)) (node (lf 270367) (lf 62127843385361) (lf 3162383) (lf 14227767375)) (node (lf 101716168319113) (lf 105181121531399715726983244) (lf 3457353) (lf 101716168319113)))) (node (node (node (lf 1335431) (lf 1351139265060618252) (lf 1008928926708908190) (lf 3359067)) (node (lf 1695889) (lf 103366643761306) (lf 7449960491) (lf 1695879)) (node (lf 10330573015638421454868) (lf 1044945627757707400) (lf 17249018041) (lf 116560447045686)) (node (lf 11476983971) (lf 1540282755513507910) (lf 3195163) (lf 123159664394326))) (node (node (lf 13221568645) (lf 925745) (lf 1153045214564941984) (lf 3457383)) (node (lf 14027071633) (lf 4228341807) (lf 139104396091597) (lf 102264782405656)) (node (lf 3959644179) (lf 1679437) (lf 25636487230) (lf 131953878499386)) (node (lf 810740302977712260) (lf 53332287332425) (lf 3440941) (lf 810740302977712260))) (node (node (lf 22541129293829) (lf 103366442524820) (lf 13208364209916567142438) (lf 3375481)) (node (lf 46732801155093) (lf 581699) (lf 1080995317645164718) (lf 11274838056)) (node (lf 2214846487) (lf 1695943) (lf 3293443) (lf 16644595832)) (node (lf 1384489) (lf 122060556427418) (lf 3375425) (lf 1384489))) (node (node (lf 6198790635083801870468) (lf 136901614297257) (lf 15638257833) (lf 3473791)) (node (lf 47830836387863) (lf 56630687899719) (lf 9445818463007429755056) (lf 109963242962996)) (node (lf 270353) (lf 132506252353737) (lf 3293455) (lf 15033172047)) (node (lf 8560118005452542083208) (lf 123709890928845) (lf 3244363) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 53332689952801) (lf 3293535)) (node (lf 1695903) (lf 16912982202) (lf 1941613) (lf 14362402902)) (node (lf 88520954929301) (lf 876635) (lf 208915598770268) (lf 131953610063926)) (node (lf 29139809902627) (lf 1540282755446259734) (lf 3473693) (lf 138552827412566))) (node (node (lf 7231862348606289805445) (lf 132503030849705) (lf 15637979301) (lf 3211631)) (node (lf 1812127763) (lf 105015911309471) (lf 62129856929895) (lf 10201194520)) (node (lf 120409073868947) (lf 5167947789) (lf 141304224751841) (lf 13423370312)) (node (lf 56628003282983) (lf 66526426865689) (lf 3424565) (lf 56628003282983))) (node (node (lf 40134925950981) (lf 1499191) (lf 62129454243913) (lf 3506553)) (node (lf 117108257235091) (lf 46734412161093) (lf 13577312605488510992432) (lf 13892911144)) (node (lf 86441664369572614550798358) (lf 53331750395977) (lf 3391749) (lf 13893173320)) (node (lf 10920688686960707141640) (lf 6241869909) (lf 3506497) (lf 10920688686960707141640))) (node (node (lf 5167521805) (lf 136901614280857) (lf 16175145161) (lf 10201653272)) (node (lf 47832447049751) (lf 7896134315035445444742) (lf 1024085) (lf 117659824472116)) (node (lf 53328528744465) (lf 8855446076609906966672) (lf 3490065) (lf 16107044943)) (node (lf 3959808043) (lf 1008927827197329612) (lf 3178833) (lf 3959808043))))) (node (node (node (node (lf 548869) (lf 129205167055019) (lf 53332690001951) (lf 3424597)) (node (lf 253969) (lf 1531963) (lf 136905372803273) (lf 12214255623)) (node (lf 118207768879251) (lf 44535120437257) (lf 2040023) (lf 138550545711156)) (node (lf 88521290481808) (lf 14765695124) (lf 3326231) (lf 16913129596))) (node (node (lf 4630585349) (lf 1450033) (lf 12986944727638820388896) (lf 3440993)) (node (lf 3288473609) (lf 4228309023) (lf 8389501005) (lf 16643981319)) (node (lf 6789122479188201341064) (lf 1925325) (lf 140754468831452) (lf 109963645616186)) (node (lf 99517145063587) (lf 48934106603545) (lf 3260711) (lf 131956831289446))) (node (node (lf 581639) (lf 131953274978448) (lf 15839297700) (lf 3408241)) (node (lf 1220629) (lf 175926021586976) (lf 7449960551) (lf 126454038577176)) (node (lf 6241345557) (lf 15906480325) (lf 141303889133792) (lf 14362894422)) (node (lf 88859811120685952352403462) (lf 1794139) (lf 3473719) (lf 88859811120685952352403462))) (node (node (lf 79791760605864921497911300) (lf 1396149973036613654) (lf 66528037642313) (lf 3391869)) (node (lf 117110136283269) (lf 13758963909) (lf 132507057660081) (lf 131952670539816)) (node (lf 12819095707) (lf 62127843418129) (lf 3547567) (lf 131954818023496)) (node (lf 10920940892388331913224) (lf 6241820749) (lf 3342663) (lf 10920940892388331913224)))) (node (node (node (lf 1335429) (lf 2885984269) (lf 105784551419033653416149022) (lf 3473751)) (node (lf 1187975) (lf 105016045559979) (lf 9150666052579047833768) (lf 1597575)) (node (lf 7895918115861830975622) (lf 99135754527527676485861384) (lf 1761463) (lf 109963377180726)) (node (lf 2886000675) (lf 1761367) (lf 3473689) (lf 131955623329876))) (node (node (lf 78582687194285503361908741) (lf 3288670225) (lf 141302345375905) (lf 3539297)) (node (lf 11879456905) (lf 34638576148527) (lf 16980484331) (lf 92369177608216)) (node (lf 828750302635278472) (lf 1925315) (lf 1153060608667254972) (lf 117660227125306)) (node (lf 12148088997) (lf 66526426882121) (lf 3195179) (lf 138554572243056))) (node (node (lf 1630343) (lf 103916265447573) (lf 1612349146718330950) (lf 3539313)) (node (lf 3556974613) (lf 175926021586976) (lf 132507192090855) (lf 98967321215016)) (node (lf 1279072873855795212) (lf 778319) (lf 3227907) (lf 15436636262)) (node (lf 127005875314855) (lf 1558297154291458074) (lf 3391803) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 101717107974297) (lf 16175145191) (lf 3383707)) (node (lf 30238247673875) (lf 14295867589) (lf 8892402629997261095088) (lf 102266661453876)) (node (lf 6509830175) (lf 62128917192721) (lf 3211535) (lf 14228774996)) (node (lf 6789194545579406164104) (lf 123709890978005) (lf 3490121) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 1351139265060569100) (lf 1004422578034032798) (lf 3178845)) (node (lf 1302663) (lf 104466155389082) (lf 16040960235) (lf 14227767303)) (node (lf 10330573011789929414664) (lf 1044949476249747592) (lf 140754200363192) (lf 117659958689846)) (node (lf 93469629776035) (lf 1540282755513507862) (lf 3277083) (lf 126458199326806))) (node (node (lf 11074183301) (lf 3288670225) (lf 1153045214564843680) (lf 3506535)) (node (lf 14027202705) (lf 4228341791) (lf 16980484301) (lf 10201096216)) (node (lf 6107389979) (lf 5436448837) (lf 25636356158) (lf 136351925076026)) (node (lf 1368103) (lf 66526963769429) (lf 3457325) (lf 1368103))) (node (node (lf 40133315338245) (lf 101167217803412) (lf 1071984270166769830) (lf 3424633)) (node (lf 5704425477) (lf 1614019) (lf 1076488969238724782) (lf 13087604776)) (node (lf 2080595991) (lf 1827023) (lf 3318163) (lf 16912449603)) (node (lf 22542605918217) (lf 1810525) (lf 3408193) (lf 22542605918217))) (node (node (lf 7379382255801213173892) (lf 136901614297241) (lf 132506789404841) (lf 3506559)) (node (lf 47832447000599) (lf 98530627489893313900199942) (lf 1024121) (lf 12080242740)) (node (lf 6509830161) (lf 123709085524113) (lf 3326223) (lf 15034081376)) (node (lf 8560118009301034123400) (lf 139103322218709) (lf 3260747) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 12986944728738600517712) (lf 3318163)) (node (lf 1695919) (lf 16912982196) (lf 7584194667) (lf 15033491552)) (node (lf 84122774184073) (lf 12175328519692063703106) (lf 141304224653533) (lf 136351656640566)) (node (lf 3557072931) (lf 122060220711062) (lf 3522845) (lf 126458870415456))) (node (node (lf 1105927) (lf 132503030800529) (lf 15906414757) (lf 3244399)) (node (lf 10134659219) (lf 105015844192430) (lf 7584211051) (lf 13892780056)) (node (lf 119857371898002) (lf 7315628109) (lf 141304224686305) (lf 1597519)) (node (lf 56628540153895) (lf 66526963769417) (lf 3522869) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 34638307581975) (lf 62129454243881) (lf 3539321)) (node (lf 117110136283283) (lf 46734143692805) (lf 13577312605488242360368) (lf 116559507521576)) (node (lf 10805829787) (lf 62127843418185) (lf 3416479) (lf 116561655005256)) (node (lf 10920940892388331929636) (lf 53332555767885) (lf 3522881) (lf 10920940892388331929636))) (node (node (lf 106501) (lf 136901614182553) (lf 16175145129) (lf 11274616839)) (node (lf 84022336846697872777953286) (lf 8486430125394151096454) (lf 1024053) (lf 123157382692916)) (node (lf 6509830169) (lf 1744981) (lf 3211543) (lf 16107823216)) (node (lf 3959775267) (lf 1135030266232520908) (lf 3211601) (lf 3959775267))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c0528023004221ec43ec15110f2166243dc0870112014c02a85a704be029c052802500420cfc10b85b310f3157c2eb82c690ef120c3b4487581ca04b2439c27d04f21ba2425c48504f206bc0fa431d863a04dc10145958be616540458087000e000c09c8201063d1f8612585bd0ac2166c2da8151042e0cfc1e58493063d169e0028003000203fc0e185830c82169a3e9c84b059119b641c824f0cda1d7c282876509fa1dac3e988710db208b414c8727054606fc3f0487184f6120c28b486f854a20f2436c2a30fc9210641086228fa7093c336875f0e7a1d7427e876b0a5214ac25785090e1e14143b287d30ec61a440bc884105521aec3f2827d0f661b622b2c5c90aca1844202839690d717042b488698baa219e0b882ca8cdb19b407286bb0a0e14243b0870f10b703dc0b8885a90cb19bc322485b8552216a431c11510c31704337858889870a9420285370cf21f543f544bd898612f42b7c08d063e15bc33185f28cdb19b441c485f82e2215607b885a902b20542e0466d90aa19b412b827d02e21aea336c66d0d221cf440448558cda1a4439e880904ae09ec42a86d890bb1f54168485990b20b1a42dc2cb10b31f7c131485785520b1a42ac2a90fca14143b2466d8cda09ec42a466d81be215c12b424f849e1dac27b84ff0ed21bd43368857835e215636c85050a121d94387884f837e2126116884585521f863f082c890871774315c62d0c5519b6127876b09ee1da428a824f0ed613dc3b484fd0ebe13fc37a825701ca1aec28285090eca1c3c42485690cda211426087670a82210a424c5d5108f05c415482ca908b093c3b584f70ed214243878825855214d2411c8210c891ff606f8254849f211c37a824f10461ff4422876909f21d7c42386f50d221cf440480df1049208e41186bb108a1da412788470dea212422c884f0ece14fc3b1817f078621463ed8512909f208c35d8171049e211c37a884910a211d44274853902a19b2428c8450ed2136422c88230d76093c42386f510921b642478239059e17642b086570a260ecc2858760908b208c42286ba909f1d94426c235107b130441e484b8fea14d2424c6910e7a0a84152872705320954129829301822022423c8230d7613ec3b488458a7a210e3b188418a0e14243b0870f107f10143fd483d8a6a20ee16787f58fea19b241ac2cb100310142efc5df100214da411c823106a1bd427d8769055220e6284870e8c67196431948359046093c348873d1072036c404883504a520e612a883585320a943934823906a208c3b1482589f61bd427c875f049e209241bc523070d20d629e876909f213ec3af86f5105f0394413c3f7070d208e1278823105e1bd441a876909f2209c3af48358a0e208a417c4fb0a0e1da22e5c5670b95208e3b084050a6e19b42b485d5105e1bd427d88230ed120ce11a82cc9063120c221482f8ec2101429b866d0ad2188c12788270ebe20b61d0882b87c220a60bc8420904f0394412c3870a460952411c53b0ece08d40bc82cc904319bc33648158ad21754165480584a6095406f87ca8fff18cc32c8672849f201437a87ff0a2a1da427c875f102a06bc223824f0a460e0c12c424f89f2093c3af481d903a0b4240ac8050dea14543b484f90ebe1ffc40a824e903f0b2440ec7d90a25206e32c8656902b1b6428a876909f21d7c40a870f100a1bd41eb852307ee0a14072825903321d8c0bc822d05a217642ee85610aca16b4315881b0eca06fc23181de90371d8c28587610f8a204a401c5d50bb215a42b085c10cda195c1308535089a144a3ffc7ff0ebe13e440147ff8a42147c40286f50ffe037c1c5843f04b11ffe39e8691100a1bd43ae84b7095e0ccc28a84b10ece148440a880904b2039440d87ff0e1d04360b280c302191ffe3b382350d221d7439e87ff01da151c208839f0a160bfa40dc6bb0e1e1d8440cc0f7046a1ffe15482630ffe170240ac8050dea09c4137826d0ed21aec36c850d0a1e1d943b084630766144c32b85610c92205424e84b10ece08e440bc4c109b9205640286f504de1aec138876909f21d7c2878761076609b436c850d0eca118c28986570ac2189c40a824f8a5a093c1c3481587ae0fdc3b1817f1027101421048118766203e28986570ac21764406c22d101705c41684809835606cc00e48078ac2195c289480589f6200e28a87689003159c33c47ff8ad2175416447fd8886148412947fb855203dc29b82630ff319cc2e2c6590b891fde339860d8cb218323fac66f0ba91fce1d987608b7f159c2df47f181ba0e1a3f7c185014115de2f3855b811a156c2bb47ed87ca10823f5c17f05951fa633485d68ccf19a433347e78cde18c23f2c22d0fc706fc16387e184c21f7e2ea87dd8cde17023edc2cb0fb3195c3ebc6590bb11546004808d0a96198c2b7454f801215442a747d58ace177a302c6690c091f4e1f883f9066517d6004831f0a9e194c2fa47d187ee149a3e7c5610b791f3633485ba8f97069c0d6801c8f93064c105832f865e0072228c1bf08a11f1e0e084c308a1101e07e8407072d0f8e1b183e3084d1f163e283ab077e1d823e2c795075e1d8a3e1c3ab07861b0a3e0c78907561e2a3dfc3ab077e1d843c487bd85d20e123ddc71707561c623dcc7370f5a1ede15187b5846a0b223d9c25304aa036c07081a70039) (ReplayFast.packedGroup 6 0x98a444c46505ea114a2c9c3c11111163632c858c8acf159c2c948a3846a2072450c3c3046a226a44fc3b7113522761b8808d0bfa19842b6489b82f220723ebc7d703cd16b632c85ac913311bc221489783ce0b3c3ebc7d70b5922561b4817f061e0b3c449c7d70bd522461b48426911f0f5c1c0488d82fe0452444c1731111222e1dd888980ca046a442c475088517de0d181e68aa70c7c2a985f6855f06ec1578260822f01941e287e9110a045a443c513022a221632e85918c5a1642440c2ed088921f608a8877858e21d63eb858c8bf311d42fc48658c6206c40fa8443088a0d1c01a82f28fdf060c3f74809877e144a402c46b06d20c323f4c3c50a251f860df826083c706fc23281e28fb30fcc1c547cb87ee0e323d9c4c1080a137c1ca86450c1319bc304474381820f4c09f466d890619460d881f48c770ba423984448c6306c417884448c2f12b4275460785520b222fcc1a9088508f611e80a08b8312ac22045b781c60e222d9c4c1080a14e22d3c35306b213ba2cfc30b01520c222cec78f0a7e1e2a2ccc6590c0d165e15982628ad30dd421b456185d211022afc5f3063d07a629782d0814f06bc12b40a5880a14da011c1cd057609aa010c27f091a145a000c001014e0294011802103d2052a2abc8210cc906460fb819103f10876432863080af140427f879280ab1c14280879080a706a40fa4003809e0f2a000c01f00aa03b400180570db2014c357821d0002155c099855f0dbe15842b1c4f70dd5158636b868101ca031400e82e90356111c1c6852504b1157e02a800300ae1b6410e84f90aaf1204374442f85d20e32000c00300aa0004367421d80a2008401180250146015405280a701da04cc00180570db2014c357821d09f61b3c2ab86df01ca0314217455780a2008401180250146015405280a701da000c02b86d900a61abc27c821c8a9b13ec367442f8d021b5c16885d70abe16cc10b849d1012110a12fc6690b310876374821d04be1ba428b85410a76142437186eb0da20aa41f2887c87db0ba418a421d8dd2087412fc87304ee1b3c12f86d0843b1ba434086dd0dae04bc28b83cb062e10bc10e400380ae014c00186bb090a014c00180570d76029c05280250042000435883ed05a2175c2af85b3042e12740d785bc8a9312c422143ed80a6000c1f686cb09f21b02274c347068a149a1f6c0530006015c35d80a300a2000435886bf0cfa09ec0d781f503f2086c1f6824484bf0aa42a4421d810e0c5418b82e706f907a624982d08007000402b800303d2121437a41e980ae01440f4804d04bd07a60f4813301da015c274873d043913a6242800383d203b402880030d0a09e443a84f90d31000e0f4813301da015c001873d0dea0876273827901ca201410e825689cf13e43af400383d2000c13c86f3003e13e437d82e9000a06a400e83e981ba0e22144c4f90df5000e0f4813301da028c028801f05121bcc0014289851206bc2d3825701b604bc425821b048a06bc00e86170886065427384b1062e0a741aa80a102c60a5a144c1af03f107a602b887700ae014414481e887971414283830085130134342825f90961a420f4c05705120144051805701da097c1f481e911020f2c097884b0de61be41f68517048a1414283809b06020624217831687d3014401080230146015c05280ed04be2204053802503ea086c1f4824487db145c27485050a0e0c6418b82d706010fa62a683ed0886127425882170f6216dc1f485630b3a05422a6c517063b1394221425f84be0a2637a866d0ed1097e44081f903ee064402681af0de61be4382812f0a2e141428385090602074c18b809b085e062210ec7cb04a2031209cc01d05ae0b6418a408b839209aa044c21d02c60282043c35306aa0c5a003c5670b3d0016174844480071a1427c86fb05d204b422280dd03520072000c25f014e0294029808b0112021c01280230042001c00280030002158412587e10b7217cc2fb85f90ad215342a985570b8215fc2cb85b101fe0c7413082890271185e13c87b28b77069c12945a785ae11122c2c5570b090cfe1c1843884bf0cfc043808900a601542d3825f014e029401280210b7517c63ec82ce8b7b0ba422445bb858e08442eb85b58cd216ca2b0c24b042215842de45af81be03122cac0db04a9158632c85b48a930b1c297c24b0f9a175a249c7e90b310fb638288750f210f2e4258704867f03b40db80870112014c02a85a704be000400185af02020cfc05380a500ae028c0458025004600840288007000a0b1c2eb85d90abe15842cc85b30b76195c0a8821704960f2c2498595063e15342f885f70b4615242a981c50c2e18ec328859702720a1c1f6451b8a76145a281c74300390fb6225852f0a360fb2254c375062d0fb625483ed0a060eac22d85128a5f12741eb838f07d20f8425484d909f214bc35d86af0d621b3436586c51107121413d887e8a5f14bc36c86eb0dc61b3c3748873090221fa297c8810a5e21de2428876910309fc13c87048a5f07d429781af0de914be0fb812f048a026404d809f0312212c379829b0e0e0c0418b842f0a5d21fe29e851690f71a643b780a090f30dd421c47258e4a1a2c00e433f814e02940128023004221e42cc85b302a20cfc10b45af811200142bf854d0b5e0c742ca80870112014c02a85a704be)) (q (ReplayFast.packedGroup 6 0xe022f8c469047217c4289494786960d3c21249458a96168a4a1c2a111c125063ba853f0ef905ee02f817b023524fe3ea8922879f0f6420183ce9267056c499493d86a20d3c299493b881224ca15ac2b5098a14d249cc6dd127120ce49b86790faa20ca49cc011003600643084937854a2382429c8531219222e0b8888a926b13042994933856e14da173c2e70ca124c61738473088124be41184dc925b014408d492b895e14b2494c5210885249e0fd8214924b142438a42df80220b7a491c2a510cd248611c8505123f239c3c6491d8baa208429c491b834207a248cc2ab055a155248bc5d5122b208448649138962149a405c2391015244625b84af11ad243e1528536921b0a9405248e9847223a246bc6f911ad242e282870092131c4c00d8011003218b2483c7d5119d24162848708920718242c4490188e2110a47fc2a511fb101447dc5df119d23e641088e10f3d23de26082a50a6a1fd446748f584e2094a479c2a5119d23c6052871691df14cc476c7f7072923ae0bc82d091d30a9416448e7854a0b24472c7f511c1236e1b5835d11b5238e28486b291c3130429a48df8aaa179417c48dd8bd61922466c0111199180e008860291b7100c204856e82fb017c0be811a91b3019423581e6845f08bc03d821691af006c00c80110c3d23560dd84c504c21fe429a489580ca08e4235889491a7127427048d18fba1f82467c22d05911d3e159874f0b2d233600d80190e492016282879e8cc301941e0880485bf006c330402f81ae01fc16f805d034600ba463c1bb118d186e30d840e8c07006c00c86348633180c3118381084e0b6c1ad8318918f06e407748bd8b9216841cc4577869a15dc17d48a78a0e1c5a432c7371097141c39747f38a0a1eaa3e0c5070dc11efe28587a88eb3141428387968eab11c41a3c44508860d1c179473b81a205c439d82a30e4e08b403282d10ea321d408d473b859617542ec87dd0b1a045408d805900ca017c39d875b0e9f07cc07781b904c11d2e28286c68e8f1e3428587888e7f1f9439ec5050f1907ce0dd8260824b07cc09281f08e1b03740828103024e008c03680a08de71ddc1e186be8d331a643bb46d78eba0efc3bb46b98c960ecc30e469f8ca60f0c325469987561dca34ac6950fe61aea34ac3af078a1b0a347c68f0d8a0f143b1468f87860efc35d466f873e142c17f46698cc60a4a081c10302760312331c13d0659198600c85028cb30b5c1c5411788da045a001c35500050076352801c8ca71a7c329464d8d5a1932325c67d0c9518d635486348c5b1a24316461f8d0a187a281c6990a05187634e861c8c2b1a8c30a46118d0218422f7c6910bdd0cce34a83328ba71a4c2e942d9809e0b621e5c35507950c061aa830085fb0d5417e42ff86aa0bfa17dc34d05f50be61a682f885ef0d3417b42fb85aa0bea17cc2d505f10bde16a82f686671a3c199401b80360cca008c0110665006600c8332803b1d4400e46538e960072326c7590039192e35c801c8c6b1d5400e462d8e1a007230fc6f3003918763a3801c8c2b1d3c00e46118dae00722f7c73d0039174e39f801c865b0cb400e42d985b20072191c32300390b5e16b801c8ab3174c2ac45878ba6161a2b5c5d30ad5023630f808c8013187c00445ed8c3e18722d2c6530b49160632985808bcb194c2f2455f8cc6157a2a5c6630a951576330855c8bd719642f5402f8cd200ba2b6c62d0ad9168631686108afb18b42f745718c9a15c22bdc64d0c9515e632686348aeb19342f643cf8cde0f3a0aec66f02b90f3e30a83ce82bb16840ae40ab8af202aa2b8c57b015515b62be80aa811b15d4046455d8ada02322aac571011900be2ae802e8013155400445598ab2002224bc8bd092d03be02180ee8ce30044432431f86a20c7a31ec3b70f7d000e16c80028be701cc42541c7808a071a0e1c045038503fe02180fe838b01140e2437186960dc2171c2d305c513361a884cc881f0d3c20740678082019a17dc04705f50be602382f885ef011c17b4101808604021a1c353068517862a088a687970b641e542f385ae0bca03cc04900f101d6024807480ef012403b437b86a60dea1bcc35306f10df61a9837c821f012c08741d1809a07420e9c04d03a5174646387c0882b0d5c20a44d386b2134a26ac35909a9105e1ab841686030b6418042fd85b20bf226bc35909ad0bfe16c82fe82430124090410d809604322e7c0f7072d15ce2b9808c8a97152c00445cd8b9e19a433842c18bc21742059c66f0b9902260598088857f0b0404d82be863f0c7c26685f30cc618f2465c8210ca9042e085839e91771cac45d4641881a102c2b745738c8215ca1a1c34306f923261db83bd0d89231e1db83a50f29230e39884050e5d125e461849689e70144096449789e613d41a484970665231622d84670ec92306460846d08c21b92461c2d705b20c42460c6d908c61d9245fc68108da1a4245ec35906a613ca328c47d088101ae035865091771a2c05048b98362110a2f1c6530bc5195e32b86590c9117a622e82f506120e5430485e8916f12d42934121815a00c40908074916b09ec12d486190c2046228dc4890a3517ee2fd831e9167046443a82d091630fcc1ea48af845a2072456c48d00e60c52455c2a3058e22a63ef88a4914f121c28b40ef81e603bc2a848a581ee) (q (ReplayFast.packedGroup 6 0x15a407286ef09fe1ce413b87350a760a6c4d5427784ca1ad40f1856901ca1bbc27f873904ea1b4c19f87370472163c13b87b30e11163e13a86d310fe25e22b4c2650d6a0cfc39b872d09fa140439c86ef04fa06ac12989290a2d0cfe0f184f909f61cb407286ee84cb09d4369833f04ca1cdc27b84fb12061ce43778727035611b422184b112c21cd2132c265087f212c39a43cb80ca261a1cbc17f047201941b4846b0236163c2c6857b0bb2189c26f82cf0a621092132c33f0a121c2413a86d303c6031c28285070e661cbc0df80f704ca267c2e487270b22168408a8397087e05ac20085410ad10cfe13a81e30d161c8c39389030e6e1f1c396884b0e6a141c1e5872f075a1cc42a08375062e0c44090833e920713e427d872d0dde21960d5800490971424384817104ea1b4c154898c8f8f0e9c4254723878a0ec4432427583c609d439b84f709f213ec39c872d0dde06bc07286b513261cd40b88723088a0ba411a87271332265a391c2750e6e13ec37781af09ee1ce40f184f90e5a037c073872513261cd407286b502e2062c06387230e52116424284750e4e1ccc1e288870a2603b432a865f0fce20842b3811b00c2016c3e3870904da1f3e4a1808a8f8f1f1c0774275890609d22e7c11512060e6228fc72b07e6173a13ac51f04f61bbc13a870904fe1ad40f180c7120a066412587cf0bb2211a482c51f04f61bbc27f873904ea1c244c98735046a1ece15487d309822672305c4c1046a17a615487d28a3f145c0f1860b0dde13fc28087390e5a14f429d87310e6a1ecc221851f070a1cc416d82e90e4e141428387330e5e0ea42f447b3818e066401b81a90e4a08d406e86b502fe07a2305c1e3035e094c494873909fa1cb407286b50886111424e82e90a121c9c28285070e121ccc39780f705ea0ec41cc860b0c1a199c339851d07ca1cc42a08735055223820f1c1e30e5a13e428087370dde1ecc4d086d28f67078c39684f90e6e24140f1872d09fa1ce427c87370a021bbc3d9898b134a14ec39a82a9134e26724d2c27d0a2d262e0f1872d09f21cdc4d287310d6a05fc4c549ab896214a23d9c9a50e62078c39684f90e6e120439383b508f61cd4238873308b208e43d949a98552269e3f087f911c11ece1b485070e5e0bd43d949a583c61cb428086ef09f21cdc27e87390a7a268436989a50d6a09f4283850512e6145c284872f0e661c9c22c847b0e120bd439a8981855213044c049a583c61cb427c873702e2034428485070e121cbc1d380f7022a16244d1c7dd055222924d0c27b014d263e1fb853d0a55263611c82cf0baa208428288e10e6522561e0889491b308e446c497d81a60b424b8c27b0a35078e0f186ef09fe1ce44b888c387e60e1a2f4c72f0e620da446185e892e3078c37784ff0e7225c44c78737104e25f4221847b09061cd436989798e6208e40bc897892fb263c39b81e30dde13fc39c8827071210f437782e90e4e066439884ff0e7225f429d873502f208d44bcc2d10baa20844bc497d8e62141428b87330a12141c46187090e5e0ea417a83950c2616fc12580cf0d6a09fc4be86d292e31cac25784b71199078e0f18971131a09624cfc1bf117b0bd445e498d904e0a724b8c98f0e6e078c398825704fa1ad413d86d307120ba43938065078205fc4b88709131a03dc425498d823216243ee898483c7263c39b81af0da6263412a827104fa1c2435a822d03c5215e07684010cdd078e0cc838905d21c9c0b881e30b5a176442b41e380ca078c4cec5050e651f5e3eb82d093370bd44bec2a912f9263614e898f0e6e209c398817913192666393846713261cd24cbc3c51039265632f87d50c0d26461df889a8b9f0fec466443f8e5e230c2e7438b871610fc296498f89f61bbc27b87391322095c4c786d304f21ad44c98735132a116c23387330c761c9a4cac8a1104e1cc24c9c47f0a91264627d86ef035e1b4c4c7c4f70e7208b44c787090a1e1434397873308c6209c39883ab1135263e15482c90baa1f7441087e10a6e1ccc2858827118526360d786d31317142428287090e66262615487e492f314242838709118625e23a8c16f0595034e2bd85da804b034c0f482d1004a1d424c3c58d023508fe1108195041508f611f823c930b0aa413143058baa17642ed87e70b1a15ec227811b060a137a4c1c88b0b1a17644054981837e1f8422a85790b8d033602c80cd023525fe104819681eb03d4078855092fb11940df84530c7225ee2e587e089b714cc41184da92f30aa429b497788ca0bd4186835b09d612ec2274975880a14ca43cc54110f1222e068888a92e7120428b48bd917a09924b8c27104ad12f627084dd06de0d8c25e496f814a18863fc88a4879f04dc1e7415582aa056c21045878202103c2c3862085631e6428587a681e703cc158496d84560aac164496b880210ca264c4c90a6925a61e2875e92cf12fc29a441f86960d3c20f496588e6110a4b1c65f0faa219a4b0c171114517de02c85f692bf066c0dc81de92bb0984463826292b711f4179495989f21e4a0c6c1e7031a07920e3c1c703c90ac6158826292af1e1c00d80110032193216fc76f05bd255625884b712a71dfc00d8011003200724a8c4b10e05253e0bb8426929b05e416543d987b210824a5c043008204624a4c34b06a2137a19bc339066e) (ReplayFast.packedGroup 6 0x1e0c3bf8449106e22643bd809f012a1b74120822d08c628b42d348378f0613dc3c384fb0df213e43b780770efe027c04a835306b209440d78241106e13c2224c78309f61be427b878709f21dbc03b877f013e0254294852d0a7e1ddc22486dd048208b42d38459145b11f44c8875c889311fc0d7825907061122515c1af132528a61378254944f0a8c4a64743813e027419582910526082c3a1819304b12896116889a94470a6412a41d383a61bca0c0c1810ab528860df8266943f11fc12049558fc2142c3bd4699876625520e9c35506ae1a6203bc07703a61e0a50bc3f708611a66085869880ef01dc508c5050ef61424427871292ab143c3b9407780ee1b720e9c329065613dc0e9408780e6021a18ec0e504ad01de3bf80770f060ca4195895509ee255a03bca110efe0ca4195807703a725543c3407780ee09ec50e40778a0a027c27f86f9035e14240e9800f04ae01dc18e887080ef06bc04a84fd0ede27c4072807694231dfc50b8a10943b13fc37c4a1194221e1a50dc2a10591284e27f8786942328445094a1985d20c42508c4ff0df206bc5084a1786520cac4aa4a1582e222aa509c4f70f05284623d827b03e213944384a0f84f616ea506c6e304721e82504c6e30db21b8450486e491e323c438c4a0b819e05c40f443498a520d242954a0993be1b9a503c2b304c128161f983fb1211280e0d5825892b7111c221834512b52806255844293ff0f940bc8405075226ba4abc4b30956255a46ec27f091108ee11d88dc89af12cc26b470d80261c3209ec01302792636026804f08ad091e1aa835908ad090e1218093048d0c1622e8304897b252425e431d88fe0c7246ec46b11b9236e1a788da92870d444c64551808a154207ac04301e919061a786408e1b09cc3864671801e250a035c06b0ce10f4624383d08e6f09fc39b42e789660b9a2bbc0470aed26d625889b493fb12bc4aa48cd8e562332301c7830c05040e06e81028603013c18042ff809e0bfa4fdc45f0472077a4fcc0ed00a2031c096497b836625ec220466d80d219b40fc821b03a527de07089f5835a095a4f9c12b015b02b403c49f1890200124f7c0b100e927b613d825693d70ba41c4488d81ee0eb44464815902a0982244c4890a82145a43cc1bf10f1173e17a83b10b9d27a637a89df0df919a61d482238a1e1e6a09ec13d002e0034198866904460a524f3c2f50c120e62035c48500d5279617489e3890a11024f0c4af0a510bf602782fc815f02bc03b81f493bf1174260833e93bb00e422249db8c120e524ecc2db0889253e1b5894e93af0dac212431d863a07e24eac4050729274e33383d70a39043e061810e93a30aac2658534939f06c40fc49cd85320a4a45ac1ad116915260d7854893971e9429d87a093930e1c1c280df05ad088e111820a832306440e949c787c226ba3fcc7f9014927164e289c70f160eb43c449c787720e9c3ca49c58d821b141d086c28e6f123403981f882cb0a641528736821f059408749c3825600c409740af83e202bc0fa49c18f4a13fc37f49bf84720b2219fc2f50752101419f49bd8f0612bc25b8602896b1e0c25a84ad0c0526ee0d58252937303041ea49b783421b421edc3db080610824dac46f088125ee179832709ad22f60b888b28aa306ec0dc855090f303dc1d888bc892f25ec33c43d18a820dd41888317006a01d405680af10f210dc1e88496936705fc05281191363159c33c49af8a6e2104210492f925e14d24d6c5cb04c1269647084c1125d155e2ab88e0933f15044cec47b0a2d261e26089868ad3102c260856893330aac4cbc2ad0add263626284bf0add262e165887502312606018803703e92376031836d1302237426f41bd89820aac0de898791c21ffe3ff84549303117417a830c92f313042274943888a110c25b82f292530da421249059042238242ec85d0c5d240e33980a491df06840f34859908610922e4c5c90881212e07283868f8f08d426f47b383020b3a39dc051044e07ba39cc2f511d91c9631986730a65135e23d8441068213d4275821f09ad1c8e11682d08d171f7c13346378882110c27485c980760bca10ec21d09bd164607b82a910b1163e42182ce8a3f1f54475443f82fe0b421ddc17f059d087610e844e867f113c31b85a1072909de11a860684eb08e430341e3849a0a0208bc2770e6e045c35a843f04ee1cdc13a8727090e078c37784ff0a021ce439682e904cb12c422041e384ee1cdc13a8727090e078c132872d09fa1ce429d833e84eb045c13a86b4867f12c44d582510885045e08b81e3067e1bbc280872d01c60374392433f822e078c07080db0e4909d618182770e6e09d4369833f0e5a0eec284873b0e110cfe13a82770e6e045c0f182650dde13fc39c847b09620cfc0da8442867f0bc401b844884cb045c13281e284ef045c0f184f909f61cb4377826581be039c392411784ea1b4c132845904ee1cdc19f86b5022e1cd423e8727078a203a08bc2770e6e13e439684fb0dde06ac27b8739022e1c9c1748447095e147c3de411789b209dc39b833f0d6a099413a86d303c6031c181848f0a1a142c384872f01ee045a238c80b01a613721cbc3c1072d09de13284810e4e11c439982770e6a116413a86d30a0e1424397870905ea26022b4c2f511dd09de23d826583c6099435a833f0e6e)))) (q (q (ReplayFast.packedGroup 6 0x1bf41d58a2494df05e40f44a6d87ae292a523ca470f35100e1378a6487b3100c1ec497988ba25e24f4c9e90e0529ae0d381ad0ca528d651a87a294d3069c0d68502932f069c0d6861c92eb25d4486482b905619724bac677105718ac415439b85ea10141cd860d0ce61824311817907b605dc04389750a6e2744263899691db101417a88ed1219184e20282f511da101417a839502f2101430986090faa188c165875107b605dc04382ab0ade131c4ba44cb89f61bea19fc2f5067e23b41ca84c7099614dc3048179055a188c04383db02ee15ba533c4f70f551dbe1a9876f04d529961bf84f900a9298e36982990ac5298620289c782f2271a52fc4f70f39297627b879294b7039452cc78d14af118c5124a5589f226c2529c4ff0f4929463d08a0d11cd293e27e8706949b13fc3d84a4b8a5a14ac2588546949313ec37e40438086011c1cd489f845a227a523c4f90f11291628984f908c61e32521c4b108fa110a520c65f147f1f5450e4a3d8cbe1f5451b8a3b89ee1e9251bca29053228da51cc4f90f15256627b8958946f23cc39849d789ee095c0d581b30c9905de0bb89d6946b13ec37f4a33846e24622aac16d02ea155244ec357010e109411b889c8ea30ab43a848df869a237a518c609145f0b544ea8744943f13ec27b8706943b08b44754a1b845a264250cc555123208ae11582ce94270d145094a1782de1082509c9b509620bcc01d88989077059414c8117045a20ec48649b189fa1ec24b4c0db01c218d248dc8250f15216627e879c906314043c5482589fa1e9240fc917129907a6116891a81b308b40d0817901b207a23f7c5bb04aa1fbc12947c787f6004400d87c6901311b4404481784e6073c13545b785e216da3f7c0370c691f1e00c864a8f0f02dc276478387ea180a029c1c900a50ed63c183a1076a1d823c1c78907521d7a044c069138604b4044803703dd1dee1de89688eef12bc223472b87f61caa3b9c2e90ac21f6425784b70e851dbe0e680a08ebb1c4c22247438022006400d861c8e570064008801b0ca506d600881b48e270bc4177870d8666006400d82d68df3006400d80110c291b76239856106aa27f236bc3f313791afe1fb87bc86af08e41ab42eb85d60e3225cc46d08d21d9a1abc46910390d561f987bc86a7012c026826a867308d421f432b8eca0ec43cb423d82fe2164165407780ee08f2008c0770021006603b8018864301dc386401b80ee006a044c07701110bee03b87ee814301dc05042c58dba0bea018c031071907de1c28039070d04861f983fb0c05027e05880b703ed02763d480958a161e6a043c4210672109203bc0870f0601dc27c876e80ef01dc25c875c80ef0c843c3809507ee021c3c1807706a60d5c233809d078a0ebc21986bf0ee6207c08e8826813b021c3c1809d0a25025625c80870f0601dc04a87730a161dec22d809d0dae144a04ac0870f0601dc3bb809d075612e43ae84670a25021e190878706a60d5c04387770a7a025450b876e812b0b140438777013e0c8443f8786810f0254195812100ee0d541a989df0eba123404386bf02fe0eb418b850900a21c4c07b82a9023226c42d9408782421234043432b8a0e1dca069c0d3059d0b16090827b0a021be204ec09d0f060254162871300ee130432a882110490b1604e85090f05091e22e83690f8d027e2418120813b197c3ea807709f61be43a188310e2602743db872a813b20c41908787053214b424e83210f0e0a6432d857b00ee08d404f809d06560b14148823f048e1dec22d8816848f091c090483186421e1c090826d10621cac14c8a11835e094a418c655104228423a1c4fb0df201dc32f87d50caa20843a1872b046a20c4389872b142301dc49b850d0ef520c615182c88e87197c3ea8077046a0c843c3829914361d0a40fc35506ae0e7a379c7d50f691b762ac85e68d3306b43bf44b982420d541a9848514310e9632f87d504ed048609086dc864301dc09086dd143a0cac190851909b212e427b81af10621e0a194c2c304d5091e23a82468417146414e412194221e0c27b812083a70ef40e941218f0e082c090431381ca28a2105c32b06520c8415082a5119a0c4c148829306560ca404f809d027e005c105431386560ca419082a5119a28443c1829909f61be2090c7870de61c4c508878300ee048435f869903a705c42f8412194221e0c03b823908d2207c0e98a110f0607541aa835306ae284c3b983af074a1d743b783f708660ba41c681210625255611c8469103d074e508878300ee11a40e987770472226a379c787143e1be44aa8777055228443c180770de61dbc1db81790be11bce3bb8a110f0601dc0bc85f10dae1bcc4cac2e901ca0e224aac077047226541548a110f0601dc11c846906a60d5c28984f90ede0fdc219816b059e17543ee882104c6255429b83910ee5287e50884fb0f0521760bf823910ba24a2509c35506ae042a3bfc0e104b5169e45483ba88931f744524195832a07421acc2390342282a069c0d309bd0256282877a80ef025403b877f06a60d64224847b09de027c120877f089201dc23d85a70df220de0d784428b4f1dfc224835906a601dc23d84eb0a76284a224c0770efe027c04a835306b211242758a1f09e1112603b87830efe112441b84f70f0e14fc3bb85a7145b11fc22145a780ee) (ReplayFast.packedGroup 6 0x2a0e28386fc914f175446745df8552177a06cc16f00861c5406c8405114d2a0616685d510422384522491d82ce04fa06cc043148e0364376827d123a0a84416829914460a4412980db01c2296e0c9862c923b2474522c5050e35247613e891d13571c744cec53b133924760bc82390982247416747f78fee14e23edc53b1355106e0df8a0682df296c47682a902de1e4446785d50bba1f74315866b0fc202720b7c8ed09f2106c3b6869705521e240b780a488370e3c285841a85f305e415487da82df0eac20282a90cf219dc33987d50b96168440d8a451012144c225839504c20be40dd81db0bce05bc1674a7f84660b3a2dbc1ab036618d220dc76d0d2e0aa43c681bf08c628dc2db880904c2171c3ee85c50af2175433984530a6e0bdc204841b0bca0b3c11b8a1894f706ac0d9861494eb02a42134a738cbe1f5415488ce8e570fcc3954835855220d2538c2a911f9163e11c858f125129be27d86f48fbf0aa414c8731119e1f7c50349cb8a321e844e589aa94c313e43d14a5f846e05d41674a5b8dbe294627c86e8948f13f439041818302291c3c4880190022532523c17907c226bc20285050fca1e5a0c0c1790e2a1c5c1f08a4682df05bc0c04a47880a26ba065c0d7019615441304a418a021c12483c9070cbd23b602184e68aef158c374441d835623b20aac94f02aa15dc185830903b20b3c20e85368b6f1e442db878c947b23043d484650ed128ee21d8528947306dc22b4a3785520bb251ac71f09ee1c82519c1b303561842476c1b30c5920b615482a50e1116de1768a4489cf1c7c27c871485db234432a40438a12010a02ac2730735010e02a804304e60e6c28682ec8737039405342ed80860bb402a850f00e609cc1cd84e7067d15d62ba865a85db01540218273020616dc28682ec8b6f0394096825713ee012c0d382d707110bb602180550b6e143c180848505d919ae202882c85db09cc081831504e617cc02982ed009a0b5a334c3ab07421e422dbc04300aa0cfc28785b709cf291c273866b0f51139e33484e70ed119a64ef87ad09f21e3a2dbc273073706bc23f825701c20d1a19fca390f45040e06d8105025901562848a3500aa153450f80558a1a143c1808043067e1ea43cd80550b6e040c517876882071aa435387530f0209cc33489df11da0e6c3d6811701da11fc2588993088206a416b80dd0642040c096806d03110cfe28783010086132c19f8a2f80e625d6174848506290cfe28784fb067e1bf23e2c04902590cfe20287050d061bc437b87010dea1f14230833e92db132c02a495993d21c02021c509008523fe3cb88f70f3122be2d681e68087010c3d188af147228ec13780e504ae1b8c51b8a230baa1cc405982a5051a04cc0d581b30ca6041406248af808628d244fc0c70495194627d87a28087010c32887738a1a1ea2328c65100861dcc07284f90a1a1e3244ec4050f2d1dce021850d0ba119ae27c878c8bbf177c4a644cb89f2132a328c0430ca2143437246658fea2532328c0430ca22904404850f0cca202427c866b022e0a944a685d510422434397c7970ec211cc3b9466b8e5a23fc3c446518ca209bc5118a41101219964ac84f713d61daa328ca4109f613e437d88090dea143c37e83ab0a26287c309c45908d225442b045d189f61c02021c0430f46174427d86ff01ca28e22e8c6e308c6143c309873109f61bfc5288a3d0a2613dc2e887c508061e92309c4fb0dfe09bc5118a3a851325b42aa82cb14660b42021c043051229ea2a6ca4d0f610a2602182890a9a039453a454d80861534287856308c6297c53981168a9b010c144850f0a9a1b4c37082a5121a10141d58179135e1ce41eb842f0db1153623181790a9a0eac457454d88c61cbc116899111ce1d84201879880870a2402180e50a9a29c4374454d8512010c072854d0086031c14480e50a1e184c1d58a568c271b8453786fc80870a24225850f0602010c3cd84050c261ec40bc83e50ca219a43b486650a3a12742518a770f591996332866b104218ac49a84230f5a0d6c3f6c2e908fa0c42328c3e5080a1fb431186250c1220843338395126a147417a87ad093a29dc3b446138a1e010c3cd84050dd21a9c3a987810c260a22201c2e909621942021c0430ac6143c52b83ab14bd010e2018a230a9a100c511850f00860eac524404388c6100c511850f0a26195432f865d0c121f543158a49145e1014021896d0ea213ec37b83a902f2227444d42898512227c3c881170a1e1e6c20283a112e90a26144883b12b20a26144840314b601544b482991375296e225850f0512174427c86df09f6296c37d482b8532094a144c2891076143c2e88a5d1056296627e86ea9057143c2258a451056297a41dc9b10f210a262018a7d0512227c37487050a1e09543cd81791075227e225850f0ba2227c52c86de913f227c36986e1054a298244fc463113d0a26511870514460a22415c405105529f612484fb00a929ee08b82a5129a1754410890d044529c60bc8705018e07a2526c4ff0e09100e538826f0e0a143c2018a4c94f31f54391440394e21e6c20284030f221ba435387530f02184e0bc87230baa208449a87ad096229dc3b483a98752184a53bc47d0ac129d627d86cf0dde118c539850f0df929ce1d5890d1197232c2894a7184de13ec36784630a1e)) (q (ReplayFast.packedGroup 6 0x11dc2a4402180020364021802104fe141428d80030a0e027c1d082a9129a175441080a5055225342ed857b0a361e5c3cc87610982091a1d0c71b0e3a1c5c4ef870e813f09fc039848d115a0c5c172809e80430084154800101b20e8427d88010f350e8615484fb0d5225342ea87dd104226140768537080219bc17487bd0dae278a010c0430cc9000606c8001074229743c883b50df60f3c0108073091a16842a243cf8742010c38a82a900021e4c52e87910a0e1e244ff875e876b000402b43a181b20e8400083b5004215141e784fd091a01cc01087070b43000c18b84e3106d0f3e1e78001092f092414f43b58742000428383b509fa125c15485070f3a1dac05286770b42275417a87f2879f00041d083cf01b1125e0218a46879f140427e827f0e0e283c3dd85950c990e860008a5486fb1c1c27b87048003125c1d082a90002036413f851b0f1e14143c684c1129a17543ee8821130a14e42d980ed08021e24001839e832301cc24688ad062e0d0404fc37d012602dc0c8809e8743000406c827f092e0aa43d983cf0742146c28281790a022a0c14c81170a0e1f7a1e7c7b3092e0aa406c800104fe05e4280851b0a0a141c1e789c70532101408b87df8f3220cc3cb43cf8dfa1c0c1e787008f67000406c827f0f660e842808a83141e16543dd87de8f67125c154800101b209fc3d98a0f0b2a1eec4e384050fbf141c30e47bb81c222d23d9c4970552000406c827f0a02146c28287030e02141c37e83cf8b6621043354001892e0364000879105520f3c1df875f0f661c2414c872d129a17543ee8a07036e17ca1e7c001092e1e4415480d9079e1ecc3848299103e1cb23d9c00109961e421e7c2a90f12132c38482990e5a25342ea85d90fba208440d8a070a6a144c226850b0f190d9625784428003125c53282a901b204443d9829909f21e043a986a7022e05e440f894d0baa176c3ee80b310420f3c2cb828d051624ec09a81fd03fe0804080857f0b06157c2a5857301020d9400082330ae11ece13c84f90d0d1dfe26085388e5f102450b470984f216ec2ca850314d21dfa343c5bb12d209522bbc351069e14e224bc0d9008623b413f85770dda125c416851b0e3a08d40bc8a808aef010c2808714892f09e414c85bb144627dc06d862c8753069c0d6862c81b3010c06c87190dc60ea43d284f70d0e1e8a1d4c0d9092e1bfc37180430e3215dc06c87090f3e1e8c1d486e300861c64154822d119e17542ec87d30fba208440d84bb04c2098c29b81b70e5e1e84258846f14ee1cfe22b850b05f91cbe37184690a260e4428587948e1303643718043109e1c6224bc49701b21b8c02187190d0f213c402449781b219421d4c0d90f16209406c83a90dc6010c38c84970dfe15de15485050f3e06fc3ef89a71395125e06c88308753036419f41db892e02920aac2fd08ad0366021870903b6055406c80430aee1a1c38587110e4205e41f2822d05a2175c333851d093a128c38e850514ee1c6c283870f07521c5a0edc04303b61c260aa85070da71b842f286d08d571f843ee85d511e5184e2f286ec83b705540ed85778552229c15487dd10421f840528758880f0a4448e829483b7076c06c8155008629140bc87230baa208438b84050e221c2c34383a90e1e24d4201871c83b7141c0aac04302aa101c2bb81db0e3e1e6c2f2c2a91001076e51a82a909ee1aac0ed879c880f055439f85e50552101c37486e10d9e10141d58179103e1b4c14c85c594da26ba203c5e502aa101c538879a880f17940aa873f0b8a03620edc4050756029433c86770ce61f542e585a1103609843f08407072a202428981bb11be076c3d945c58552184c07285c5129a17542ec882110360294404872e8b8b0aa43f087f90b89184e15486fd07560294339881b1012144c30986f48bcb055439f80430e3e1b4438b86ed0f7610142f2890d0e120a6450e8a4b0bba0f5c31588288bcb28fc33c41558bca15dc2f280d9071e1cfc0218a3505520554354870501ca0e2417488a710a31f74410826305db215c29b41558552287c27b80e5070e0e241eb82db05d21dac1df846d10120bb432a865f0cba1f7441087d50afa18ac131815504c1179606c873f0086179436886e90d9e0aa4072817907120ba436c83bf10a2142c37248518db2118442845e581b20e3c39f804313122a1415485c5120e202447e80e507120ba428587648b8b0aa40df8463146e1f8440485c70fba17140bc85790baa19cc2298a5f127a14dc02382f70812179450c4a858d0e1c2c37680e502f20e1c1c483d7140a0ba4248870f077e202428586550cba1c6c410862b13a2108446d842693131efc0bc89890e3d23f628587008f830fcc389473f8f821cfc0218665055213ec47e879a94b3092427f8a1f0f6105560dd8154933b13fc390473f8e7e1f0627d86e88e7f010c33282a909f605e440a81bf0f7d199627d871e82df159413140d982de010c06c86d10dbe14043678a590cca10143e046658e7e1b9c15485050dca130433285388e7f09f44ce4181928614d206cc16f008605e406c82a903021cfc27e87f3055213f446886230cd6177e283879c8303177c2028181090f141c3c441818bbe060424384050eb1121e20282a9134e141c3cc4181855214042ef8a850a7609f428b8507090e0ed40c04a85880a) (q (ReplayFast.packedGroup 6 0x1cc2f9821b062e0ddc12241bd835e120c0de89dd13d906f60d78483068d03fe29f847f096202ac2748664815711fc132409389fa1eaa048c5090ee501f629f86a9086210dc1fc83f105f6180c25a84d109e2086424d407982ea29fa031c027037a1eb4258853f06060dfc3cd806301c2036c2db844712b60bcc1928373086210e40c1841680c71ba411687810d4e1d4c16a83031446095c0cc85b7036602ec08280630b561754166816b024e014403c81e1012602440db832880c70bd41d1825d0c1220844ed83990a6a2744205840d01fe131c2bf85830b02157c2b9855500fa0d8416e80630b3e17ac05541bd8dd20b5411184c1045a1e04353875307460bd411d8569120a175432282cd09ba05b4252849f037a15ba171c48b09510b5623084650dd10b4e0d581b300390a2616a844e841f128c4d2417d8732183c2bc817b85ea25e2089c96903260a42079c1af1465009e014811306fe121c37f84fd0f4a0a6439880010d8a05c4013817d0e921dd443385d50bae1f74059882104be14dc0bd80d101e60a34452828b026e103c100820f0c3205441f3855e82fb0a940be8730822700a408986e306fe121c37f84fd0f4a009c0cc8a6104f6094a089c02914c200a400086c506fe121c37f811309fa1e9414c811702e2142438c886d1009044e0148a610052044c1bf84870dfe066447a871909fa1e944e589a9100908de0d5844282fb0a64412417b8e321424530411386fe00a4013882480530dfc089896d00020dfc24381130d620b8c014800106fe121c08982e30d620ee4068817c8227044c00080a902f6044e089830682fb05f43f583e1046d05ee000817b04e21acc13d86af02260a220bdc113000205ec08b82d30dad0a2611681790fc61d2a0bdc11309fa05ec0cc800110560c1c3664113854a045c000817b09fa0a241b782a906fe044c528826d09cd0dc6390826d0dd5044e0bd84fd05420004144856b02260f840cc829904b2031c4e6813302fe08b418c436f854a045c0cc882b02250a2615482a50542066408b828904f609c43908299139a09643ed83e105521b4438e8239018e04cc359817f06310a260cc825305320a2219bc2a90e4105ee1bf802702f613f400086cd060e0aa4144c5090e4107fe27e86cc82f7009c52a411389f21ec2013c6010512009c19b817b022609ec0ff82350a361e820ffc1710596175441080b30fba142438c827b03aa25c43d08a1105321cc450380f30516285449b82b5051a14dc0ff8137038a103c2f685a882f70aa4284871882271b8c0b885090e3208b4163817101a217642c685d50fba1d243ba811302f603344ae41138baa17642d68477022607740df8804866f009c53041ad835a069c00e42d387c20344152817f07720b4a013c60102fe0ee4144830705420a9408b89cd026603441f08319029a08d4116859b04be16342cc86250236009c1c0430782fe0ee406883e105a7253419b82378bba18ac0bf83b9060e0b4a0bec17f02fa08dc43b43378bb217742c6862b14ea046a169c3b9084e0f642ea85d70bb22084302858d05a50c1e20489ae85a70ee44a5857702360e0419b82d3060d0d8e1368a2301821fba18cc2d109260532183c3070cee0c6219ec4b108fe13ba18cc3710bfe17f42af84c90ab90a2630084870dfe0a244b6802905c70aa4033c5090dd900a6367817f00521c0c0338843059500a61f080d102fe0ee426c82cb0bae17642ee825f0c0a1634315815100520e02033c3e101a205fc1dc83d90e5e109c1b1889106de1bd424680670b1224b418c40678de21a0c4108180805300a40334027804e019a144c601090e1bfc4b6817f07721bdc34180d107c21eec44580cd0a0e1bf4335862f0c4a1f540038605051205441c085e3067a0b8a3ddc58d0bb21c8a3d9c8fd0df91806000856b0c020aa447146018ad60004300850713891cee4d486c68c0315ac00086c5138e1014300460d93aa183448146d7903e180628386c28ad70004054c4f90d95019e1dc8381084e046c0548337060e0dc4033856b0c010d9624183648cef14d433b8536890f14043c580010d8229f424382a91249121e4a685d50fba142438a88a5090d05be07b816e87bf244c50989b486c70f7c1b184268cef10244a1467182361cec16745cd8786232436043b581c206cc12d4191837e27ea021c0630aa1000606c8001008606441e786fe80870004021891a867f173414541918002294c021c00101b2010c37f83cf0321010e00080430e320aa406c833f04fe141428d879f0f420e6e48285d50f690cfe00086508323000402180d9067e09fc28d80030a0a06441cd83b50dfd064613f8190876b09fc24181af0a0a19c41da86530cdb036c12b466591720bca2d0c23511cd0ed6241827f0cd90e6e0008830867f000419f402188ea1112000c00101b20f3c010409f84f2029a010c02100020364021809f0a0a141c180839b0e0e1bb41548a2f0dfa27fc37a439b813e0084283839b09fe17943ce439b8042010c4ce409f80420df452c8021800203640218021076a09fc282851b0006141c04f839b12b115264a6881f0baa1e5c482879888ef1f7413143b5876a000406c83cf84f20e6a1dac04301b2000401086ed0e0a0aa40bc883505961bf42ec881b076a1bd417487bd13c60fcc48843b5877e144c23088fc848f) (ReplayFast.packedGroup 6 0x288c14880370182296a05ec0bd005e1c7c065879b005e26a43df40cb817a00bc38f82a9011a08e41d380f7087102f604680bd03a6143406541018eee00e412c40cb805e1ea405e808d047205c441e40bd8a1a0a9408b82a103fe0a644e68133005e13e40ff808d04721ea4260845f02e202f4068852d07ae0c6205ec239093a11c2046c4f9011902a62cb82b5012a24cc2d48585051a02f4080409586c2281a046c08d015211dc017871f022e1a9c3a98781012a032c2ea85d70fba02cc410825f140e165c145828d056a24dc29a818f017a125409b81c50b4616942a5855f0aaa01fc1f380d702a1032e046802f01521c7c26c87b8812b023408b802f01521c7c3c087530d4e11dc11c82c90baa175c2ed87dd016620842da8a070b2e0a2c1468535037224cc05e8495026e025406b8145028615442ac85fb06ce15c425281d7045d025601780a90e3e023408b847704720b242ea88210a6a02cc1468133051612540fd87dd0b2e02f450382b913521b2c15f80270baa208429a84bb0a6e100449980ed036e175c30281d50f021d4c35486a709b2090c04e822507220bec0b480a10146154432083dd05c20e02046c4f90a0211dc2b985d50fba00bc054871f03fe1c1414c851b03e626a43d482390bae16d412f80cb011a05b40a58095081a03f40ae414b8fba055c13140cb853205d403d80cb018e09640cc822f042212740fd852d052a0f5c099814e819705440a583d7026614b414a849d124d02363a9871f0baa20842bb87dd0196175441086a70ea60f743d4871f0bae18143ee808d08b2142c3cd820305b60e0429b839104c5080e14c8441088a26f409e85b6811b17642d6895f0f521d4c35385d5104215dc2eb85b5050e02342d882030a6e060418dc40b0129080e18d84a50102080c10a43dd87ba0f9c0c0451b8dd21b2c28d87048b03130426e857f893a14b2054c0a90ae6175441084f9022e24dc048457388ee1ed22b5c3c110b915a61d787388abb0eb44d94549854a152215cc2b911a90d8e14c83628113002c044423b8a7e08ea28dc2790d0d13c6152881e89cf275c50f410384de040a26bc27913ed134620c85cc8993075451e449987ee1caa110c4b112ad06561108194815302a40ff84c9005e126427c826f0b2a16dc41544c9853212661bf802f12d902a601780a888ef13e423b448b853227341378a29052216541a9882b01c2064c196813f01361f2223bc02f0d9600bc152811705521c7c0ff8a6502270a840b2826f1452044c12943d182e2034408a42e389ee1eb20ffc02f14a907ae37089a90e2d024e0f584f4805f07fc0178027012614041d1890a812707fc282809283ff14040ff42dd84fe21fa0ffc44b005e120c013837f03fe13642a0850706020b5416e8951132602ac45c83b905e617840f682e285bb009c01781ff149e0b562a0887083ff00bc01381ff0a0e142416e83d105aa0e9c1d1870309161bb21d1c53d10e10b5624182d485bb14f428484830a0e21c438186fd0dda0e8c154847705ab0b7443f41ff8a0e009c017850903fe216424c82d5148e188447044998a1212620ffca4f06fe06f40ff406b890609ec0d7806b015d12a622e82f5130d12661548a46892724144344277920a175413b448b855211de07b8235087305c4068887c87a31bf4441876085bb09fc13d86b084cb13fc35840d5927e19e2017c02706fe0b74017806f073210da037c47b096214f4001843706ea01ba017c02f004e0b74132853d01aa045c18bc6e70a0a168437240d5853214ac294834907e212bc49c402f804e0b7429e802f0a0a035408883990a0e25cc28482810a7a0c5c14c811711fe05c411688ab0e3a23dc38d43178a5614a41a483f1095e27f4484801b003200444d4861481ab0b74013853d005e14142408973000603541ba8399096201be18b84eb09ea01bc10f824081ab14241ec827d0a020f42017c02f02e200bc21c80d503d110e6017802705ba0dfc20b86f5086e10e220bc37f082e141423b87650ece26a441c44178a7a105a23bc53d08ee14a429583f1130627f223bc299022e222c43a892287a70a8441689cd052214ac294834907a61264484443993061c0a21bc53d08f612c4221844100760bcc1fc88b6805f00bc01382dd0a7a0dfc23d84b10c6d105e23d84b10a0a25ec221402f8a02009c16e85090a0a0f6420b802f07c31d9c4d48764805f009c20b80270a7a00bc38187a704fa11940df85170a0e0f843cc811705ea281c2e381e18af2114a017c2a9004e14f411c89a90c0e1a843bc874d0e02175413e87590fba02cc410851707c2045c5038597051a14dc0dc80fb079a17544108535097e175c23581e1005e12942fa44178a7a1c7438d86ed11ee09f408b851707c320ac14c8a3a87b31b2439d86b287a31c0c37689a90e010b7601382dd09fa177c1e886cd0dd60e643b585090e4221e43f943d189fa009c16e850106ee1c1a1dcc32709ad0e6600183d086ef09f44cf41c7831a071a185c9d906150dce45482c886df22943ce42dd8a0a0b721b0c28b031e0712194c6f30cf10c1e49e882312910b7628484fd0dd61ebc3d589a90e410b5627e87ae84cb14043674245930202ba11dc52b07e212d429441e1925e17542ed80b3104215ec146853709c204dc0ac836d06be250a0dec8dd035e120c0de87370006))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc3de805300ba011c14186e90e3e018c38286cb000203f41fb8769023a05ae0aa87ac823b0aa411c846b137e17542eb85d90fba1f342d68985049627e40f3405380ba1b2c031800101fa0fdc3f8816b04e604740ba80730c6a1214029411d82d601743658063000203f41fb87f10ed2143c3cd807d0a1a18d43d481c903520bd44c981970f5a07ec22e80a3023a045c08fc33f126d047602e816b01fa1b2c000806307ee1fc403e86350352264c3d687690a1e1e6c28687a905ea11740e481970146241432284c104e61aa410282fb046a02de2c084df051e0d6c045843301da10043fb839c814713040e4818b00ba1b2c13981d504ba018c00083f70d521e0435382a1054a0aac1c3808b022e042408f811d040a07bc05080b7014610cc48c84010b4a070c392845482d701743658063000203f41fb87bd02d505d607182ea82d701743658063000203f41fb87690dd2143c3cd850d0f52132417a81550f5a08e42608979043a18e4319835b0faa19cc391893502d625aa0aac53f122501f6178807c81fb011c02e854c80fb038c1c6403b80760b5a037c531089d018e023896d00bb011c03e805d04fe1414241800111ba21fc031870109fe1eaa031c50900c605d428484ff0c161c82031c6ed0c161c0a02ec063008e01f4037850900ba1414372405d80ba000407e850509fe1eac0a8c3f702a103f602e800102aa1afc28287790e9a1c6c3d38765055208e4303850708d617542ec87970fba16b4130826301f603f402188ee82eb13fc3d7415580ba13fc3f9406f808e01f4031805d000201bc29e83f70a121afc28381510207040c368860b0dcd040e081812282a314f448941238e3a1d9c4cd87988207130411c89a908be26dc3e8849d096e12bc26e89090c9e230c2df889e80df011c03e806300ba01bc37585090e420aa40df87e10b86171c3e685790bbe068412580c707120ba4444876a80df011c03e806309fe0176485844b00021b3c02e87030a12267c2a0847b0a0e1bb437e82a9037e0ee403783ef11ae12ac2b086f508ca0bd408184bb09da126c27580b704320902081c7ff0a6901be0df87bd070e1bd4091846505ea10d4200853703c219d202ec9a900cd010e02e804280c701f40318001005e142438a84ff0f2614143c6806f09060b72037c6df00de26a43c74063808e018c37d407d808e0994366874b0a0e1b0c28486b300fa1794362407d805e1b0428486b3055214f41fb891307361b2202ac4ab0ac1011e1248063008e0154365826f10e61e44072871f000201f43d681030f6205441eb83ef07ea180c24882a90ea6233c2ea85d70fba208433385370a6a147425382610fc206ec3d4831b063d054642587908207230c29f84b50fa101f638f800101ca01f441387b080fb03944f5876908d6000426c85190a8608e415486070baa175c2ed88210cce15ec29b84010946147427083d706b610c202ac27104fa1acc13d86af0a0a213c363404780aa0924031807d0f22039402380a70dd1011e02a824900c601f43c880e5008e1c7c15486a904ae233c1c485d505d210f43ee88210a6a12ec3f0826110a21ea40db815480fb0154023807d0206054400080e5104e26843754151800203941bb815113421b9a0a8c0e50a0a05444d086e50aae03941c383d7094614720a8c2a9014e1b42081c05500fa011c0ea810301b203941bb88270e421ebc4d487f28227032c19b410383aa015406c805500fa039402383770206141438d87a70552095c11c81b303560b2430a84a30bae274c3f8410380aa01f407280470206044c38e81bf045a0b242ea85d90fba16b412b8a21033203b427981dc822708e422f820e82070394154871d04ae08e422f84c10946107426e87f113a6191a03ec24900c60154023800100fa06f436f407d8e7a1c5400089a906ee1e3a02ac0470492018c36086cb00aa1abc35982a900fa1b2424485070d8a2004361407d8d5e141436381af0906141c12b89f10d86091435d81b7095101563a580550d8a1acc154850703b61b0a02ac74b0896267c1ec40478492018c03e80470a121e4402a86e881af039c06f864a80fb011c0ea824900c614243c880e504ae0e240d985b705d204144f98102808f14243654045808e01142294063805e1c1408980630e3e13f43d8807d005e009c0b487ad04760a6408b87810ea61a9c3d480d7048e1ba206bc16911e617542eb87dd0166208412f8597140e0abc145828d0a6a14dc0ad81b9092a04d409b84cd063e18fc32183e70102153c2ad80d702ea054203ec02f004e05a43d6823b0532045c3558a2b0dd1018e0178705022614340e2850f005e1ea40b487ad145600bc36581690f5a009c37488cf0baa208429b840100c61da41ba807c80c700bc365826f00c5071601789b0822700bc382802f054a045c154871f0d96044c4d8416989f202f4280802f0e09057638281e90dd100de14c8291139a09b40ae825304aa16ec1a9803701820cba05ec4f901790576136823f04d502f605e850b0289055e3fa8866817b02f4017871f0f5208d40468171055220f20a2c02f0f3602f4017871f011a03dc1d382a9089216241e840bd811a07fc01780bd0dd2051411a8171059e1754410814b91c21dca0a2c2a1054a045c1b189cc817b13e405e414382e20b3a065c2a1055220b44e682991056) (ReplayFast.packedGroup 6 0x5243b041eb8f3213c43d0402b83420244235802a834306840eec151086d068620b80fd0a1214140d083e10e1d068603281ff047205c4437832b03f103f649081ee8197032c36c86e1076203f4371816f0a121b4207ec02f0dbe14f41fb850512261b9424986e68197032c0ee81eb044a024403280fd0a76244c1eb819d82e20b2c2ec85dd0b1a18ac08d80cf0dfa204c37f40fd843a0894048811302e208e423580650342225a064c3a10e3100b611c846b00ca1d1434d879502fe0da407e8895072e225c069802d0192067426082c4844b14f41fb87d10a0a244c11281eb83d61bd2112c49d041e08760f58702841f11ac11c82c90bb2176c2d6857b11b2137426081a10e01032e14c87db041e032c3b087670ec6142411c85a70e1d032e3ed820f0a1214140eb83a101961e6443c87a6841f14f44c78417040b14ac1a4852907e212bc16f41e5890e1bea0a4c2390a12285438741198dc602560bf8852805701940b88205112e0b3c08c85d50bb21774410858d0b5a18ac2bb811b0a120794015809503fe23c446380f706da15b43ca8149084d081611c8a0d040713c43cc41ff8dce1e6438e8065076203dc0b888610b2d07e61fb853d059e17542ec88210b1a14dc08d8401018e10d421887cb068202d41bd41f3805e1e2a0f7c02f0f1d07ae0d081b882271bf437f840502fe163a065c0911412075c4d4817f113a163a033c06f008e0aa406581130a0e00bc03389250a121c3c38b83b102061c640bf840503d614ec48983d7140a033c21083650c5e06642df824a83d714141d041038a7a0fdc3e885051226127438d871d02e21174260823512fa1372065c507008e01bc15281170552044406585090da21c3c38b828102061c64202856b1355040e023811100de0a9408b80cb0a120a0415481dd00ce14f44cf850502061c6a0eec02f0dbe1bec243843706b21e3a065c2990195044e28c827b0a12044a0bdc0cf0b25032e154850907a61454065406f82f601bc38f81dd05521aa40f58867008d07760bd806f0e3e1e6c42d804680df05ec3d88a4d02f601bc0ee850d0f5226c43c88047022206bc136825701ce037c31a81c902e2091423f884d0f590776287817b0f6226c43c88a4d02f601bc28687a90ed2011c3cd83b1054206bc1368257018e039c06f81710c6a022c076811513ce1622037c17b0dd201bc287817b0ed2011c3cd83b105fa01943d887810d4e1d4c11688cf0baa175c2ec88210b6a199c2c685ad0a6e14d420584bb031a08b40b880cd1166046c078855903ba14741f581490bf6125410a41dd894e12842fd418d833606340ee845914721322037c17b0dd2143c116817b0ed2011c3cd83b102e20b442ea86090fce14343b487a909920bd403741db8ffa1fba0e9c02f0f2505ee283817b008e1e74284885b0e4105ee02381d302f6141c0ed41eb90a217520edc509090602440ed817f09fe07a443881af04f6151412b80c70886127427281f900a2046c2c5866707ca14720f4c6ed0dfa0786154816e83b704443ca8719055203dc27f86ff00d6219c0db868a83b312cc220409181221d8c04883ad0ec1075e3b187950e3221e43cf41d389fe011c0bd81d30a121bb4154850710be1bf20e9c509022201ac16a81af04f606dc12b85050a0e031c0e9871d0ece1e6415483b101ee05c4431826683a7074c38d82350eb20cac15480f702e221f20e9c1d3055223844d6867883a713043878717046a0ec40b8830505a105ee023850902f6141423d850703a61b4442d86e083a708b40e9884f0eb21d9419580f700ca22f20e9c70f0e361c5c032846507620bd40b882d10fae17640cc85eb061505ee282817b0dce1b9430586d082f705ec3d3871d05522344434417b8472128c0bd87650ef21d3438d846b0552181c2ea85d90bb61f742d6857b0bee13841b6895c82f7128c11c89a908be130438784dd0c8a141c3f3817b03d5071601786de83871e3c0dec9a90e7906ee284802f0e2901be037839481eb0aac07a85ce837305c4067852f059505d641087dd05da165a08cc8770231047e2b288a4823b07dc4e440fd8472198444983ba80bb01742b285a703b2099a05bc6fd0dda20fc37f40a981ce037c00e40958e8a1c2c02e874881230f041d8879480c700bc37d405d855203dc2ae404780ba1b2c0008063008e1eb407e83f702a9014e1f78782808f014c0cc805d008e018c04880950dd2028e2428004812b0684382409180ba011c031870501fa047437486cb00020fdc0ba8091023e1c7c08b82a50316136402986a70ea61ee40d282350baa239c3ee80b3104202a42cb82b50129024602e811d0dd21b2c031800101fa0fdc0ba84d900a6066411a809101461c7c42281b712fe065c10284d3016e1ea423a873e816f239430340a387ee05d43b486a90a1e09cc0e4879b032e143410287a905f6130422e82f5120a191405b409180ba047437486cb00c6000407e83f702ea1da4029819905521c7c28781c90f36065c04882f508ba028a08ec05d008e0474382411f822e0a9402981990392065c0fd811f012105d603e87f10c6904760d08052812b025407d894480a7017408e80fd008e1c14365800100c60fdc3f8807d0c6a06a44c987ad00a61c7c15487b5046a175c2f487cd0982092c3d480c70bf2230c4de411d80ba018c365800101fa)) (q (ReplayFast.packedGroup 6 0xb4246804100d501be033802b0532045c03789710a0a1522037c047004a00ac0b88299022e142403387950e3222ac4b8823503d5019e0158009008e044403384810082145c28481e313e1010629187bc80570094023802b0f4a1424390883f0bbd00ae2838009008201bc2848047004a00ac27f80b68083141c24b800900de12040208025008e024428480b7012a02ac00180928157120428b824d13e1025638e883f0f31024e17487ed09c61102048c025008e1b8c3ca85090e3208b4154837280df141c033c025008e00bc3c4878b107e2492020c025001213640b485450902141c020806703ca01ae28282e90a2e0c0418a81ed13e1019e01284d90a8a21c4020c0090902009426c8545008e044402082490a2e142414040418012009426c85450a0e120402380410a2e14244f8824d016d01060b486df0a1206f438a40258012011c088802f004a14f402084810d7e25cc3c78375073212c4049899280830024012802f008e1afc28381bb10321e22012c497004a002435f8025053e002417489f104a20e22015c1af13e1009600480470222009408b8063005200bc282878f046a247a012c0250532018a012c009008e04440b8829f0a1200bc38a82a905961754410802500530b541cc40258e2a0aa43c788e10e7900260378047005600943828041001206e40cc802913261eb2014c02b0ed2011c0b880250e0a033c01487a3078200243f585d90b1a046c03085dd0c560f6c2ea88210d4e1d4c03583e308120602004c02b00120aa4287871e8053011c015806f02e2002401480250d5204441fb882702aa07dc07480bf0f5a19bc11a840105a2143c28585d50e3e1ea441082a90efd010601580250e0a011c067817102b900a6015896d004b00ac0378029004a019c02081af1496096409083830eed019e0158025008e002408880410a1e0a143fe85b704a501060158029004e1e42014c06f001200ac35480470222009411d87ad02d21e441fb838512561c4c2878411116204343374025805601bc14c811702ca0024354804710ce175428781750e3d0026015806f008e1e6c012811709861e8c004823b00521eb2004c009004a0a6a014c025022e00ac152879b008e1ed411a88e70baa1ea4224850d0e3d0026012811700561e6c00484f10f450026023802b00de05c40128117054a1e6c16585d510420024374844914560242004c025022e0a94015804702e20b2c2ea88210a6a12ec2ec85ad0b1a01bc3b4879b07620bf4353875300ca08b444580cd031a262c455879101e20fdc00485a902d6238415a846b038d00960158769008e1e6c1d8806f004a1e8c014817f080a1e440208a4b07ae108431787d5129a011c0bf8405084218bc00387d505420a4c099814d05a2033c116870500ce1ba2020c02b004a1e8c02387690f360ec43c0875300de0a6438285e50e3e14343d482f50c1a0ec4202809505ea033c0bf8041049606940cf80f4812b05fc030823306d601ec0bb85710c51010620289db0b710096020802500561c1402380cf02e21e6c037815d059606e42ea8199104211244c980918e3e052c3d6402580560aa438f80410e0a011c03780cf02e21e6c3b487810ea6057428687a9004a1eb405584b1132614fc27481b10fa20bca012c0cf02e20ec411a8a0b05a200940cf85dd01ea01841b6807b0ad90106015806f0ed2011c3cd83b1053208ec3d681450f220fdc29689bd046a04f42db882b04b2031c0b882d1008217641e586e880d702543d14067808e017c0f0871e80bf09b40ed404180561e6c023826d0b221c7a015c50700d6017c033806f008e00ac28480cb0a76141448983d707f60fcc0b8809101920b2c0ce85d50bba010431580d31026112438c40d38e8a1e5438b87970e86108421388150922070446d40cb8a12024406980cb0a0a034c04880fc81a7141406940fd8f6a17542ee88210c5623e40bf84050b6624a43b240d38ec21e543cc8797046a05fc1b4845d0982034a015c02b00d6017c033806f008e0fdc29e87d1095e120c1c28713104e044431880e913721004282815101fa1fec3cc82770f2d03f628481030e1d032e3d0816f0e39032638780910ec205bc3b1406b8a0e01bc01583a304f6019c023811110e201ac0d7853b036e20ac08b85090a0a03244358a06812b0da411e405f8a0e017c015806700de011c01781e50f12249445287dd0baa1ed407f81ee80bf00ac037804704f60e8c43881af0a7620ac08b802f0f161e3c02f878d004224043aa85210072096a02fc17f00b308d4437402b8a0e00aa016c02f03c900ae033806f008e032c08b802b0dc200bc36f802d02a20462016c317005700ac02c8091005a141404a87eb00be175448a8760812b14240eb405f80be025403284b10a7611ec47985d50bb21f9c2f589771009017e37e87950fd617642c6817a805b024402f802d0ec21d8c48b88e880bf1e6404a87a0805b044c474802d11ee175441080a51009016601581dd0a7a016428287d1093a017c47b820f0ec9017e28287a70a12048a02cc02f01f900ae0d08091005611ec29d84b10a1207e43f581470baa019402f80590fba28c43ad874f0e1d07e63ca8719029308b450a414782e20b2c4c585d50bb2177405988210b1a18ac29a88f1023612ec07b84eb051a1e541ad8147084d00ae0d081eb0056) (q (ReplayFast.packedGroup 6 0x4c09083f7015600c435c84fb02e21a1441582990a5614fc35285f101e502ae35480ab01ca02ba090c0150016004c08cc02d0a05044e344850f0d3a1424354811307660d4c2868005023209b43408463101d046605786a882270d4c28486a90cfa09bc057c4fb0d09025627f837c80d701a44e7401f839201aa002c0090ba2048c00f81210f560a6404a80030f521c6c089852b000a1e7c29f87a7055208d416485d9103620bc0a381190d8d00160bc8113070e04843d5801f022600bc14c80950e36000c3d480e501ce037c3638615000a0a4415082cb0baa17643ee881b015e1b9413081a7036e065a002c0e50d8e039c06f861502421eac00f8113005e064c25880030f521e9c4508459000a2312089c01f02421eac14c83f307f61be408980e701be101c10486148227007c09087ab053209640d781210f56007c51183f7000602540008284803f0024399801f0f3e048c27b87ab105e1b1c08981450a26051e1fb81550f4e1ef446241458cbe1f5404a871b0546219a00fc0950e361ccc27b87ab05461de43a686a1129a13e42ea878d0fba02cc131826101da06dc145828d03f6063c0998135026e16bc53d8201032e185400f82f101ce17d43bb87d9066a1be2057c3c309621e9c2348512812b000c3d48a67005a1e3405780df012a209c3cf40af815e048e016878c815f000c3d48145018e039c07286150d8e05c4091826d034e072401486c70eca02bc1e28459110e1fa4076865f04d61f542b382a10ce1048e00187a9028a039436386e514f620342ec881b024613dc08cc1190a25048e22c8122828b02543cf8121104e1eaa091c0051181048600184f70f51025600187a914ce106400086c702fe009c3c681210dca025406f850f0f2e13c4399829904b2048c01983d70715048e53c862e812b000c3d48419012a0484013878d00021b1c0bf86e500061ea453d8357045a1e9c44d84b108b216f446041218832009c3c6826d016e039c06f8615034e20ac39984f10a1e1e5a08fc6550a25046608987aa812b1e7c000809482270f0c1e2879f0d7e1d92087c07308f207d2081c19b034617d207fc2f10366111a069c0d30d8d003e00781ab12b503f611a85130cae138207ac3330036004400c82d7070903c6159817481a7002406684fb0d62142c34a89eb01a618ea074c4fb0d61034e0d580d681a313ec00440cf856e0a340ac8536819b00b436040cb88ce226a064c3f30f8d02fe28f865e8007144400140b784da029a058c3f7070902ae02587c4813b09b44fa409587861b1a049c63b035606cc16c4091830a000203ac35f06da0602038c2a3114901be38981d880d706a40f8406788fe07d2031c2930a1e043c01b405f89d212dc220405d8366096202bc5c908850156004805389ee1b32023c4f7001100c6009800b0c9500b627c8009805a002400182e900621c7c1548047004a014c1f98121137a1ddc4f281710ac2066437482cb08fa11cc2ec87ad0f5216b40c84053805a1ef40044041800600c438f82a912de011a018c003008e0024012802d0d7e1e8c0bf80310e0a015402083f3137a033c02940558062000c0238009004a00b435f87a302fe0ba43de83890a4a031c029c9e502b900c600180470012009401686bf0f4605fc018805f0dd208b416885dd0c5601041eb8033044501060018009004a00b435f8a4a80630024012802d0d7e100c0184033875a204a018c0030f461eb411a804702e2088c012800302ca0a641668917022d00be14c852c805b00940018009008e1e440b487ad096211f4016871f0552009c29f837509ea089c0b882c70baa1f74280870514561ba445287e5013900b60018791004e000c3c88a41004a0024001879102d21eb423e84b10a7e110416d823b06ea13d4113804701a205c40b282c70bae1814287879b0a4e0e9c44740258006153402380030012009401486e905d21ec401787a3045a10fc2eb8667005a1eb423e83e50a3a1274220402f800600c401787048063000c52c402f80061ec40048025008e05c401486e9045a0b442eb8667005a1eb423e87bd00aa014a016c4a30a3a0f5c3de402985d212140d78444804b20ec001c5070a0a0024001848d004a0c04014802d131e0ba43ed8975062201c41a187bc805b00a42848047005a00bc4e08031055200cc4b7879c806713fc37e83ad03d100c639084ff0dd900be28480470006009413d87fd04a629ac1d4883f132d00b600480290602000c24682e912ea0c444f887bd03da10ac28b40298a1200bc02381110e2a1e2415480f7005200b40f989c5023d00b601780250a7a0812014c1d30006009427f806304f62842001c5070a0a011c088800900060c0424080308007141c02381c5000607cc284802f0f121c54154822d0b4d000e0018025131e00a2015c1f7070a0b94386402980121414017804702220e640e281ef0f1a26a40dd40038a0e011c0888009005200ac0168481000600c61748315062202c403a8033000900ae023802900120444015850905021414180848105d225cc18a8311016201d42158030805700a402b8062805314140238111001200a4180848105d20c5418880b113d6039c03a4029808e0444284802f0f121b7c38a82a901ee00a44e2805d03e500a601787150dbe011c00481110052070a012c50700560094004806700de) (ReplayFast.packedGroup 6 0x2408f8001034a05ba000c16f023e010400081d1037a01644a0877d02aa034437b838503ae0b6c35e802b0eb6118405a402b805612b429340b5869a0d2c3f483c50335000608f805912821df4020815501a21bdc00081d3016a070c018839f02c205bc1c380e5030d01660aa845b023e034437b80bd0eda06941c3811d01ca1af402c830704721b6c2dd826d0e220624154815680b3055406886f7023e02f43b681a5070e039435e817105320164394411f8012047c0c7865d0c5606320c7c18f023e055428984f908c21db43de875a831f047c0aa83d7083e13e4313876d10360fec1f98513033a1164230819f0eb5047e08f804101a21bdc1a7834b076e0f0c3b686bd01ca143c13c83870e22288c0bc83d70e52108c4218a26823f034437b8009023e0efc1db83c30eb607943b6411f8db6002408f834f06a2144c0c78654823f01040aa84630a0e1e02020c193023e01043b84193823e1dc41d581930c46063208fc771001207ac08f81e903c5047e0d281551282116c06886f7023e0ebc1d9875b0d7a0394217411f8326047a0f5c4f90ed907a60aa80d10dee0d3c1a8829902de1ca40d282a50a7219e42b487d50eb610bc07289230d79064e1a7834d13b505560f4875b02aa1b6c004846d03d505560f4875b03261bdc0d78155000a1df424e8009069e0d441a5846709b507ae033804d0ee21c441d788cb031107a60f481930ded07a60048067009a1dc43888189055213e433c876d0b9622940f2c9950d79075e07283871186075c0d241e3834a14aa037c32500dd018e2458062812b146404a41e188320ffa0eec41907f9076e20c854683b310641bc41d788321052000c4350001074e2188000830b06140004183830600020e8c4110001073e1f88000839710b400041c787de00020e2c42b0001070e1ba8000838310a400041bd882600020ddc3f5000106e61fc8000834b0fdc00041a38a7e00020d0c0970c2d067e2578560824312dc090419d8036006400885d2833715d41844193800613ec3c0418f904214ca0c6c179128d0626154857682df00b43b64133846a1e3a000c001000613dc3d140d9890a2202049c2e900e6028c0d481b107d204ca013c09301be27aa000c00900021b8c3d280d9004e1b143c5816f0e620a9447985d50bb202cc410881b0a6a12ec0c4849902f61ef43b14189854a12bc24d81fb051505be013878b0002036436286e30a221e940b786ff0532292c24c880d095e1764294881b0a8e29dc3b1817b88da1fa202ec0e100b905162588144800300040bd86c5005a1e2c3d2818909321ef43b1868f03010626362802d0f1605bc37f81af02f61e943bb84af05d20014347845b12c10606233896082f71e940b786ff14561e82015c499005505d604b849a82df000c328415b82b614da078c3fb07e6254a005c00b01e100ee005803a823b002c08e41658016272203bc00b00ed05760058662829b002c16b413980160cb2099c00b02710466005866e8143002c05040b18436074201bc099009100ce00580070c960c8c196832f000205d408c400780160c8c196832f0222011c32680030c0602c40ae800b02ca00b4281816f0cba18ac32f87d5065e00dc0038659093205fc3f5803305521874287862c800f002c00387d506460cb419780c702e2248c0a682cb119a04cc15089cc806f002c016850302de159c3ea8323065a0cbc1eb8659018e05c449182cb022a233415082a901da18b401b87230c2105de14c852a82eb106424c80f482bb0574289416f89f6187a0b5c23109b9059627b864c82bb002c22c82d7065a13dc27d864d0c3e111422089fd08d203ca058c00b0c960b5c1de869f0162140a002c8850009043e08780048127024c0024021804200120acc3df00090556123800482a31b74002414b902e00120a3c5050009051644c8004824726d4002412192620012089c965000903ee22588c0815f17e400240ab8c76001204cc1cb0009025e2678004811f073c00240678a160012027c475000901362868004809711cc002404988ae0012021c44b09a900fe22583008063112c17f401588de0012009c44b091d002e0048099012e023c024804b09f613dc27c86850d5a21ec01f80130a26002c072804302520fdc0c44013811e026404b84f910f6013c024845907da13dc35684fb0d0a1a4445f846708c21a9412386a280170054018808f0132025c27c887b09ee1ab400580130d3e0f1435f86908087023c04c809709f221ec27d884b0d0900fe32a88210fba13ec34280ab009a012400982a90a6a14dc1318261097602bc01f80050fc2238434080f300ce1a9201fc15b0cba15f432a882101561a34349803f0a16263423a84730d3a116423786810d22102c07d839107261a940218075061902be41080ab055214d425d808f0132025c27c887b09ee1ab427d86850a22097405786a3131a11d4142882f01b102be41080ab0fba13dc35684fb0d0a004c3f088e10d0203cc4c986a48157026404b80150d1202ac14385090d520b0c152835309f61a14137826d00621a044b186890a1a001428486a908c6143c00a800b00261ae428940ab8d12025c04780991176142428786a902260a8413480ab09ee1ab2055c6a9002a004c005869d0156194c1d5840509f61a1414c80150026002c32981790b8902ae35480150016)))) (q (q (ReplayFast.packedGroup 6 0x7c04686fb02c20bd450f8979031a18cc30f86730f9d007e036801704e61c0c0eb801f0c3e040c06e80c502560e1c0118183038e0502036c01704e6065a00bc13b071e005c08281090206074c026806d08fe27a2036c13b071e01344f4806b84e601dc00f806b0c3d005e081813b002e052c139808b00e2187c06e80c50a121c14202806d0ede008c0af86ef022624342b486f480db01b4048812680e309cc03480e3025900f617881b10079005e00b81cd020602740048017011e07240e682730c3e01cc03480e3057a01c4093401782760e3c08881d5002e0aec3778103121a0dfc2028009009a00fc2b48160802f022400b861f0206027606e80c502ce028416180910641005e1398017009a14243828073057a02840368091025d01ce09d840504e61bbc161890d02c615a4039809c811309cc044419780da0614097413b8a1e034437e80b701ca038601687888047031409d802301410276070876702d21d7c0cb85ef01c60274537419782d21d7c13984fb0dea03940d3825681c311fc27d86f5032e09cc0f185ef01c202720f1c1c9034e07d20cbc01f00d217bc0208a6e803f09cc0e481a9032e007c10c8077021209ac15e8a010419075e23f870280e701cc09741d38a1e28bc01f804c831f1134033418d834a1fc201bc04f0c6200dc09c41618df61ac43678a2f0de9044e0398130821f12c429640d982c2186a05fc2a310a901d623087e880e30244050404184f2010202bc1a50a4d00e6265803183c60024018878f0072116c02b86c1017e0a640eb80710a55015e02b80310f1e04cc01c80750239015e018813300ae12743c784a30f2614a401c8075853201d202bc00914ba015c14c80bf806204cc3c7803900eb239c39640578062002401c878f08b6015c38a826f0d8213dc3c9852b0a5201c625788a103d1015e0048a5d001200c43c781330072116c34b87410a560d2429484af03d20b7c1e388eb114205e42ed86c10af61c2425e86df054e1f9201cc00914ba00c43c7800901b21d7c03880390dbe01d40dc81cf031a0b7c2ec84af1036015c0bd80be80eb0024018878f08ce1a5c3a0852b053201d4396403980621e3c00480d90ebe119c0d7804f00420d1c01c80b70e2a04cc15482c90bb2206c033851309ae1a5206cc071001200c408786df035e036400286c114ba12bc09981b50a560a64396804d00ce1c5450a8788821f0024018878f00e2044c24e84a30f26075c087418d831e12bc16f81cf0a560a640c6418f83ae0636479872c822700240238793024200c43c7846900e21a5c3a0818d039e0b7c25781d702261cb40cc818f0e8d063600480710a560a64087c72d054a074a038c00900621e3c03886df08d208c4288810f0e8d01c600480310f1e0634233875f03d629740d780d90d8220ac39683390baa013403387dd0e2a01c43c441eb801200c43c7818d08ce1d7c06c86c1035e00141368715026613dc3c988eb0baa17643ee858d03d614ac14c872d00e21d1a0f5c7150d82149412c8067018e22343c4418d8f1e06343af80d911421b020c6c1af000a12741b483bf01f904764dd811c828f0a8c355411d8b2a0ed4281410f8cd2226a085c4b103ad00c612480470f2600c436f818d132500c6085872d054a00c423e8009021e051c05288f30baa17643ee88211036106c29a85130e2a12ec27581e50385042e08781d703c500c6004810f028e1d7c01881eb0dbe0474085872d14ba075e14c85288217002423081d711e610042ea85d90fba206c20d85130e2a0ebc0858788823b07ac36f8009028e1d7c230811d001107ae08781af1459078e0238792828f051c087c04709621e4a06cc1af04f20364087866d0132140a0a3c1e3028e1e4417380150492110c2208237007606840238793033e1cb4278874683c7002400a81eb0882015c1a2804703c507ae2588a5c83d3073c0dc82de83cb1444334850f0f11078e489879283af0a9447d415787661e2205fc6c10a2225b4025875f0472055c05f880882af012c3af80a50d2e1d0403a872d053201740eb81b9036a0bcc3bb81ab0066036c514815683af012c3af802f087620ac13781578e2a0aa44aa83af0e8d01d611c82a511e617542ed8955016620842bd83af0a6a14dc25f80cf051a0f3403a840f09c21864252815683a70684052878f04720b242ea85d90fba208440d8513037b14dc03387890722098c0268714836b073c0dc80b48343068452e81a302b1068600a81c309ee1e4c0d1805f0341029622c846308d211b43c7875f05ce02940e18a5d0343068c48981a1039e0b7a052c46308da1d7c234878f05ce116427b87930962290c22084fb0df608dc01d819f0e5a0a9447985d5104202943a3419f8df60a64017813d03b90166174819b0156009c17385c100b10676500875c8337071c3de419385d2067c3ec8018831f08b415288f3125e17542eb84bf098a20842da8537045e085c0408640831b040c0d7802d0dbd040e01686fa800300040814189800226620c3c0010aa105be000856e82c300042a941578002157a0aac0010ab503be00080ee823f119c36c411d8d821dec40740bd81a21bd205ac019003600440194059803606d2020c1af0cd900ae0d78004804f012c01382e9015627ac18a8311035e06cc07289ee804b012c2b0400180021e1427b80250003) (ReplayFast.packedGroup 6 0x34437d81db009228ac36f4049801200ac152805900921c5411681e5113501260a388010e8d00ae004851100720a943c9859d01aa00ac4aa823911ee0b242ea87dd0166208448780cf051a0f340818135009a03c42cb83910b0d00ae00485110072167415283290dbe002428880390056040c2ce82a50a6a24dc25d804f009a08d407882c90baa1f745038067036e012417e80d10be61bea06ac79301aa00240818511007216741528937009a08d407882c90baa1f742cb806701ed02260cd82e9038611f43f685c100de0222036c06d09d5048e0e38386814b27f411087ae80b3016400484630099016602c8047001211a438e846d0e1e118c390812305d20292097c0ad0206287a096c46d0972049e081876a80b3016442440a5805a0292084c10909ee1daa086c1c90489042608886950212143c38741098786044434a81030ece019c0b882a91099039e06f80e70c3904161de815681ef1e2407b87148207000c0d18913034a25b40d18913034a00b4018403980721e42078c71502d21c72074c00901d2298a035c10500d503a6084802d0dbe04340d280f10226039435780e900ea2584233810281d300b436f8109021a06940744113834a0e1a086c2870539042607884f1054a1b844a685d50bb21f74410881b0a6a144c0c78a070a1e1b42078c02d0dbe03c41e183bf0d5e265436c40f1805a1b7c07886eb034a212c35783c502071ef436c40f1850e082a06bc0f304ad02fe1ae816e81530da41df830e814719543f38978800f039406f80e7000e035a03ac00b0dcd00fe00d8019002200a6003864a803b1c3c05f8760801700a4364800b00ea1ebc01f87030532007203ac00305c500fe00184fb0f5900a600187ad005213dc3d740298016000c3d684fb0e060a64016878f005205c4136871d055201d40ed8103034a044416585d513fa268c0cd803f0f3101d600580030f5a13ec381829902ee14a425780f08053002c00187ad09f600b4381878f0532028a005c09d00161cd4014871d0a1e080a014c2a500061eb427d87030bca289c3cc85d50bb21f74410881b04c214d40c7851307860f3c364400b80061eb427d87030e6a01d4152801d0d9200b40b888670f1e1754051826d0e3a02fc3cc80290015028e2dd87fd0152042200ec2790d32007203ac09d014601d436440a380061eb427d870301ca0e1c0d2829c80eb1cd414e81a500ea1c74151817110ce02fc2ea87990f7a002a03ac0030f5a13ec3818735054a219c2ec881b021a094402680a300ea1d9a086c0030f5a13ec05b8702803b16ec2ca801c821306b412d4093890a024a07ec14d0711034e0d5803a819b13e41df8078819713042ce405789820aa402b40c980621bea03cc4f7143e1dac4ca879280af1f8423185c70af2114202ac49d02d5014e02a80470d9a00ac065810d021100ae004805300560344358402b819a069407486c900aa002433d86b70056127425784b7016a08d41e3819b0d76119c02b804d0d660aa428980fd125e19541af836d0fba20844a1815b04c5015e02a8009098213744038648805703340d280e90d920154004867b0d6e00bc35a82a5046a255401586af0cf219d40d787d5058215ec00282cd00f20a3414584c108b605b409b820103fa137c497833b02dd015602a80570d92002406680c901a603a60d1891281a70efc1c282e90d7503260d280c9077e1aec2568a7680af0024029800901a6033407486b5054a238433c87d509f61ac447b86af00ae1edc35940578052015a074c00901a6116c26c80cd0196069411a84fb0d620a64074857f0d660aa44d240e9834a1ef402b40cb8196002436486af00aa042406987c31352143c35940cb8012014c004851103b6033407480cb077e1aec3de852513c903a629589e10191032e364800901d205e400480cd053206bc35a823510de02ac06586ba821b002451580e882131abc08684b10211043600486c902f20d5a02bc50f0d2900ae0048535019a043402b81a30d9213044aa802b0d5d043608481af000a238451586c88213033400486af045a226c231846d004a1aea081c1a50a5903be00187050a26000c38284f70e0e25b4077870308ce116c37a80250f6624440268613033503be001896d096203bc0d1805681df000c382896d08061bd423080c5809a025637685e50f65024600b86ec80b3011c0df8091071e00242368459036e016425c876b05fa012404b85e50346023a02cc091001211a422c80590f5e025404e40ad89f61c0a04ec02d0f1d02562b089fd0bca066a02cc1bf08b2024400481d50bca016401681a081230024234846d037e011c03387610f3a0544070408f8246244c3e08158811b025c03382fd0091022600d801100320b62041c003012901c6001870507860ef41e286fb0dea01c403bc1a50f7901ce28780670dda0aa4482407180060df2036c78703b101ae09580ad025901a60d480a280c3131c0b7405b80b60184077403f83a2046408683d4807b0fcc1c24023896e12bc00c401f81ca27ac3b04017802e09cc00f806900461bec071807d026200f40dd81850105008e0b4801f001a005c139870303ae01ac08481831385007e00f81050212008c38181d700d5008e00f80ed001204ec088808d0df6074c37a804d075e0bd40be401f8012005c09d838f04e604440ea804d007e)) (q (ReplayFast.packedGroup 6 0xc004804d0022002c00a81a51096004400a80250206019c17e8005015a13ec37e86ed0dea1b3c1d782a912a9001600581a500fa040c0c6804f003a005c00280af0076110200ec04f00160cc40918139006e02640d4801c802b002c0338021132a0f3c3698015005208b444d89910756007a00bc4b7095e02d200ac02100ce002c1e786d3132a004400a8017004600bc1f98027016900be31e8a2508da093a013c02f032a023200ec4d3043e0492005c003009a0024030801d00a6040c012802b0066002c0d78029050a203c013400b80c2007402980250056040c005870f03021c72005c061003a00cc012806700a600ac081800b00520a14415896100ea1e640a4873480170094015810303aa002c0c087610552112401cc5d5007100ce033805300b20094081804b0066002a012c1a5004a066c09084af01e9012e0818029005602b4289865f0faa034413a86ce806700ac05e84670a2619544d18050803b018400e80330096018c03586d100d21c3a035c5e500da019c370806988da2892025c04b0242019c01081ab00d2179420e80df032501a607389ea8043019c01084fb0dd900ce029801d015601840a2802900c601a4368870f0e3a05ec32b803280d302ac0a280290bca144c32d857b00d601b4037803386d200cc11882db00d101be03386e080db019c3b0406b828a0ac2034c8d3088d007600e81af00b2179427d81af0f6500862f28a48803b014c030801d01a2025200ec021009e110c257871307e6051400580ab00c6076c0bb817312c2119c033801d022d019623f800a80c7019c3e1401194b20042030c0d1002100a625c80750972047a008c003009a0042013c0e90ffa03ca008c063008e1c8438387b10d9a00443d887af0d9a0f3c37589950ed60aa44aa83af00c100461e786eb132a1dac2368a1b01ca048c01383cf002a06740d981ab02ca00440468097016200a2031c0470e420aa40b882cb0baa1f74033836e80c3019c3ce405f824e1d9a02ec6df0d5e03a418986d080b701ec0a7405981a21bb202ac05511ad00460dd801080ab0cc419381e1095a07741eb84910d061bc40bc8a770dea0efc404865f0cba1f54315894f084e10841ae83db11b60624115405181a21bf2019c065006615d40bd404981a21c1a01cc94d0592040c11a8074806b0f0c018c7eb0552200c004402d818e001c08d81150316016a00cc00f09b2039409180a501120c7407f80190356059200cc103001e03943b580030f620064053831d01fe1bac0d5864d005a04b400683af0a2629cc390402d8206000c3d8879d005a07040078a1f01ca04c40958389020e00d40a681ab063900b608180030f6200b408180030f620c0c018402d801e1e7408c8107143e039418e80d3071100a600c84ed038a13ba00cc4d90052011c0524011838e0394008801b003203f2014c1c7001d005e081808f0962005402f809700d9000637a8001002e1c0c0628102802f0004004804d0dda005c1d280ee802f0ebc3d94001878e1bc4341800900721bd42308001098208d400b84df09ba0db419d849f03121f4a00bc0090c8a192440d80ef075e01cc37e4001801200e437a86f10d061c0c081800f077e03bc32a865f0cba20843ea862b129a05e439182a90d9e1bb40eb80170d620004016802880730d54007402d87e607da014c00908c20f1c0ae88b1080224d403a810313220efc3a88179010e08a411980610a650006004802d000201a437a807101de06a4221850f0dfa0bd40518951143d003600680288067119c054403189f201e2017c4ad02e900ae1e28108805303740354023864e01ba007c02d0003011c004851112da1e4c0078103013a000436f802b0e5a0a64011870900a606bc415826d0e2a00a42ea87dd10422384452874680531e4c015872d0532000436f800f0e12014c01181030266050a007c00909f6144406481db09b21e4c000800f0dbd008e3c9802b0e5a0a6400086df05420aa40318714801f1bec515809c80030024288896d0f2600ac396829900620024288800f03b6008c01c802f013a016400082910542233c4aa85d50bb61f74410857b00aa032c0de40018f2600ac3968299004600a40248001140600ca014c11d04a626ec0d9802880031a5c3a087930012003c04e802b0e5a00c428881db004600e401782990afe24ac25b82df078e07ec0008715009209bc07540018472016415486070baa175c2ed87dd104216d42bd89670426085402a808100f600044a180f904c501263c9802b0e5a00c40048511001e076c0118299007200bc04e805900ba014c407880b020a176c033857b0196015201cc299036a073c20382090a0606cc08040238f2600ac39680310012144400781db0176003404e8239053201640ea8243027a008c29681b50372072c0e280850092036c06080530072203c0cc81051056143c1424049817608e4015872d0f260a6402c800904b209540cc803901860124137850f00a6204407040498472016400481d50a221c5414286070252176402888ae80730a643a089cd052a0a840fd8207119e175c2ec85b50b5a08440f381df00f601fc02880b90142054c15e81870e29003e3c98103096200ac3968299021e003c01880390066092402c8009045a067c4c882e7049d00e602c800900ba1344512402b8012144401c87930056) (q (ReplayFast.packedGroup 5 0x15c51a400d800e000400980e504de139c4f5800c802b001c000801301ca00441c381a50ac5004e1e780068017001c00280110002039409180030016075400a8103031a06944fe82d3085e004c2214015800a001c00884f70f5e00040058003003209bc4278a348017001c00080e50022005c27b800a800313ec0038005002a007400f84d901ba038c30f8a1f0472130447b87d30dde0a8401082e905de000400d89110412126c14b8043013604fa010c011034a0e1200fc011025d007627d80050022287c08180ad003a0aa44828038802b287c08980118012001400a845b046a007c5128991075600443b0850f00ae1c3a008c007132a004200fc005000e004400f8015046a116c0728991013e1b6200fc995000d0056003800500220084072801508c608b45128991075627ac3b3824f0ec2042c2878727028e1c3a00ac015000e0014008802101ca0dfc03a80170962017453b801f0db10086003801101ca011c0108005000e000c02387b108c603345124021802e1baa008c009000a00840118231143e004447583ab077e176427d85ad0dea1bf4174803d1222111c287819903221bb2011c021015a00441df84fb0dea1ef4023870700420fec1f98054804313ec00380050d9e007404986f5003f11841df82f90a25007600380910d9d005e003804104f2035a00ac111000d004652b8004800f00140048053000e05c400884c108b608d445188a105a20f141d987d30baa175c2ed82ab055a1f9c410825f0af60a24022844f126a137c26e82f70676127c2f380d902aa0f241e6805a802300140078075045a118c40e84f7078600ac03b87ae800f003c00284d900a6002400a80890056001c07d85130cbe1f54023880d0015001e002800900a60054044802b0206004426c81af00ca011c02f84610a26197c3ea801704da001a00bc053108e1c82003c0b7021a001a00ac0050022014c00483c3008e005400b801d021e295c074401d800a00440238053002a005c258800902fe0f0c1eb83fb07e600fc2488a7701f6144c512889b0cbe197433f86d50db208a411987d50c561d441ed80bf084d005e002800900a60f0c52b86ea802b13640328a2b000a0754004817f07861d5c00a80c7000e21943b584610a26221c4c8865f01da08a43ea8567129a00b4150872106e2022a00ac00500120f0c05b8721055200c2008c00500a60024023804902060f0c068801114ae1b3a008c0530012011c024810307860344077865d0c56197c3ea8655104205fc008850f00a21014212835b05a2089c29984bb06790046041804902060014004805300b20aa401a400b80ea040c3754005801e) (ReplayFast.packedGroup 0 0xf0012001c0088001000606944254003800a002c00a8003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h58 h63 h64 h108 h114 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u22 Z1032 22),Z2382,Z3696⟩,⟨(R u22 (R u14 Z267 14) 22),(R Z1441 u96 96),(R u114 Z2687 114),Z3900⟩,⟨Z515,Z1817,(R u58 (R u57 Z2956 57) 58),Z4029⟩,⟨(R u32 Z778 32),(R Z2139 u41 41),Z3425,Z4126⟩⟩,⟨⟨(R u1 Z36 1),(R u71 Z1167 71),(R Z2458 u64 64),Z3757⟩,⟨(R u71 (R Z333 u69 69) 71),Z1553,(R u22 Z2762 22),Z3929⟩,⟨Z583,(R u101 Z1889 101),Z3199,Z4048⟩,⟨(R u22 Z875 22),Z2224,Z3460,Z4149⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1229 u86 86) u96 96),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3823⟩,⟨(R u65 Z418 65),(R (R Z1602 u96 96) u127 127),(R u63 Z2811 63),Z3951⟩,⟨(R (R Z649 u69 69) u78 78),(R u101 Z1932 101),Z3307,Z4085⟩,⟨Z935,Z2241,Z3572,Z935⟩⟩,⟨⟨Z159,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2655,Z3866⟩,⟨Z480,Z1730,(R Z2885 u64 64),Z3991⟩,⟨(R u71 Z736 71),Z2024,Z3333,Z4106⟩,⟨Z993,(R u14 Z2342 14),Z3620,Z993⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1067,(R u63 Z2392 63),Z3716⟩,⟨(R u7 Z305 7),Z1461,Z2691,Z3906⟩,⟨Z525,Z1839,(R u123 (R u121 Z3029 121) 123),Z4034⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3432,Z4132⟩⟩,⟨⟨(R u1 Z42 1),(R u32 (R u22 Z1184 22) 32),Z2465,Z3761⟩,⟨(R u7 Z341 7),(R u63 (R u32 Z1560 32) 63),(R Z2774 u50 50),Z3934⟩,⟨(R Z594 u108 108),(R u101 Z1895 101),(R (R Z3206 u122 122) u125 125),Z4054⟩,⟨(R u114 Z894 114),Z2228,Z3505,Z4159⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1288,(R (R u114 Z2593 114) u122 122),Z3828⟩,⟨Z443,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u63 Z2821 63),Z3956⟩,⟨(R u14 Z670 14),(R u101 Z1939 101),Z3318,Z4089⟩,⟨Z945,(R u37 Z2278 37),Z3578,Z945⟩⟩,⟨⟨Z181,(R u123 Z1374 123),Z2665,Z3875⟩,⟨(R Z487 u78 78),(R u114 Z1752 114),Z2905,Z3996⟩,⟨Z754,Z2028,Z3341,Z4111⟩,⟨Z997,(R u14 Z2348 14),Z3652,Z997⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u22 Z1097 22) u30 30),Z2409,Z3722⟩,⟨(R u71 Z320 71),(R (R Z1495 u89 89) u125 125),Z2700,Z3916⟩,⟨Z546,(R Z1865 u108 108),Z3052,Z4039⟩,⟨(R u65 Z840 65),Z2177,Z3437,Z4137⟩⟩,⟨⟨(R u65 Z63 65),(R u22 Z1195 22),(R Z2482 u108 108),Z3784⟩,⟨(R u71 Z367 71),Z1565,(R u114 Z2790 114),Z3942⟩,⟨(R Z598 u108 108),(R u101 Z1901 101),(R u63 Z3231 63),Z4058⟩,⟨(R u114 Z906 114),Z2232,Z3524,Z4165⟩⟩,⟨⟨Z141,Z1331,(R (R Z2616 u49 49) u59 59),Z3842⟩,⟨(R u14 Z453 14),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2836,Z3982⟩,⟨(R (R u14 Z678 14) u30 30),(R u37 (R u7 Z1974 7) 37),Z3322,Z4096⟩,⟨Z964,(R u101 Z2304 101),Z3596,Z964⟩⟩,⟨⟨Z186,Z1424,(R u114 Z2675 114),Z3882⟩,⟨Z497,(R u114 Z1758 114),Z2909,Z4020⟩,⟨(R u32 (R u14 Z770 14) 32),Z2034,Z3385,Z4116⟩,⟨Z1018,Z2358,Z3661,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1158 71),Z2435,Z3752⟩,⟨(R u71 Z328 71),Z1533,(R u101 Z2736 101),Z3922⟩,⟨(R Z571 u28 28),(R Z1870 u108 108),Z3158,Z4043⟩,⟨Z864,(R (R Z2194 u41 41) u59 59),Z3452,Z4143⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1200 32),(R Z2487 u108 108),Z3792⟩,⟨Z386,(R u63 Z1571 63),(R Z2803 u86 86),Z3947⟩,⟨(R Z625 u5 5),(R u37 Z1907 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4063⟩,⟨Z919,Z2236,Z3563,Z919⟩⟩,⟨⟨Z155,(R (R Z1339 u89 89) u122 122),Z2647,Z3861⟩,⟨(R u14 Z459 14),(R u101 (R u65 Z1698 65) 101),Z2859,Z3987⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z2000 71) 101),Z3327,Z4100⟩,⟨Z976,Z2330,Z3616,Z976⟩⟩,⟨⟨Z190,Z1434,Z2683,Z3886⟩,⟨Z505,Z1788,(R u58 (R u57 Z2949 57) 58),Z4024⟩,⟨(R u32 (R u14 Z774 14) 32),Z2059,Z3394,Z4122⟩,⟨Z1022,Z2369,Z3668,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1049 u5 5),(R u63 Z2385 63),Z3707⟩,⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R Z1442 u96 96),(R u114 Z2688 114),Z3903⟩,⟨Z520,Z1818,(R u58 (R Z2972 u50 50) 58),Z4030⟩,⟨Z791,Z2161,Z3427,Z4127⟩⟩,⟨⟨(R u1 Z37 1),(R u71 Z1169 71),(R Z2459 u64 64),Z3758⟩,⟨Z334,(R u32 Z1554 32),(R u22 Z2768 22),Z3930⟩,⟨Z584,(R u101 Z1890 101),Z3200,Z4051⟩,⟨(R u22 Z876 22),Z2225,Z3500,Z4150⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1230 u86 86) u96 96),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3825⟩,⟨(R u65 Z424 65),(R (R Z1603 u96 96) u127 127),Z2813,Z3952⟩,⟨(R u14 Z653 14),(R u101 Z1933 101),(R (R Z3312 u96 96) u127 127),Z4086⟩,⟨Z938,Z2242,Z3574,Z938⟩⟩,⟨⟨Z160,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2656,Z3868⟩,⟨Z481,(R Z1735 u50 50),Z2899,Z3992⟩,⟨(R u71 Z739 71),Z2025,Z3335,Z4107⟩,⟨(R Z994 u28 28),(R u14 Z2344 14),Z3635,(R Z994 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1072 u69 69) u86 86),(R u63 Z2394 63),Z3718⟩,⟨(R u7 Z306 7),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2692,Z3908⟩,⟨Z529,Z1842,(R u123 (R u121 Z3039 121) 123),Z4036⟩,⟨Z811,(R (R Z2168 u105 105) u122 122),Z3433,Z4133⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1187 32),Z2475,Z3762⟩,⟨Z360,(R u63 (R u32 Z1562 32) 63),(R u114 Z2780 114),Z3935⟩,⟨(R Z595 u108 108),(R u101 Z1896 101),(R (R Z3207 u122 122) u125 125),Z4055⟩,⟨(R u114 Z899 114),Z2229,Z3508,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1309 u25 25) u28 28) u30 30),Z2594,Z3829⟩,⟨(R u14 Z447 14),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u63 Z2824 63),Z3957⟩,⟨(R (R u14 Z673 14) u30 30),(R u37 (R u7 Z1962 7) 37),Z3319,Z4090⟩,⟨Z947,(R u37 Z2285 37),Z3579,Z947⟩⟩,⟨⟨Z183,(R Z1388 u89 89),Z2666,Z3878⟩,⟨(R Z488 u78 78),Z1753,Z2906,Z3997⟩,⟨Z758,Z2029,Z3359,Z4112⟩,⟨Z1007,(R u14 Z2349 14),Z3654,Z1007⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u22 Z1098 22) u30 30),Z2415,Z3724⟩,⟨(R u71 Z321 71),(R (R Z1496 u89 89) u125 125),(R u37 Z2710 37),Z3919⟩,⟨Z555,(R Z1866 u108 108),(R (R (R Z3077 u28 28) u59 59) u64 64),Z4040⟩,⟨(R u65 Z843 65),Z2188,Z3439,Z4138⟩⟩,⟨⟨(R u65 Z64 65),(R u32 (R u22 Z1196 22) 32),(R Z2483 u108 108),Z3787⟩,⟨(R u71 Z368 71),(R u63 Z1566 63),(R u114 Z2791 114),Z3943⟩,⟨Z599,(R u101 (R Z1904 u69 69) 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4060⟩,⟨(R u114 Z910 114),Z2233,Z3528,(R u114 Z910 114)⟩⟩,⟨⟨Z152,(R (R Z1336 u89 89) u122 122),(R (R Z2618 u49 49) u59 59),Z3854⟩,⟨Z454,(R u37 (R u1 Z1666 1) 37),(R Z2856 u127 127),Z3983⟩,⟨Z705,(R u101 (R u71 Z1988 71) 101),Z3324,Z4097⟩,⟨Z969,(R u101 Z2311 101),Z3613,Z969⟩⟩,⟨⟨Z187,Z1428,(R u114 Z2676 114),Z3883⟩,⟨Z499,Z1760,Z2910,Z4021⟩,⟨(R u14 Z771 14),Z2051,Z3386,Z4117⟩,⟨Z1019,Z2361,Z3663,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1161 71),Z2442,Z3754⟩,⟨(R u71 Z330 71),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z2748 u113 113) u125 125),Z3923⟩,⟨(R Z572 u28 28),(R u37 Z1876 37),(R u58 Z3175 58),Z4045⟩,⟨(R u22 Z865 22),(R Z2195 u59 59),Z3454,Z4144⟩⟩,⟨⟨(R u65 Z71 65),Z1201,(R u114 Z2580 114),Z3810⟩,⟨Z387,Z1590,Z2806,Z3948⟩,⟨Z637,(R u37 Z1908 37),Z3301,Z4079⟩,⟨Z922,Z2238,Z3564,Z922⟩⟩,⟨⟨Z156,(R Z1340 u122 122),Z2652,Z3862⟩,⟨Z469,Z1712,(R Z2880 u64 64),Z3988⟩,⟨(R u7 Z723 7),Z2011,Z3328,Z4103⟩,⟨Z977,(R u14 Z2333 14),Z3617,Z977⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1435,(R u114 Z2684 114),Z3895⟩,⟨Z509,Z1791,(R u58 (R u57 Z2950 57) 58),Z4025⟩,⟨(R u32 Z775 32),Z2060,Z3395,Z4123⟩,⟨Z1023,Z2372,Z3670,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1060,(R u63 Z2388 63),Z3708⟩,⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z1445 u96 96),(R u114 Z2689 114),Z3904⟩,⟨Z522,Z1825,(R u123 (R u121 Z3027 121) 123),Z4031⟩,⟨Z802,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3428,Z4128⟩⟩,⟨⟨(R u1 Z38 1),Z1177,(R Z2460 u64 64),Z3759⟩,⟨(R u7 Z339 7),(R u63 (R u32 Z1557 32) 63),(R u22 Z2769 22),Z3932⟩,⟨Z586,(R u101 Z1891 101),Z3204,Z4052⟩,⟨(R u22 Z881 22),Z2226,Z3501,Z4151⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1232 u86 86) u96 96),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3826⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1604 u96 96) u127 127),(R u63 Z2815 63),Z3953⟩,⟨(R u14 Z657 14),(R u101 Z1936 101),(R (R Z3314 u96 96) u127 127),Z4087⟩,⟨Z940,Z2243,Z3575,Z940⟩⟩,⟨⟨Z161,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2657,Z3873⟩,⟨Z482,Z1749,Z2900,Z3994⟩,⟨(R u71 Z742 71),Z2026,Z3337,Z4109⟩,⟨(R Z995 u28 28),(R u14 Z2345 14),Z3645,(R Z995 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1073 u69 69) u86 86),(R u63 Z2401 63),Z3719⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2693,Z3913⟩,⟨Z540,Z1843,(R u123 (R u121 Z3040 121) 123),Z4037⟩,⟨(R u1 Z814 1),(R (R Z2169 u108 108) u122 122),Z3434,Z4135⟩⟩,⟨⟨(R u1 Z45 1),(R u32 (R u22 Z1193 22) 32),Z2477,Z3763⟩,⟨(R u71 Z365 71),(R u63 (R u32 Z1563 32) 63),Z2781,Z3936⟩,⟨(R Z596 u108 108),(R u101 Z1898 101),(R (R Z3209 u122 122) u125 125),Z4056⟩,⟨Z904,Z2230,Z3510,Z4162⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1325,Z2601,Z3830⟩,⟨(R u14 Z451 14),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2829,Z3958⟩,⟨(R (R u14 Z675 14) u30 30),(R u37 (R u7 Z1971 7) 37),Z3320,Z4093⟩,⟨Z948,(R u37 Z2291 37),Z3589,Z948⟩⟩,⟨⟨Z184,Z1422,Z2667,Z3880⟩,⟨Z493,(R u114 Z1754 114),Z2907,Z4017⟩,⟨(R u32 (R u14 Z761 14) 32),Z2030,Z3382,Z4114⟩,⟨Z1010,Z2350,Z3656,Z1010⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u22 Z1100 22) u30 30),(R Z2432 u127 127),Z3733⟩,⟨(R u71 Z322 71),(R (R Z1498 u89 89) u125 125),(R u37 Z2716 37),Z3920⟩,⟨(R Z569 u28 28),(R Z1868 u108 108),(R u123 Z3085 123),Z4041⟩,⟨(R u65 Z849 65),(R (R Z2191 u41 41) u59 59),Z3443,Z4140⟩⟩,⟨⟨(R u65 Z65 65),(R u32 (R u22 Z1197 22) 32),(R Z2484 u108 108),Z3789⟩,⟨(R u71 Z369 71),(R u63 Z1568 63),Z2793,Z3944⟩,⟨(R u14 Z605 14),Z1905,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4061⟩,⟨(R Z911 u86 86),Z2234,Z3530,(R Z911 u86 86)⟩⟩,⟨⟨Z153,(R (R Z1337 u89 89) u122 122),(R Z2619 u59 59),Z3858⟩,⟨Z456,(R u37 (R u1 Z1672 1) 37),(R Z2857 u127 127),Z3985⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1997 71) 101),Z3325,Z4098⟩,⟨Z970,(R (R Z2325 u105 105) u125 125),Z3614,Z970⟩⟩,⟨⟨Z188,Z1429,(R u114 Z2677 114),Z3884⟩,⟨Z500,Z1773,Z2911,Z4022⟩,⟨(R u32 (R u14 Z772 14) 32),Z2054,Z3388,Z4118⟩,⟨Z1020,Z2366,Z3665,Z1020⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1163 71),Z2444,Z3755⟩,⟨(R u71 Z331 71),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2753,Z3924⟩,⟨Z573,(R u37 Z1885 37),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4046⟩,⟨Z866,(R (R Z2196 u41 41) u59 59),Z3455,Z4145⟩⟩,⟨⟨Z87,Z1215,(R u114 Z2583 114),Z3820⟩,⟨(R u1 Z398 1),Z1591,Z2807,Z3949⟩,⟨Z644,(R u37 Z1912 37),Z3302,Z4080⟩,⟨Z924,Z2239,Z3566,Z924⟩⟩,⟨⟨Z157,Z1341,Z2653,Z3863⟩,⟨Z470,Z1723,(R Z2881 u64 64),Z3989⟩,⟨Z728,Z2022,Z3330,Z4104⟩,⟨(R Z991 u28 28),(R u14 Z2336 14),Z3618,(R Z991 u28 28)⟩⟩,⟨⟨(R u14 Z262 14),Z1436,(R u114 Z2685 114),Z3896⟩,⟨Z512,Z1813,(R u58 (R u57 Z2952 57) 58),Z4026⟩,⟨Z776,Z2061,Z3397,Z4124⟩,⟨(R u22 Z1025 22),(R Z2377 u78 78),Z3689,(R u22 Z1025 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1064,Z2389,Z3710⟩,⟨(R u7 Z304 7),Z1447,Z2690,Z3905⟩,⟨Z523,Z1831,(R u123 (R u121 Z3028 121) 123),Z4032⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3430,Z4129⟩⟩,⟨⟨(R u1 Z39 1),Z1182,(R Z2461 u64 64),Z3760⟩,⟨(R u7 Z340 7),(R u32 Z1559 32),(R u22 Z2773 22),Z3933⟩,⟨Z593,(R u101 Z1892 101),(R (R Z3205 u122 122) u125 125),Z4053⟩,⟨Z892,Z2227,Z3503,Z4158⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1234 u86 86) u96 96),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3827⟩,⟨Z440,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u63 Z2817 63),Z3955⟩,⟨(R u14 Z659 14),(R u101 Z1937 101),(R (R Z3315 u96 96) u127 127),Z4088⟩,⟨Z943,Z2276,Z3577,Z943⟩⟩,⟨⟨Z164,(R (R Z1366 u28 28) u59 59),Z2664,Z3874⟩,⟨Z486,(R u114 Z1750 114),Z2901,Z3995⟩,⟨(R u71 Z745 71),Z2027,Z3339,Z4110⟩,⟨(R Z996 u28 28),(R u14 Z2347 14),Z3651,(R Z996 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u22 Z1082 22),Z2404,Z3721⟩,⟨(R u71 Z319 71),Z1475,Z2698,Z3914⟩,⟨Z541,Z1844,(R u123 (R u121 Z3041 121) 123),Z4038⟩,⟨(R u1 Z823 1),Z2170,Z3436,Z4136⟩⟩,⟨⟨Z61,(R u22 Z1194 22),Z2481,Z3764⟩,⟨(R u71 Z366 71),Z1564,(R u114 Z2784 114),Z3940⟩,⟨(R Z597 u108 108),(R u101 Z1899 101),(R Z3210 u122 122),Z4057⟩,⟨(R u114 Z905 114),Z2231,Z3519,Z4163⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1326,(R (R Z2615 u49 49) u59 59),Z3832⟩,⟨(R u14 Z452 14),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2833,Z3981⟩,⟨(R (R u14 Z676 14) u30 30),(R u37 (R u7 Z1973 7) 37),Z3321,Z4094⟩,⟨Z952,(R (R Z2299 u41 41) u61 61),Z3591,Z952⟩⟩,⟨⟨Z185,Z1423,(R u114 Z2674 114),Z3881⟩,⟨Z496,(R u114 Z1755 114),Z2908,Z4018⟩,⟨(R u32 Z768 32),Z2031,Z3384,Z4115⟩,⟨Z1017,Z2356,Z3658,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u22 Z1102 22) u30 30),(R Z2434 u127 127),Z3742⟩,⟨(R u71 Z327 71),(R (R Z1499 u89 89) u125 125),(R u101 Z2729 101),Z3921⟩,⟨(R Z570 u28 28),(R Z1869 u108 108),(R (R Z3104 u108 108) u122 122),Z4042⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2193 u41 41) u59 59),Z3446,Z4142⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1199 32),(R Z2486 u108 108),Z3791⟩,⟨(R u71 Z370 71),(R u63 Z1569 63),(R u114 Z2796 114),Z3946⟩,⟨(R u14 Z609 14),(R u37 Z1906 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4062⟩,⟨Z917,Z2235,Z3531,Z917⟩⟩,⟨⟨Z154,(R (R Z1338 u89 89) u122 122),(R Z2643 u113 113),Z3860⟩,⟨(R u14 Z458 14),(R u101 (R u65 Z1692 65) 101),(R Z2858 u127 127),Z3986⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),Z3326,Z4099⟩,⟨Z973,Z2329,Z3615,Z973⟩⟩,⟨⟨Z189,Z1430,Z2680,Z3885⟩,⟨Z503,Z1787,(R u58 (R u57 Z2947 57) 58),Z4023⟩,⟨(R u14 Z773 14),Z2055,Z3390,Z4119⟩,⟨Z1021,Z2367,Z3666,Z1021⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1165 71),(R Z2456 u64 64),Z3756⟩,⟨(R u71 Z332 71),(R (R (R Z1552 u78 78) u86 86) u96 96),(R u22 Z2757 22),Z3926⟩,⟨Z574,(R u37 (R Z1888 u5 5) 37),Z3198,Z4047⟩,⟨(R u22 Z869 22),(R (R Z2218 u105 105) u108 108),Z3458,Z4148⟩⟩,⟨⟨Z88,Z1227,(R u114 Z2586 114),Z3821⟩,⟨(R u65 Z415 65),(R (R Z1601 u96 96) u127 127),(R u63 Z2808 63),Z3950⟩,⟨(R (R Z647 u69 69) u78 78),(R u37 Z1913 37),Z3304,Z4083⟩,⟨Z926,Z2240,Z3570,Z926⟩⟩,⟨⟨Z158,Z1358,Z2654,Z3864⟩,⟨Z476,Z1727,(R Z2884 u64 64),Z3990⟩,⟨(R u71 Z733 71),Z2023,Z3331,Z4105⟩,⟨(R Z992 u28 28),Z2340,Z3619,(R Z992 u28 28)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1440,(R u114 Z2686 114),Z3899⟩,⟨Z514,Z1814,(R u58 (R u57 Z2953 57) 58),Z4027⟩,⟨(R u32 Z777 32),Z2117,Z3424,Z4125⟩,⟨(R u22 Z1028 22),(R Z2379 u78 78),Z3690,(R u22 Z1028 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
