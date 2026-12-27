import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2480397 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7896134315035445444742) (lf 132507192058031) (lf 12886310976)) (node (lf 14295474325) (lf 12544200349672429731908) (lf 115457138711704186634616894) (lf 117661166649416)) (node (lf 15369347237) (lf 123709890928845) (lf 3178833) (lf 15369347237)) (node (lf 335897) (lf 130857454854310) (lf 12886007872) (lf 335897))) (node (node (lf 1237127) (lf 8560262142083443753096) (lf 132507192107217) (lf 1597494)) (node (lf 972861642219094152) (lf 122060287959238) (lf 8658067569) (lf 17046683727)) (node (lf 1044931881915957384) (lf 140202833862871) (lf 3490145) (lf 1044931881915957384)) (node (lf 1564735) (lf 7047258153) (lf 92369177608216) (lf 1564735))) (node (node (lf 918820095555379332) (lf 7315497029) (lf 1666398940256026706) (lf 14227767354)) (node (lf 12819112095) (lf 5973385241) (lf 141304224555201) (lf 12819112095)) (node (lf 12819226791) (lf 9445746397716005191888) (lf 3482023) (lf 12819226791)) (node (lf 4362575905) (lf 7449960491) (lf 139648178307096) (lf 4362575905))) (node (node (lf 14026940553) (lf 1958095) (lf 2072701) (lf 13423370312)) (node (lf 106113677893777) (lf 14967087323) (lf 3350935) (lf 106113677893777)) (node (lf 106114751733905) (lf 13134568226422339960868) (lf 3383707) (lf 106114751733905)) (node (lf 117111747322053) (lf 132507057823949) (lf 105564391079976) (lf 117111747322053)))) (node (node (node (lf 2483200005) (lf 44535120453701) (lf 8855513644349823500462) (lf 1409103)) (node (lf 47832447000599) (lf 120960776315076) (lf 140754603065534) (lf 14227767375)) (node (lf 95668787273862) (lf 139103322218653) (lf 3473749) (lf 95668787273862)) (node (lf 1548349) (lf 1908841) (lf 1695879) (lf 1548349))) (node (node (lf 40134926082057) (lf 12175328519692063703106) (lf 9445818464107210014928) (lf 14227767350)) (node (lf 1286173) (lf 122060220711062) (lf 70926889394241) (lf 138552693194836)) (node (lf 6936768500368374268044) (lf 140202699579551) (lf 3424613) (lf 6936768500368374268044)) (node (lf 69823216705567) (lf 132506789404901) (lf 105563317338136) (lf 69823216705567))) (node (node (lf 647215) (lf 15906480325) (lf 974903) (lf 13087801408)) (node (lf 14966841503) (lf 123709622509781) (lf 3187075) (lf 14966841503)) (node (lf 97318524526761) (lf 9445746397715736690848) (lf 3506547) (lf 97318524526761)) (node (lf 1153027620231053472) (lf 16040943787) (lf 10469457948) (lf 1153027620231053472))) (node (node (lf 7674638256168252833928) (lf 132506252353741) (lf 14020102025499227422780) (lf 14362001475)) (node (lf 123708011454617) (lf 51133398294557) (lf 3162439) (lf 123708011454617)) (node (lf 8855301943827497320592) (lf 129757741613220) (lf 3506559) (lf 8855301943827497320592)) (node (lf 125907571875973) (lf 139104127590605) (lf 11274936360) (lf 125907571875973)))) (node (node (node (lf 10000375941) (lf 99135754527527676485877768) (lf 62129856946281) (lf 15033794656)) (node (lf 86871620378758) (lf 990910679573102740) (lf 8658083965) (lf 15034081376)) (node (lf 2751782921) (lf 9298167940976811278492) (lf 3473751) (lf 2751782921)) (node (lf 12953559213) (lf 7584161895) (lf 15033491552) (lf 12953559213))) (node (node (lf 110512261111941) (lf 1925325) (lf 9445818464106941382832) (lf 15435874358)) (node (lf 121508719763613) (lf 5973401685) (lf 141304359002353) (lf 138553766936676)) (node (lf 8707709976289488437388) (lf 106390194929471084095537232) (lf 3424615) (lf 8707709976289488437388)) (node (lf 140200686117023) (lf 132506789404841) (lf 13892780056) (lf 140200686117023))) (node (node (lf 1695903) (lf 15906480269) (lf 7986798679) (lf 116561118134336)) (node (lf 87045020344130017658339344) (lf 123709622509721) (lf 3211535) (lf 87045020344130017658339344)) (node (lf 132503030849705) (lf 6778806307) (lf 3219847) (lf 132503030849705)) (node (lf 680003) (lf 13429734148749317144652) (lf 109961632350236) (lf 680003))) (node (node (lf 86321931657349) (lf 132506252353681) (lf 140754468831420) (lf 15302418532)) (node (lf 1351717) (lf 68725987057693) (lf 3375433) (lf 1351717)) (node (lf 4228309015) (lf 61029942616135) (lf 10469212167) (lf 4228309015)) (node (lf 7822338331541218279556) (lf 1957999) (lf 123156577386536) (lf 7822338331541218279556)))) (node (node (node (lf 13221798021) (lf 119310502109321) (lf 111225898279995991999184944) (lf 16912842876)) (node (lf 88520954912905) (lf 103367511405016791359471638) (lf 8658083937) (lf 16107044943)) (node (lf 128104447385737) (lf 105784551419033653416149022) (lf 3375457) (lf 128104447385737)) (node (lf 139101174472861) (lf 57731273269289) (lf 16107233392) (lf 139101174472861))) (node (node (lf 110512261243017) (lf 1925339) (lf 974931) (lf 12885426234)) (node (lf 6375596059) (lf 5973401625) (lf 141304358904001) (lf 6375596059)) (node (lf 16040468655) (lf 123710025212121) (lf 3309935) (lf 16040468655)) (node (lf 4362592317) (lf 128108474212521) (lf 125354526933016) (lf 4362592317))) (node (node (lf 10805715085) (lf 909391) (lf 8389615675) (lf 126456722931776)) (node (lf 123705863954585) (lf 119311307448473) (lf 3211553) (lf 123705863954585)) (node (lf 132503030833321) (lf 59930430971973) (lf 3441021) (lf 132503030833321)) (node (lf 1613893) (lf 139104127639781) (lf 138548935098396) (lf 1613893))) (node (node (lf 117108257235077) (lf 1744981) (lf 2089087) (lf 17047249022)) (node (lf 11342749829) (lf 123709890978005) (lf 3195211) (lf 11342749829)) (node (lf 450601) (lf 108203214782563847118569510) (lf 442375) (lf 450601)) (node (lf 1630279) (lf 110620845065368920025317422) (lf 138549740404776) (lf 1630279))))) (node (node (node (node (lf 1106053) (lf 8486430125394151096454) (lf 140203907735727) (lf 1409091)) (node (lf 14295408773) (lf 12544200349672429731860) (lf 115457138711704186097745982) (lf 125357748158536)) (node (lf 15369281669) (lf 139103322218709) (lf 3375445) (lf 15369281669)) (node (lf 11585104751533025091626) (lf 1071984270166769830) (lf 1597575) (lf 11585104751533025091626))) (node (node (lf 1368199) (lf 647245) (lf 132507192107185) (lf 13422362678)) (node (lf 972865490711134344) (lf 999917878962077846) (lf 8658067553) (lf 17047347326)) (node (lf 1044931881915941000) (lf 123710025162911) (lf 3514795) (lf 1044931881915941000)) (node (lf 69823350956091) (lf 7584161865) (lf 11543969816) (lf 69823350956091))) (node (node (lf 918828892453707908) (lf 14027432133) (lf 1040503) (lf 15301640250)) (node (lf 14966595743) (lf 6510288969) (lf 141303419248833) (lf 14966595743)) (node (lf 16040452263) (lf 8302034753247350751392) (lf 3359091) (lf 16040452263)) (node (lf 869299194305052832) (lf 7181459499) (lf 92369446043676) (lf 869299194305052832))) (node (node (lf 11879587985) (lf 1712209) (lf 70926889492573) (lf 1597519)) (node (lf 123708011454621) (lf 1810525) (lf 3547567) (lf 123708011454621)) (node (lf 132504104607913) (lf 129757943210180) (lf 3408255) (lf 132504104607913)) (node (lf 125907840344261) (lf 132507057823917) (lf 11274838056) (lf 125907840344261)))) (node (node (node (lf 4630683653) (lf 57729796874311) (lf 9372026984762365821102) (lf 1695916)) (node (lf 47832446984211) (lf 120960776315028) (lf 140754602934462) (lf 14228774996)) (node (lf 126455515504774) (lf 139103053717709) (lf 3359063) (lf 126455515504774)) (node (lf 68723839311931) (lf 62129454243941) (lf 14228185172) (lf 68723839311931))) (node (node (lf 92918464454789) (lf 1695949) (lf 9445818464107210014896) (lf 14362001462)) (node (lf 33537319477269) (lf 1777753) (lf 8657969249) (lf 126458199326806)) (node (lf 8707709976289488486564) (lf 8265145767599913156766) (lf 3457381) (lf 8707709976289488486564)) (node (lf 69823216672815) (lf 128108608659657) (lf 13087473688) (lf 69823216672815))) (node (node (lf 9961593105864873607174) (lf 13758931085) (lf 8523800679) (lf 109964048269376)) (node (lf 1318945) (lf 119311441764553) (lf 3326211) (lf 1318945)) (node (lf 106114751783085) (lf 9445746396616225063072) (lf 3252619) (lf 106114751783085)) (node (lf 1153027620096835744) (lf 1941613) (lf 105563585773596) (lf 1153027620096835744))) (node (node (lf 1220629) (lf 132506252353737) (lf 14020088513050138345532) (lf 14362894422)) (node (lf 123708011454609) (lf 53332555767885) (lf 3211591) (lf 123708011454609)) (node (lf 12684927125) (lf 1062977070777794724) (lf 3539327) (lf 12684927125)) (node (lf 125908377247941) (lf 139104127590573) (lf 13892911144) (lf 125908377247941)))) (node (node (node (lf 11074117765) (lf 114912455614661) (lf 70926084202577) (lf 15302230116)) (node (lf 117658348609670) (lf 1761367) (lf 70927023841393) (lf 15301640271)) (node (lf 97318121824421) (lf 9298154428528259072156) (lf 3490135) (lf 97318121824421)) (node (lf 12953559197) (lf 62129454243913) (lf 15301640199) (lf 12953559197))) (node (node (lf 92919001391241) (lf 1794255) (lf 9445818463007429755056) (lf 16107044918)) (node (lf 121506572181645) (lf 53332287348809) (lf 141304359002337) (lf 121506572181645)) (node (lf 7449600047) (lf 106390194929471084095537184) (lf 3457383) (lf 7449600047)) (node (lf 105565935485086) (lf 128108608430249) (lf 116558433779736) (lf 105565935485086))) (node (node (lf 1695919) (lf 663631) (lf 70376663875672) (lf 117660629778496)) (node (lf 88521357631641) (lf 119311441666201) (lf 3244303) (lf 88521357631641)) (node (lf 132504104607919) (lf 7181492323) (lf 3375485) (lf 132504104607919)) (node (lf 811075) (lf 132507057873125) (lf 10469629980) (lf 811075))) (node (node (lf 10537345173) (lf 8855378520966094717072) (lf 140754468700348) (lf 15436636262)) (node (lf 11611218085) (lf 68725718556749) (lf 3408201) (lf 11611218085)) (node (lf 3691307031) (lf 108203214782563847118798918) (lf 10470088732) (lf 3691307031)) (node (lf 8412634141899923931268) (lf 69826572574823) (lf 125355600674856) (lf 8412634141899923931268)))) (node (node (node (lf 188423) (lf 8560262142083443769540) (lf 111225898279995991730552880) (lf 17047060606)) (node (lf 119307280490633) (lf 103367511432038939215052822) (lf 8658083905) (lf 16107823216)) (node (lf 792726454291169416) (lf 123710025195735) (lf 3408225) (lf 792726454291169416)) (node (lf 12684992669) (lf 7584161893) (lf 16912539772) (lf 12684992669))) (node (node (lf 6198790635083801870468) (lf 1053962173398220994) (lf 1007715) (lf 1597498)) (node (lf 4228112407) (lf 53332287332425) (lf 141304358772929) (lf 4228112407)) (node (lf 11745452199) (lf 123710025212065) (lf 3375473) (lf 11745452199)) (node (lf 4362592305) (lf 132506789159081) (lf 126454038577176) (lf 4362592305))) (node (node (lf 14026940557) (lf 1712335) (lf 8523833451) (lf 131954281152576)) (node (lf 123708011454623) (lf 123709622395033) (lf 3359031) (lf 123708011454623)) (node (lf 106114751766673) (lf 13134568226422340206660) (lf 3473789) (lf 106114751766673)) (node (lf 46734412161093) (lf 130307900350637) (lf 11544100904) (lf 46734412161093))) (node (node (lf 14295441557) (lf 48933972369477) (lf 69827243663423) (lf 13422420040)) (node (lf 15369314469) (lf 139103322218715) (lf 3244363) (lf 15369314469)) (node (lf 450585) (lf 128108608413863) (lf 1105974) (lf 450585)) (node (lf 56630687899719) (lf 132507192090855) (lf 139649252048936) (lf 56630687899719))))) (node (node (node (node (lf 1597573) (lf 8486466157489704943750) (lf 140203773485287) (lf 1597612)) (node (lf 954848893111279748) (lf 12544182333624451366932) (lf 115457138711701987074490430) (lf 131954818023496)) (node (lf 1368103) (lf 123709890928797) (lf 3391829) (lf 1368103)) (node (lf 11585104751533025091610) (lf 127558852591782) (lf 13422878792) (lf 11585104751533025091610))) (node (node (lf 1630343) (lf 745551) (lf 141303419347177) (lf 647222)) (node (lf 972865490711117960) (lf 122060287959190) (lf 8658067521) (lf 125358553464916)) (node (lf 15704899755) (lf 140202833862815) (lf 3375461) (lf 15704899755)) (node (lf 69823350956087) (lf 7584161833) (lf 10200989720) (lf 69823350956087))) (node (node (lf 647185) (lf 14832771277) (lf 974951) (lf 16107044922)) (node (lf 12819095703) (lf 6510288921) (lf 1157564759124345056) (lf 12819095703)) (node (lf 16040583343) (lf 9445746397716005191840) (lf 3391859) (lf 16040583343)) (node (lf 1153027620231151792) (lf 16040960235) (lf 11544002588) (lf 1153027620231151792))) (node (node (lf 14027071633) (lf 101553901283135817486237712) (lf 14020102025499227553884) (lf 1695939)) (node (lf 106113677861009) (lf 53332555817045) (lf 3178821) (lf 106113677861009)) (node (lf 132503030800529) (lf 129757943210148) (lf 3441023) (lf 132503030800529)) (node (lf 125908377215173) (lf 139104396091597) (lf 13087604776) (lf 125908377215173)))) (node (node (node (lf 10000343173) (lf 57729796874309) (lf 9372022478413690945710) (lf 14228488276)) (node (lf 47832447049751) (lf 118761551593620) (lf 1153061708313116862) (lf 14362001487)) (node (lf 1384489) (lf 139103053652125) (lf 3408215) (lf 1384489)) (node (lf 68723570860061) (lf 7047274597) (lf 14362001415) (lf 68723570860061))) (node (node (lf 92919001325701) (lf 1679555) (lf 8892402629997261095088) (lf 15033172022)) (node (lf 51131384602653) (lf 53332287348821) (lf 8657969217) (lf 138552827412566)) (node (lf 8707655931444491223180) (lf 9371950412022486253726) (lf 3359079) (lf 8707655931444491223180)) (node (lf 69823216672799) (lf 128108608659625) (lf 109961363914776) (lf 69823216672799))) (node (node (lf 1302673) (lf 15906611405) (lf 8523800663) (lf 12885549120)) (node (lf 53328528793629) (lf 119311441764505) (lf 3449251) (lf 53328528793629)) (node (lf 132503030849709) (lf 6913040483) (lf 3449251) (lf 132503030849709)) (node (lf 565315) (lf 68726792478821) (lf 10469531676) (lf 565315))) (node (node (lf 46731190509587) (lf 123709085524113) (lf 14020102025498287898684) (lf 15033983072)) (node (lf 8264866511433774596240) (lf 68725987057749) (lf 3227975) (lf 8264866511433774596240)) (node (lf 12617810068) (lf 1892455) (lf 10200743943) (lf 12617810068)) (node (lf 125908377182341) (lf 139104127393965) (lf 116559507521576) (lf 125908377182341)))) (node (node (node (lf 13221601413) (lf 110514274869385) (lf 62129722695761) (lf 15436447846)) (node (lf 1253401) (lf 103367511432038939215151174) (lf 70927023841377) (lf 15302516836)) (node (lf 97318121824393) (lf 1826911) (lf 3211615) (lf 97318121824393)) (node (lf 16980123837) (lf 7047274569) (lf 15301927012) (lf 16980123837))) (node (node (lf 110511187435657) (lf 1794243) (lf 1007735) (lf 16912449590)) (node (lf 8117414155484147122316) (lf 6510288983) (lf 141304359002305) (lf 8117414155484147122316)) (node (lf 11879702695) (lf 106390194929471083827036192) (lf 3506535) (lf 11879702695)) (node (lf 139650795946142) (lf 132506789388489) (lf 117657945423896) (lf 139650795946142))) (node (node (lf 927837191354318982) (lf 647239) (lf 8523849851) (lf 123158187999296)) (node (lf 106113677910173) (lf 123709622493385) (lf 3195163) (lf 106113677910173)) (node (lf 106114751766697) (lf 1876069) (lf 3391869) (lf 106114751766697)) (node (lf 1614019) (lf 139104396091627) (lf 116558702215196) (lf 1614019))) (node (node (lf 117108525703317) (lf 5839167571) (lf 139104060407996) (lf 16107724912)) (node (lf 95119098552453) (lf 51132995575837) (lf 3490121) (lf 95119098552453)) (node (lf 11437512784544503480342) (lf 108203214782563847118798886) (lf 11275395112) (lf 11437512784544503480342)) (node (lf 8412670170696942895236) (lf 69826438324327) (lf 126455112319016) (lf 8412670170696942895236)))) (node (node (node (lf 581639) (lf 8560262138234951729288) (lf 132507192107241) (lf 475190)) (node (lf 720660063086346376) (lf 103367511432038389123694614) (lf 70927023743073) (lf 16912449615)) (node (lf 1044931881915957412) (lf 140202833862875) (lf 3440993) (lf 1044931881915957412)) (node (lf 16980091053) (lf 62129454227529) (lf 17046757502) (lf 16980091053))) (node (node (lf 7379382255801213173892) (lf 5436448837) (lf 1007699) (lf 13422362682)) (node (lf 10805829787) (lf 6510288981) (lf 141304224686305) (lf 10805829787)) (node (lf 12819226795) (lf 123709890896033) (lf 3408241) (lf 12819226795)) (node (lf 4362592289) (lf 1925227) (lf 131951596797976) (lf 4362592289))) (node (node (lf 10805715081) (lf 1695943) (lf 8523833435) (lf 138551351017536)) (node (lf 88521223381137) (lf 1008925627905638600) (lf 3359035) (lf 88521223381137)) (node (lf 132504104607917) (lf 13134568226422340206628) (lf 3506557) (lf 132504104607917)) (node (lf 55531042054213) (lf 139104127639725) (lf 11274731560) (lf 55531042054213))) (node (node (lf 10537312389) (lf 46734814781461) (lf 115457138711704186634747998) (lf 13893173320)) (node (lf 125905424130181) (lf 139103053766869) (lf 3293515) (lf 125905424130181)) (node (lf 532521) (lf 131407143297191) (lf 475143) (lf 532521)) (node (lf 98531217785703672605851654) (lf 140203907735787) (lf 1409078) (lf 98531217785703672605851654))))) (node (node (node (node (lf 13020217476) (lf 1646665) (lf 140203773485231) (lf 13423181896)) (node (lf 1237015) (lf 12544200349672429617172) (lf 140754603065566) (lf 138551887888456)) (node (lf 127005338443943) (lf 139103322218701) (lf 3424597) (lf 127005338443943)) (node (lf 11585104751532957843482) (lf 130857387475110) (lf 1105999) (lf 11585104751532957843482))) (node (node (lf 1122313) (lf 876623) (lf 141303419347121) (lf 1695798)) (node (lf 10404368998033204142098) (lf 118761685827734) (lf 70926889525345) (lf 131955623329876)) (node (lf 130304812916909) (lf 140202699612375) (lf 3391845) (lf 130304812916909)) (node (lf 69823216705591) (lf 7047028777) (lf 10201022488) (lf 69823216705591))) (node (node (lf 647199) (lf 14832738501) (lf 974935) (lf 16912449594)) (node (lf 14966579351) (lf 5973286937) (lf 1157564759124345024) (lf 14966579351)) (node (lf 1450033) (lf 9445746397716005126304) (lf 3424627) (lf 1450033)) (node (lf 1153027620231151776) (lf 15906726059) (lf 10469425180) (lf 1153027620231151776))) (node (node (lf 14027202705) (lf 132505178579145) (lf 14020102025499227553852) (lf 14228676692)) (node (lf 123705863905425) (lf 68725718605909) (lf 3195205) (lf 123705863905425)) (node (lf 132504104607889) (lf 127558718357668) (lf 3473791) (lf 132504104607889)) (node (lf 117111478853765) (lf 139104396091565) (lf 109962437656616) (lf 117111478853765)))) (node (node (node (lf 13221568645) (lf 99135754527527676485877828) (lf 1974385) (lf 14362706006)) (node (lf 118208171548823) (lf 120960574849172) (lf 2105473) (lf 14362992726)) (node (lf 3288670247) (lf 8265136760400524181660) (lf 3424599) (lf 3288670247)) (node (lf 68723839311901) (lf 57731273498697) (lf 14362402902) (lf 68723839311901))) (node (node (lf 110511187370117) (lf 1794253) (lf 9445818464107209818288) (lf 15301640246)) (node (lf 51131384569877) (lf 48934106603593) (lf 8657838145) (lf 131956697071716)) (node (lf 8707709976289488486540) (lf 1843297) (lf 3408231) (lf 8707709976289488486540)) (node (lf 140200686117039) (lf 132506789404873) (lf 10201194520) (lf 140200686117039))) (node (node (lf 1433745) (lf 14832738445) (lf 8523800631) (lf 13893107776)) (node (lf 53330676293661) (lf 123709622509769) (lf 3162383) (lf 53330676293661)) (node (lf 106114751783081) (lf 7181475939) (lf 3187075) (lf 106114751783081)) (node (lf 581699) (lf 68727060930661) (lf 13087506460) (lf 581699))) (node (node (lf 46731190542357) (lf 132505178546321) (lf 140754468831452) (lf 15301640259)) (node (lf 8265006124671624773776) (lf 53332555767837) (lf 3293511) (lf 8265006124671624773776)) (node (lf 4228309031) (lf 57731273482311) (lf 10201653272) (lf 4228309031)) (node (lf 8412670172896167502018) (lf 9298240007368015970476) (lf 117659019165736) (lf 8412670172896167502018)))) (node (node (node (lf 13221666949) (lf 119311039013063) (lf 111225898279995991999184976) (lf 16107536496)) (node (lf 1677910025) (lf 103367511432038939215151126) (lf 8658083953) (lf 15436734566)) (node (lf 97318121808009) (lf 69825498701911) (lf 3318163) (lf 97318121808009)) (node (lf 139101174472877) (lf 7047274537) (lf 15436144742) (lf 139101174472877))) (node (node (lf 110512261177481) (lf 1925315) (lf 974947) (lf 17046683702)) (node (lf 8117414157133615890572) (lf 5973401673) (lf 141304358904033) (lf 8117414157133615890572)) (node (lf 12819243183) (lf 106390194929469984315408416) (lf 3309933) (lf 12819243183)) (node (lf 1581121) (lf 132506789388457) (lf 123155503644696) (lf 1581121))) (node (node (lf 5436088337) (lf 778319) (lf 8389615707) (lf 125357211287616)) (node (lf 106113677910169) (lf 123709622493337) (lf 3178785) (lf 106113677910169)) (node (lf 97318390276241) (lf 57731139264581) (lf 3416479) (lf 97318390276241)) (node (lf 1630403) (lf 132507057873069) (lf 125354795368476) (lf 1630403))) (node (node (lf 10268876933) (lf 6107603027) (lf 1153060608667254972) (lf 16913031292)) (node (lf 125905692598437) (lf 68725718556701) (lf 3162443) (lf 125905692598437)) (node (lf 532535) (lf 108203214755541699262988326) (lf 1409159) (lf 532535)) (node (lf 8412670172895966150788) (lf 69826438291503) (lf 131952670539816) (lf 8412670172895966150788)))) (node (node (node (lf 1122439) (lf 8560262142083443769480) (lf 141303419363565) (lf 12885426230)) (node (lf 972865490711134356) (lf 122610110881991) (lf 70927023611969) (lf 16913129596)) (node (lf 1044928033423917192) (lf 123710025195679) (lf 3473761) (lf 1044928033423917192)) (node (lf 1135012671898615964) (lf 7047258185) (lf 85772107743256) (lf 1135012671898615964))) (node (node (lf 95118293049477) (lf 7315529805) (lf 811091) (lf 647226)) (node (lf 10805829783) (lf 5973385289) (lf 141304224686273) (lf 10805829783)) (node (lf 16040452267) (lf 141302345474209) (lf 3457393) (lf 16040452267)) (node (lf 4362575921) (lf 7449976939) (lf 138548666662936) (lf 4362575921))) (node (node (lf 11879456905) (lf 1827023) (lf 8523833403) (lf 139650862661696)) (node (lf 106113677893785) (lf 1008925627771322520) (lf 3522875) (lf 106113677893785)) (node (lf 132503030833297) (lf 13134550210374361710628) (lf 3359103) (lf 132503030833297)) (node (lf 97926681079912863791333380) (lf 139104396091621) (lf 11274764328) (lf 97926681079912863791333380))) (node (node (lf 117108525670533) (lf 51133264076869) (lf 115457138711704186634747966) (lf 116561655005256)) (node (lf 11611185285) (lf 139103053766813) (lf 3342667) (lf 11611185285)) (node (lf 532505) (lf 130857454854342) (lf 1105978) (lf 532505)) (node (lf 127008023060679) (lf 140203907735783) (lf 1409082) (lf 127008023060679))))))
set_option maxRecDepth 524288 in
private def p2480397 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5540e145cf8b9e1a42302c67d05861a422f2c557057215322e7c2b50d1d16ae31182c70b4916762ce86d50b59167615b82c70b69165e0ea828e8b17128438540078b32001a2c3c5910b9d160e2cd85aa8aaf15bc2ab45518af615422a7c5810a9d15ce2c5863a8a9b163c2a6454b8b2e152a2a4c5730a91151e2ca85468a8b16742a245418aea150229fc5770a7d148e2c285228477162411d44e18b0e13820ebc02503ad042e011810a840b0974102420184ba0802101c25d0405145e2c4851683fb09540e781fc8477160c11d4005800a08ea003c675000d173e33680068b5719dc00345578b56001a2a8c621000d153e32480068a9b19ac003454b8ce6001a2a4c5cf000d151e33880068a8b19e400345418bca001a29fc605000d148e33080068a2f199400344e18cc6001a11ac235000d075e0eb8006845b08b400341d583aa001a000c4e1000108a628b822889df145c27744ed8a9613b227cc55109f1139e2a884e68097153c02544e98a9e13a2269c54d09a5133e2ab84ce8a27148c28944f58a4613d2299c5410a7d13f62a085328883152422044d38a8e1102267c545088108a627e82288097133c02544cb89a6012a000c4cb000108261598208829f00840a7473d8ede1dd237ec0050e79147637e851c8ecf0ad43b3402f85b200ba374c0390dd10996129826483bf07340ef43f984b20fe218cc257063107f600e81fc8273098409c473784be1cda0f8c1d503e100ee00f803a84e7096c13940938042024a048c0210121042e09d810a881309842044109804604223d4c023021507be0ea81ee83e707540f941f583aa07d2205c26108150cb612f832c8657097c195420583ae0812100c1d704011036130840c8407075c101403d803e00f21a1c25f04b60d0a3d3c3950c791d4e3a984688ee307fc1bf475783fe1d5a37cc02b023515863b1867c86870d0c34844e387420e9435744df89c6137a26ec56109b9057e03186f8829b057c0a68054808700cc3b880a5049e004402147a5862a0a823d1c2e109151e86126824f025d1e7e15f87628f3b1d3c234479b80720292122c245049a10ba3ccc4450722114a3cbc1ff0cb1135e1f1836a84130cc4104829481a3012c06884cf0a9e135a3cac3e301ee0daa0dac04f009a06d23c9c40509111e4612f825b06911bae010801f0dd51e3e22a84688f1b08ac11983128f17021c04f4789857a0b042db4787888e1124315477988aa12023bac7750ef11e1607a812283ef07540fb4783875e0ffc218478181520c4a3bfc3fd07ae10ba13ec43f04fa0d7a3bec06b013d1dee1ca84528ef310c4219824d078a08ea3bbc2e10541053e0e381cb018a053a3bac1d503ae086a3b9c161029d1dc601980688edf098412d84308edb0e6c1ae843708a51dae234843d05011da61da83628e7300c439c4767888e1d9625184528ec70e8c22944d981a2139c2a884d88ec300e4110475f87fe0dfa287c2ab08a51336266850e813305540e2403d80ba003404c803c8ebb11643adc2f108d113fe27f82288eb3064c0b64757807208723aac2ed05051d4e21e82828d970774365475188d61d3e39182828297056c0a580548ab70d6c295c55b0a551d361e784668e970adc2294749869a0dca2fdc1810bf51d1e1d483648e8b03cc30d44fb89f608a2365c34d06b5150e1a6827508a20a1436585030ac2150a3a1c35f087e0a123a0c3ad06c9049609d81248e7f07a41b3473d8e5e03f408f836506ce092400781f08e770bf4147450b8ac2142a39cc0fd023d1cde061806300a91cd60ca87208e670654239473183ca0eac1b3472f81fa07b41b3472d8646023c152472b87aa10a2394c15100a91c9e1e9836280f301e4146402f805e079c10e415382ce054c02a44f784de015209cc06302720152264c4c909ee08a2242c45508cd0a5e13a82968907121421a84828307117c0c147258806054421847238ab2141e2a685068e4312d423844f989f208a238fc31709011c762af85528dc706bc0d880548a5b1b8c296471b82a2048238cc1010e2f0fac1b2471587be0d92389c0f302b2048a388c249048e11ba387c3ff09111c36256870b8736114a384c1ff054d1c1e1cd844708a51c1622c84688ab715042ad470382aa03cc091470183ca0d9a37fc0070dfb07540eb821c8df714ac2a085088df304dc06080548def096c12e821e829f053c02a45278aae149a37ac3e708e1147610f821d048607da266c4cd0a3913562a884d48de70554079811a8de31bc40aa81590cb51bc630081630c2d1bbe1f584708ddb0bbc15e82868ccf03cc309463b8cce001a294c54d0a5115fe31d857f000d1bae16d80e901451ba61dc80fb023d1b9e0b184308dcb157c28c46e38ac214ea370c1a709011346025822909a2154427c45218a46148236fc3330aab15542ab851a8dbb1b1c29e46db8abe14ea298c54d0a61157e2b0855e8db3159436bc54d0a1d1b5615c86808da7110423485430ac2154a368c2f708d11b3e03d816c8d9b0f8c08083648d9709d422046c9824a04ba363c5570aa91b0e07d86c28d8b158429644db8ac2136a361c3b702ca048c03084328d83150429545058aae141235fc04d009e06ca35ec19508e11aee31e86430c8207741404237846e001a35cc1e505111ade31582b50c591ad6317839b0c651ace2bd81770b01) (q (ReplayFast.packedGroup 6 0x1ec3944837876e03ec41b487183ca086a302c67d0c0a1dea437c0830a2d1bde34582ab057e1bdc33e486d82f2189a435c83702da1bcc1dd8425007a1fca271c4e30bed21a60bc861e8f4b158c23f47498d8a157c3a487af03f21e92433c1770c5d219632e886382ee18d2430c1770c65217e256879890bb178442dc1770bb9216622a86768dab1b543164841879e0d8203fc1e700fe0a323fac471049a11ca3f3c2fd06161dba3c6c2bd08a50a160ee82bf05091556176828689970f4c0b6434386861542234c3a108a50f4e07985fc86871f9c3ac80ff0bf90a5e0c085dc82cf072c0e381670dc508261e9836482671e341a140bb8952155200dc2ed092a115423485530abe1fd4156850b04ea113418b82950ab2141c140855d0a42082433b8133052e02ec12c801b06660cc402b84cb09da07f411e804b0a020fcc13241bb892606ea209c39308251e8e15688408e7308e43d14679889a19e22aac18f0aa90ea625883a88ae3174c2b846fd8e721bf23aec18d0eb920f625f873281eb055c07a43ef88460fba37bc83d0ded21261dc884882eb113c0ba4489897212223b4c3e10ed11f0e15887c290730ebc41c436387be0d8a396c2d10e591f6604087d88f7f01cc3df47cb87ba1f2a3e4c3d90f9119c625f86708ccb182c3324205804a0812101c0250405212e17b884a90af06544034855824604d43d44093817e024a01dc0610075214e0f2828c90a30f7423846f98126028a0b0c16108311b6e36d848281eb03d437c481b8796206a39cc3b90e71213e0f68368901b0f642384201804a080204cc197013112761c983f3093a20321f7c127078a0fba41ac01706cd0dde0ec836682e705cc1bb444188aa125423e42998532144c22047ef839607140d788348d97025c14d452d801e046a235c46b0ab2141c29487ee8a4b14b420b441383ba0d3436585250eea1b1420983728aab0bc406785548ed71414363876a8a570a3414581d905c60d6c295846c909b0a34145824703e5155619b855508d900ae0ab802b0f09212e22c8750909300c4423c0fd02451c7e0d3871e8e2b03ec38a41bd837a1b7a422c24903ed1b660d386d8908707541444489835e100c244416f82de19d2420c44d062e142c2af829702e219da1bac44b06e920fe0cd816c86eb0fcc2a986c506e905d60d3817486eb0d341c58374907b08ac12d825d1076086a330c0390245106601b812280eb01d416c82908377115422583f3090a10642a981bb0cc120ee00781f690630bc436f475b88aa1d6a406c1fb089a0acc18b880d087610fc33c42a980420aa2142c285087e0d6a387c2c308a51b3615f845289ef0e7c22943a990621c3c0a981af09ed02fe05280bf01410d8e1d4836287cb0ea4366430d861a0f9423a483581c220d241cc3fb0ee120de0b1811c906b035402a44f78f0620c427b480f81be072a3d1c2e10f46203c243483387521d7a418c3ff090e0324244442b82b210aa417c32105411b9624086e506651eb63d6847e905b19d41f987ac8eeb0d6c3ba820e9057141414044cd899a0cc2414c43b08c91b7e36f8468904f003c00c811e904b03ec1b248238d8e1212410c52104120a0240fc4650aaa0cc2266c4cd05291d261c5844b07e61d2240ec07b0519206e0ec835a818f0a9c15080c70121206633a843b06e5205e13a8294902b083c1b986c509e1106e29d841a90270bf4145407983ce01e2408c6c506e514b62968372901f06bc204480d86e614d429885130aca0a5421e87f490170384404c16103950abe28282ae8df709d414182950a0a143235dc35b0df60a02157c27504f218f415786ba900f0f7c238480581f215fa394c7290519200e07d816c90030edc38a47ff85b20a32394c1ed03a914de30e84590c69134e26985588317062c29b416582ca1ca23fec28b0ff7005c0f947f986fe0e1c1d981088fef064c2e446dd88fa1b6e36d84168833121436e84188a6f06240c785ff0b9214dc07f857e8feb113418b847c8fc301bc17b87e10fad1fce0ae819103951fc60a181088fdf0d6c21f82808fbb06443ee47ed82020d9a3f5c16d0fd30404081853e8fcf01f42a847e58ba201f429147e38d8e11a23f0c5590a0e0a1a3efc5590a0e0a023eec1c70396056c37147db82f216923ecc07d0ae51f5e22c818d0da11f061a7835a8b9b0ff424345718ae2173426845378f8205b21e8c1a708fd08a61e882290a6d1f56163867e8fa7064c0c885c48fa3094c12b83308cdf094c12c84168b271a4c337859309a11f3e22184528f9b0f7c23747c58f921f12335c66b0f970f9c1f687c68f930f7c1f487c78d36001400347c58d5e1a541f280050a8d1f0e22382968f8301f42bf47bf80fa155a3dec25304b2106a120c241050d1eee0ce86008f731a8425a864c815b02b414147b7834219d23dac25904ae11f23d8c5eb0f611ece07f816c8f6300142a047af87e6112c23e476983c61da23d6c6db08311eae1ec84748cc7193c33144c984ca132428047758a4e13ca3b7c627000a154238fc45f0ced1b6622f86748dab19dc315440b86fe0e140a1840a8cf311f436c82948cef113438f467588960fcc23f4673899613b40fe4671832e19b61f384768cd7182c30b83e50ccb001429f4663800a153a330c55f08fd1926143833703b2098c110463b86ce0d9412481f08c43) (ReplayFast.packedGroup 6 0x1264038861f0b02197415e82ed00361e3c329855309b6114c1c480d305a600e43cb8105026a1bdc091806300ee1bfa09ac0730c720284043817481a70e242c0864b073e0e8c1ca86570cb6196407d83e50c7600b437e8123020e067c0b2808f01a501c615e818910c60834038817700721264176878f0aba14842ac85070af6114c1c483d30246047c09a83370b8e033c324806b00c7029405f806301dd0cde03984e9017e0152038c1770312218c00d80710c5508360c488630036083416982dd82ee18aa106c2dd02ee01c624c857b0c46114c1c4839f07460e5431786330c6203ec1f2863b005a1bf40918107033e0594047807083e71ecc3ea87e303e605dc24c861f0c6a0bb415e84cb0b8e033c0c7875b0ab21574283852107a6114c19b816d0712098c035828703b208343b0862283e720040f981770fc507ce17782ab0932187c31a80cf03e6063c169875b0c4615642ae85070a42114c19b839f041a18bc37680fb104301ac0b648019002172c03986f702d920060bb85c7099701cc26547fb82ee19423cbc03907121ba408f86570e320e343cb47f18ae61bbc34d47b38faa1ecc3f7c7bb0fc7014c2a747df81f205b23d9c1770f651f7612c825709051ece3ea87798bfa03cc0ce869b0aa1199633287ab0c251b96284885a85470c5c15a8332800f01dc00341c180ee1eca0dec08f054506e622a849f038206e40de41c188aa127c3bc86e50ac607043f147198a3a006410e430b85fa0c2a360c3ab0e3107ce24f86350d8218aa00ac01503e51f5642e850982fa21a221dc3850fe20dfa12dc5090876096a3d2c61303ba181a3c8c1030a811dce0d281a30c391c5e01c81e507720872388c01f014109be1dd826f043d1bde07c854e8ddf03e42b940dd81f21532069c5810a9e01c6016807101ba0274069805481bb00cc06e809c87eb120c1a9c37108a502b6056833283a30d4c1fa84cf0f4905360a68130839f073c0e88669062e0a5233ec01f0cf91b8e03b854e8d83115418b80cf031e20c2355c5df0eba170a351c317102d19ce12a867283e3091c1b183df03e200643a3469f84ea158c2b485050a262082194c32909151a5e0cb86ee8d2b00142ab43db87b60da2194c32900a91a46007884c88570ec42154327864e121a347c0f70e2d04ce1d682d303fe00e4099821c813f027c052808f00660152345c3eb06d113a601a84e88cfb00d402a44e981ba0292272c1fd09d21392327c43903ba0aec14046278b82113c2d245eb8fbe1e3a202c2c10fa90e1e20283868b63111422386aa8ac312c4239430b861615822c4c5890d5e0e7c342458987460e6c3414561800a161a28bc3ff075e10a2262c3af0ebd10b625887cc854f008401282a6884b03dc1b3438187fe0e02028c0510ee50ea602887ee82cf01440b3434780a20ea2189c0510fb905960288164800b0144002414b80a2052a0afc05102bd0b2e02886e2829f01440a7414d80a205320a9c05102a50156028805484c3032406282a484bf0a2400b828a84bb0a2414587110ff5096e360835a84570b2c35c413383d20752048c1e505210146313817b02ee16c432785eb00a21a7c0ca851700a703e434d405190ea096c02886a310f2193c12e82ab085a12ec34b882e80a302440288053081e11e4230822b098a1624099868b05ae21ca099c8790c9e17ac048805101f618141308053081e11e4230822b098a03a41978443094209e42878132812316c4048868b0582110c12dc0530942098422940918b620144029809104b619f41d1825e84b717ac12e825b077221c212fc0530886128416384528123014c207847908c208ac262844309420aac16a856080a3014c34a840f08f2118411584c5065e17ac18982ab00a221b42d8809100f6029408cc02d00722132048c2ab10f2193c2f584610dee04cc039860502320292028c2ab10f2193c029840f08f2118411584c504ba014412f80e90b620ae4347809105450c4e029839b088608ce25084528457110c22a8053094221e4327880110de08ac34a887d0d2210943c8834705a20b6c171868f0cfa09d4305422b90f2193c2f5827900a612842308233045603ec30282610626114c1a382bd0d2121f6221887b89420e6c3c6486f8b6221b60bd8626868f096c12f80e9068d2006400868a90d70b34439480190f2193c43785ea8e4712843cc4697852621e4435864e8bd721b42f5426180a60974130838907220dfc34b46cf83f60a5205ac07d007e02d2057c2b10e0d02ae05780ab066502b605580ac8d3701dc0b6460b83ba0f3c140872308c9181603987588b9f03ec400405380a6182a216c25d04be173a029c69b0c0a014c12d82610d9e10b22e7c2ab0542173a367c62702ba1b3a302c60510f305dc313460580a61a6c12d82610c9e21b42f583b10776058c34b842f088a123c261860490df21ec437887890f70644305487982da03e428b487781e605b23c8c2ab05821e42417c82f0d1d014e436805290d70aac15c85cf0f2316c4212c0e90f21014e34d860b0bd6014c313842503221b3e0bb864e884b05dc32780f310d5014e34d860b0bd610940ac826104b610c41d880530f5110962f588750d36182c1f18695091e109431386cf08a60e7c0bd867d0e2600e42d846cf8c4e1bdc079817702f6193c2d881910d9d21d6224862690e7))) (q (q (ReplayFast.packedGroup 6 0x48637a80030ce208ec2c384af09561604090859884770bec183823a8243000c33886f5091e15ec011801f0e8e08ec17d82e10b0e12642a2872d02f215d40b18121083a121a396c0030ce21bd417d872c8e8f000c33886f5049a0c1c396c58709321cd42a246718dea123c2c78599095a1ccc2c0458f8ce21aca173c023003e058c08d427785ce09da154c58f0006151419082a88deb1acc37a857b0892114c2bd81790aea008c00f83890242047c0b183630e590aa62c7802505510f6e08083da87bb0f742bb4745896a1cca37ac2ab0af6007c001802102f61acc2b780a30dea03a42b982bd0b0d1cb62ca839b0b311c5e0cb85768ce319c42bb46f580f61bd2382c1b90ae51be616187628dc3065c42846a385da1c12345c0df00720b4c052465981ee1a2a318c2d90e2d033617780cc88af115c351432985960ca230ac02d108d06ee166828a80bf017c0dd86588baf117c370405f8e8a017a2ddc2c30ec9017e318817b00bd152e2eb816c80bf16ec2a58614809b013402f86f88a971cb42a540cd819a0cca3a2c1910c29152e0b680770a951cb607f854a8e2b12843a641df8f5607b439d80048017002c0ef47118972201a380c1ed02060da22adc0e5039512061f8881087a3079c0ea41a98352180214fc23b000a210a14cc45f07a106a61ee8298830b0a7c100414d8ab6119205ec5050d8e1d4a05cc7d90ba902de0d481850172120205ac3e90d2900fe0cd814d007e02d405e80b68dfb124432e40a187621d7a049c09301411bd601087108ddb1cc408181d68dcb129422946df81f60edc09146d5892e0b0438544d7877603dc0f284d682cb05940ac80030a7d19ae3e5866b07aa185a368c4b10de91b260bb85c68d83057c02e8120882707ec20946af8f921f141ea86ae8beb03040d943c987220e941d1839b0bea179c2f986c10bb504fe1e4813f081109de13b82828cd3095c2c644d18d1a13422c6c255102e1a32268c6690b1a13421b5c7b508aa1a720a6c003007e03fc0a640f381e6185a0f1c1e306d502be05786c88d6b0eec35a46c982ee18a235bc39f0e9513a62e4807309d103ce079819d000e05b2057c443015d1ad601c87128cdb11543a643e1833a19b21b5c3e106d51a8e17382770f39018603082728d3f020c2c1425f84be210a347c7d902d919e61dc87008ce700640ea46558106155a324c395071a1a0a2ebc8350c7506e622181b8884b10942ff44e9900a05b2212c38907361a3c32141d188b607421bdc2b708490ab6156837a86170ecc18544db897e215a031c45100c50ace159869e83a3112c0e844cb89461e32226c4970f3103be22580ee884b11443bd441981fa20d21f7c4950eb50dee22686a286170b4c3ab41678972059a00ec01d0ce501e616c807884df00dc13742ff875a109205ac19b0169092e24a885883e70cbc0f941e986060c2a09dc19110ed00561258014821304ec08441d3861a05b20e6c68d04ea095412c82570cf106fe0e681d306b506e60bf80ae82d30eec0b2841900a902be24d877303720a9c0bb83f3036e1acc17f8279015e21841d881bf01f604d43a381690c760f8403b802d02da048c1f7816506fe1cb410041bf87e602bc43081b70d660bfc317838b07ca0f4c0b4c03905b60ec40918165017e01dc2a840af87e61e7c1f283b3015e03ec1b381e90aa102be3cf83e5081e09e41f982ff036e18bc0df886302d202bc16e416980720ecc16d81ff0eae087c28e871904da01dc413812302da041c0ce8168837f103c35a862f07e61e7c1f283b3079e06fc1f8845305621dc416e41bf88aa11fc3d68563037e208a0dcc77307e60a9c0dc81bb82ee18c20dcc37b07ca06e40bb81ba893f023c05141bb807218cc1dd87130bf906e60dd83e5007206e437480fb077221520dcc1b910c605dc3bc43e582ee188a0ddc2bf0f3106e622a86750ac61b1c0dd83e503710fce0db86e487db00cc052438b873e1b320ddc38b079e06ea0dcc5d70c2603cc0dc43e5831e1b420ddc455037606fc416437b857e1dea1b1c0fb0f210cde13a82b105050c36186831181e603e429f430d8bb603fc2a042ff88f206dc17f424f8e3a1192122c7a1049e091409f86c885ff05fc01582a782ee1692152c0f90aad0a661f6866283e31f340f88362841b0c34239847105fe0f5434a41f3858a1e242d941b980e620fa0cfc10302d9062e0bb865e82eb1d1434d8544805700ac32f817382ee18da07ac4f5042103be1f986c50abe2062015c02b016319540bb862c80c707ec1c7834d099e0a64297817280571f5403180b10c3e01ec3f1818901de1974015865301ea0a2c171831708aa125403d82b50f1e1b7c2a980cb0abe029442c802d034e15fa07ac4950fc6062416c864b01ea21640d3863881eb12542b186c7090a1d9c1e58389073e209432b40ef8faa1fbc058c0630faa05d4015817700f618d431586b701620c5c16c828b05c606e2058c49f0c6a18ac311845503161dcc36a85630d8e12143b383cb07120e7c412862e805701ec166828d051607cc123820d01620c4417082a1054a067c0eb808f00f203bc10180f506f600aa106c28d02da03e415381d482eb018c3ea817702e907ce03d80a5003e00b40ea417580f60f4c0b6819d0bf904d61d8871481a71ff4144406380c601c63fd862880c707cc0c487b30faa) (ReplayFast.packedGroup 6 0x13cc21f882a8e63013433d848f0fea11c4239870503e307c41ec86990be21bfa382c30305fa12ac30883d50d3104d609a848f0936125c24c864d0e5a1a6209ac04d0cf604d422187048e5b0654390c72101d21cae2d7872982f61892390c1cb0e2f058c36d470986061cca382c39f0d9a114c34482ab05860c0c12f4671892e1a6209ac227008a01241118225008e164c36d804d0cf603ec09a84770d320f2c12b825904a6110c24b83a30ce21b7237ac84f09c11b6e2f486bd82f21892359c4db032a200c1738419046e0f72338c45f0c7d182e03d860a8cdf06e4326404d809a12be326834782ee189219cc6eb06130674304404d832a0d1c24784af0dd61a2402684970d32096c13586710dfd01360ca8227044a088c0248047008a095c12a86a10e421d1437f82e306120f142058571090e0b2c312833906420cec224868d05621bec03785af009a072a1a3c227044a088c0248047008a0d1c35987050d32147e26d8592868f065435e86db0dea11cc12b825305c60cc428f853308e20f2c33784530d32110c1a386a08e0b095c37a82530db6065435e847305c60cc428c855f07360e8434c85e9068e058c35081c503421f7237ac6bd032a1bd437fc4730fea0bec30846f58db61af40ca847107aa1a6435984530ddb112431246db8d7a0654113822504460124023804504ae096412986cf0dd61a2416082b10b5e134407481c703421ccc18382fb0c220ecc34c84710d660f2c1e286db0d420c8424346eb860611ca367c2ab032a1b3a35ec19509821af415586cf858a0af42d786890d8301ec0b6856f05191af625f86990d6606dc3e787b88d67089c11282230092011c02283a5073617a42c980fb0ce71644270466d80aa054c1c28430816f117c05b458585b216122ebc4510d9d0a6622782988927113c2eb4349892619b20a6c4b902990cbe1db879485bf0cbc16f40ed865e03b2187c32f061d0cae197832a81630d240584345868a02c21a0c34101610d2e1a580b081cf039c05840eb81d602c206cc0d90161036e06d80b086370c6c05842fb85f602c219fc33f01610be617c80b081d303a405842c9859202c2168c2d101610b3e16780b085b70b6c058433d867a02c2138c271016109b613680b084d709ac058433b867602c2191c32301610c9619280b0863f0c7c058431d863a02c2190c321016109a613480b086030c040584307860e02c225bc4b701610c1618280b086130c240584339867202c2261c4c301610b5e16b80b086070c0c05844bd897a02c2259c4b3016112ee25d80b081c7038c05844c1898202c216ac2d5016119c61c1872a8c5b06e43444611800a1382257c4af0c9a126425586a1068e1a620b5c1ff02d5182e0bf85ae8be30b0c25587628b6f0bb425187d08b63095c12c825308aa124c36e4525869a14922cdc25904aa094c1a6838f03ba20521ccc34d071e0dca014c25704aa094c0148399042213c42c7c50b0d8a0a542bbc43f06e515d634e849106d5135e0ac860886e7095412c8372842f135c2d14213842e084c14641578972163a058c0b10be205e4316414982ae052402a40b18aea18440588577027516660aa81910389165e0ff80c68b2b0eec330459187721cfa1f6c0e507d9163e0b381c501ca0b2a2c3c4910f1d161601c867901fa100a064c0c9038d160606b81528af70274243457780ee161a2bac62d02f616da0ddc07b03750ca62c484528007000c19443d180060f422b7c0030ce5145e00186c082d3000c0b4425f8006097a262c0030b2d04ce0018132813f000c04f44a7800621aa028c00300a10ea600183a882cf000c0b3434780060d1a189c003062510f600187288297000c0a541d58006075211ac0030469100e00186fe846f000c11b422d800608b20afc00302bd0b2e00182ca8273000c09c41538006054a1cec0030e6d01560018054868705ec2de429f82f217da130c0030396071c130805083d30d0c2e3402b800605fc2ab81b7045a08d411b8479088600ac382832f05ae07a414f436d832a072a0a6c403035e123200fc2ed094e0e740ee83cf003e10f421f814c827f12843cf40a186da04fa02fc0a100bd11de3a0805e88771bb402f43818702017a0f8c1f100bd04d609a805e885710ec02f41338266017a209c36d0b611036215805e88171e4c02f44098a2e017a200c4c500bd0bfe17f805e86170c2c02f43ff86da1ce21fdc77100bd0f76205805e876720e402f4347868e017a1d8c83300bd0ebe3fc805e875b1e0c02f43ab8e62017a1c3c70900bd041e083805e86fb0df402f41ff83fe017a1c2c40100bd0e0e1fd805e86ff0ec402f42e7875a017a15dc3b300bd0aa61d5805e84b70ebc02f410b86da042a11dc36d081108161b687a884070e0c02f416b870a017a090c37f00bd02761ff805e804b0db4102402386da1032010c36d0405007e0ee82bb094e0bb4305825b0501000e37a80030b3612842cc84a30b2212942c0848f0af6007c010817b02f215bc2ba80e902c60b9c04e816b0395000e09083dd0046160400186f5091e1c5c23b402380061bd4256858f0b31000e35985770b320484012802300061bd424b8545070e017c11d8591060615cc2bd84490e6a0aa41e583d9056216540bd856f0dd6104c2c2457782421bd424783d50d7908ee09086f5091e12bc2c086e10aed)) (q (ReplayFast.packedGroup 6 0xb5c0c2868d005216ba02dc137087900ee02d8089014200ec30882f904bd00ee030805b010e051c001869d0b9a1a84248844308a60e2401d820901f617a20a3c67b044e08941118049008e0114069c2b7058e134425385ae810f018402d8089014209ac0f283b506821c9c17c861080770e5c1d3803b0cf5018634980d30112089c11282230092011c02281470cf6018401082a109a101861c6834d088a0dcc29a851309ea000c34e825704aa094c35b82b7094a0a6c10880610c9a021c01385af01d2028a0a3c00301a61114349838d069a0dcc29885650aea1a8402d8089014209ac1a080b105f218441fe848d02be1dfc30440d380061a7402d80890142034c12d826b068202c417182f90c221cf41d9838302be1a34214848d088e0f2c350849108aa093c1b540d380b602240508227044a088c0248047008a034c22184470d4213442e680ef813a0c9c30840d38112016c05080d300b6022405080030d3a0b8c17c86110b9a1a84248836b0ac60d1c363864d0f1e062439040a184d20c041a0408985ae1caa030c39f088e095c12a825306560e6427885350422144c3654029888e09541298061072a0cac01484f10bd208441db80fb004e05fc09181630c99018622380030d3a095c12a83b10d4212441b585690a260a6c044862480b7000c34e869900c21a3409a84470942143c2578699026a016c07786a080b7000c34e869900c2059c250868d088e04d402d803b0e9619ea01dc2a90075016e001869d0d3201840b384a10d1a111c09a825704aa016c29d850b0d8a0cac1b982b9087e16bc14e80e900f61e2a02dc69904b2094c20b87bd0796051c3048101032204ac09880a1091a0b2c075805b0161059e34980030d3a1a641e7813500c21a3422384a10b621a84383816585720d1c2d7864d01d20c4c3044135826a0e6c349413587220e2401d83a30cf500ee16a843b03ca0eac429821d043603ec081807b00750186001869d0d3212841648227044a088c0248047008a0a8403380610042111409a859303ca0a3409bc08309c104d6001869d04b2095412983cf0a4901860ff83470c9a0b2439580e900f60d1405880a506020182077c0030d3a1284113822504460124023804504ae096412984550886032636e83cb079e18242c981010de902460f684e080cf0e441d181ff0cf5013637485e8800712bc001804d032a130403380c90d32024424b81350dd61a2416085af01d2096412a8253038e072c0d0814701de106a09ac04d01921a640338497089604da064c00309821cb2033c0030982065403386a10e6a0c8437f83c5090d000e033804d01920d1c3268195026a123c24c84ab0d421a6439a87f50912058c0b383d5000608140e286110a2e10741934135809a0d1c32684450d9e04da064c5e902fa19340ca81350d32032424c86a10da21822064c64d0d9e032209ac64d0d9e12ac064c04d088a04da033c4af01921a243468067056a01342288135026d02460268391012104de026879908a602460488698826b0654247849909561a8434c87350ac21fd438240c98d1a019c15a804d068e19340648699022312ac3cc40c984aa095c026868d08a2019c15a88170a2213f41138225044601240238045032a0244229837309320d3435087110b2502460268227044a088c0248047008a0442033c04d0d1a114412b825501220d1c32681950982019c2d782b9012e1a2440b851109fa0324390869882230e3428f40c9809a089c11282230092011c02283910f32125c1b986a1069a04442c9409789821c22033c3470c9a1304026819508a2089c11282230092011c022806705560b6c16b867b0d120e542cd859302221c8422986710d41019e02683470c9a065426080e9038e072c09b845104ae095439980b105c60c0c033868900aa0ac4062877d0df5024604884c1095d024604b86a10d1a0324326849b009a095c12c862d0c7e0c0c0d184830ac60dec293867b05aa11bc1e5860b01220a4434981d9069a0e341ad40c9812e065423982fb067603241964097863a0c94259868d012e19ec0b2829502690cae228825704aa163a14ac4b305620ce4344413589660134228825704aa04d429785350a4e144c40b82950d1210fc16a83030d7211bc144881b0d2505960268389072e0e441c685e90d321abc0b2830984d610ca09ac04d044e08941118049008e011412c825506e60de41a681050b260444326817d02fe17a437485ae822312cc09a4097864a12cc026868d08a2089c11282230092011c0228395056e025c28884fd073204442c9869908a612b43268135832a1cd41ec86fe812f094c02683950d1a0adc12a830909e2083c0ec821108a2095c14d8135012e16ba088c253009a0e5415b8255061213c41088451044e08941118049008e011412c839906f2164c2e781110bd104d6026868d08a2095c12a88170d1201ec09a430988a2095c28586c50aee175a0f8c32109a104d639d828d06560b5a026c3090dda013433d81f1026a1fd4238847306060bf430883d50e6104d609a86a1009a19ec25884b30e6317c434c41f18e6204d4350804d0cf61a240f884b10f3e1a620f8c227008a01241118225008e013433d87310d120e2c2c981f108e11cc6026867b04aa094c24787f508e211cc1e582e30e0a1a2415f87310d260e7c0ee820f0eea) (ReplayFast.packedGroup 6 0x1a4c014868900060954129805f0cf60e7c0ee820f09e2157c01b86a1088615d201bc25300b61a4c02f867b073e00a434481dd04aa083c278850b014200fc01b806704d2027404840a180521a2412b868d088e1632048c04d06420c9c2e6861080bf00fc02680290d12000c34e825704b2099c13585b70a32142c2af86ed0cd211041d980ef0d4100fe02d869300521a24001869d007e017c37680d30cf602841d085e901e21a8424884550aea07342b480910a4216da078c04d09ae0eb2069c6ed00be016c349804d00521a24001869d07161294248864d0d421af404e86e70bd1017e1bf86da807f00dc02d804d00061a740148689044e08941118049008e011412a825303b2019c02f838904b619ec0f781f5041e091c124801709e213cc304850b0abe141401f857105ee0a04143843900de19a42ba85af0d420b44190834080cf000c34e80290d120bb425185b70a3614143b582870312208202fc1d900b60134014805f03de20ec0698067086203c416d85af02fe1c5c32640f1809a000c014868904ae095410f81ff0d1a111c13a88170a1a1b5c2828565050215d417186a106820d2c18e815f08161842033c0290d12000c34e809d078a019a069c04d00521a24001869d085210241c180678d4218442488455039a0c6c0ff82cf0541017e02d8693009a00a434480030d3a091c1248429086602741c286a10922115422181cd071619ec16780d2806f016c349804d00521a24001869d04ae096407880670cf600dc34c805f04b600640fb8845048e090c204842908661a841c2849108aa110c23e85690a4204040e685b708d207fc16785e9022e1c62080c04d00521a2415582bd01a70d2c1ce8340806f000c34e80290d12128401b83cf073614f429386c710820d743b6827f1051017e02d869301e2019c33d80290d12000c34e80890dda02841d085e901a609ac2db85190a16157c334857503fe017c35040d380b61a4c07880670cf6022437680a1074217a412d804d00521a24001825701a6163436b85650aea1a841d681130701034e02d869301e2019c33d80890dda02841d085e906161caa044c25b00521a24113822504460124023804505620af404484d08143032413580a08193000c3b2869c8143096c02680030d3a00a434482570122163436b856508a615d425286a10c9a02741d6815303620c94246409183fe0b3c10d408983fe0b3c135821a80cf000c34e80290d12095412982bf073e077410784f30a0a149c3a1836106be09f421b828108c60e2a02dc05b0cf600a434482bf0c4a11240bd817702f216bc32685e905ce03ec31d80750c2a058c34c405b8c4a05e42f483630ce501362578227008a01241118225008e123c014868900b60af4261869900060afc33d86ed09761a842ba85670a6600dc2c984fd058216bc12c825500ce0e441bc87bd020a043c026406780521a2415f867b044e011402480470446089415884d103fe0aa41ee83fb078a04041b2405b891e000c34e80290d12089c11282230092011c022805b0cf61bb404880890d321c2c2c984af09761a8422a81cd08a61e641c483a500ce17a41ee83fb078a2092048c4af00061bb401486890d3a16dc28c855f0aea1a8424784530a1619a402d867b044e08941118049008e011425c86990e161e641d285930bd204cc395405b8dda016c04480750d3102260148689096e130c33786a080eb0e8c050405b891e000c34e80290d1216dc28c855f00b615d409f86a10d3212e4257405b8d7a17a4014868900061a742db851b0a0a0bb4113822504460124023804504ae094c21a84450c9e207c2c983cb01f611da014c6ed005100ee16184f6805300a401d805b058601d201dc05b01121a4c01d839f00eb19ec0f384e080b70224349802900b61a6403a867b05860e7c01d405b81121a4c001869d0052128c02d870a80eb016c39485af00ea0b6404886a101121a4c001869d0052128c3e885190d8a030c234825b080217a401c822100f6084a048c0890d26000c34e80290946095c12c84410ad2159c29084fd0a6600dc34c80c30e56000c34e80290946089c11282230092011c02282d900ea1f4415a809109a1030e1c680d28123096c0b583fb03fe0e1c0a1821d011e19f203ac02900061a7417182f100ea174a044c09100b600ec1c484e102060d9a02dc02905560b1440e85ae8077000c34e87650053000c34e8227044a088c0248047008a095c12c82530052123c25784bb09861a8434c8455088604d4064403780061a7412c8253079e0e6c20b402980521a4c02d8389026a0e841cf838d0d3217a433d826b006e0e0c26b8430806f045413582d5007610c40a880368077045413582d5070a00de01b83d1044100de16a803b006e085402a808901861844180834a822b09ac16a803b04de086c10f81e1022a0e141c18055063e184208ac431022a080a02dc05b0d320d1c326872103221822069c34d06e5016e01d806100061a740148693079e12842d886a106421a340b28452805300ec0148699026a034c33d82d500b50406080860881a70184113822504460124023804501a6028600182330d3900a601d80a1005219ea050c2d503ca0ed439380890ed21842044c2e10511021e03d843c80c3089c11282230092011c0228443088e07c435040298076016c10382ab0592)))) (q (q (ReplayFast.packedGroup 6 0xd8c0e6400380b605ec0bc8177056a126422481f1032a000c22685f708a612fc1c6803f0be5000e2248499056a05dc0bc817b03e2065413a805b062e0a4c04585030a32114c3cc8395071a03342b185690a26073c156836f03a2133c22f845d011a0bbc14083310666015c00140cd832a09d418b871f0cee120c046845d08b60fdc1b882ef019a1bec2668281066601ac02b823d1006164a045c44909320ad402d83170a16157c1fa82ac80b7022c22a845f0c8e022c22f829300b6080407c844902ee05e40bd8317056a126423c81f1032a05f4359808d05de0ca40b184bf06da032c19982af0a35022e149805b040203e413a844902ee05e40bd8317056a126423c86770f46158c2b485030a32144c22982ad099e07d40ba81f1030e022a0fac27505661394005417585da0bbc34385d90d6e05d20c3c1950d6616240b184bf06da032c19a833304160bbc2d6880f0ba1022e15a84530bce1adc15983a30be60bb42fb84db0bf1016e07c8275089205dc0bc817b062e0ad424c8479040e07c404585e302fa19dc3d185630ad2140c28c851308a60ab41c481f903fa133c27584ed09ce002c17182e505da0bac2fc805b107a0ef41ee417d88be177a045c49901f20c5c15d808b0a16157c156848303f20fc41018107075d022e2248499056a05dc0bc817b01f2081c13a83170526140c28c84530116029c33b85630ad2144c0e782ad03fa133c27584ed09ce002c17282ed05d60bbc02d85d9069e05d2053c45508be191a045c503056a05dc0bc817b01f207c413a81950116117c04682ef050601ac0be408d89d2169a045c44909320ad40bb817902f603e40f8819508a61464281820704ea0c5c14984790cee15ac2b1856909be144c0e787c3055a023404581f903fa133c35984eb09ce135400582e505d60bbc03080a707860d3c0c384e90b71002e141828106620d5c11e800a83e317842d487e30312006c3dd865c83df09d40bc82b5093211242f985f908aa0bb43d185030aa60a04229835908c9068e01c82d90149062e15a84990ec503e6224817702f205ec15a84990526062c2b186c708a6068c0f080f90b66194435486ef0fe218140c483ef0ba903e624c80f90b5216fc15285a70eba167c040875881f30e2403d81ed01f200b43978079024616240ac81630c0107b6186816d0312160c26282e30b0d078624c85a10bf2178418681cd8c0a1aaa0d1c389032616842f68541085601e4100419383261fbc2d4419388c206540c981851006024407c82a50ade151c146839f05b2148a0c9c0ef0b65062e38f824b0c8e05f40c285b30ca203bc2f6418580f619520bec5df0c72201404841758bf216fc358865d00e6064c401416780ae0cc20b2c4c301d207220b0c083045905460e08544828f128c01d413d81f6082209bc637026e05ec2e0406d89861fca02fc3bb04d60882004c1070e35000615f839f03ba0d6c14283610f8210fc1a8800900da0a0400082e905ea017a08fc0fb005a185408f8151040904de0ba861b0c6e06440c54135860611ba099c2b50ec903b618e857a800708f400140c1818203b208bc2fb05be1dda07ac0f50c1904560e281c701b60142089c13102560164069c0c101a5043e2f681790c5103d631481790bda05ec2d9817701e904060808628820b05ec314410182f616ca07ac7f103221942078c0db01d60152057c17f015d03be35481950fe1034e09e805481a30eec18440c980f60294348828c8187130c07580db0cd902862778538812306540b6408986020be43b740038006132203ac00301a1019e001822880c3000c27c405f800613fa025c0030095016e00184fa809b05ec2ee4049857e1132023c1b90c010116161844c807f201c2fb403782f6187a014c1630389009e07d86668007011402380490446089411380290d1200dc2228003057a03241c4838d072e164c2f480fb06ee019a001c6db068e193401b8227008a01241118225008e111412a825700521a2401f868d0562205c28884fd0186164c00186d70aca15d4350804d0d3a03ec013867b0c7e0ee40b082cb00b6128434c816304d6072439280db00a9016e1a3864d04aa095c01b844500521a2401f868d0562205c28686c7009a000c34e87990fae1a642e981930e4100fe01b8445000600fc19183210d4215d42b384fd00be016c326405f806e089c02280490446089402384450186164c35e85e9004e014433d884909c100fe01f867b00be193436d8027844e01140248223044a011c0148689006e111415f859b0b260e5412c825504a601d434c883702c6041436f8379004e03d429a405f806e00a43448445007e19ec15f839500061b9434e403f8c4a00fc0bb864c80b700a4316403f8c4a0b3c01b8445009a00a434480030d3a00fc0bc85e900b60b2c350863f092215d42b186c70fae174c071819304c1016e02685990c1100fe13680eb016100de001869d00b61a4c01b8699094200fc376870a807f00a43448227044a088c0248047008a0aac15882bf09a219ec0ff82a1044e011402480470446089401486890562134415e805b0d2600dc34c839b00061a741e78061064216c4350403780b601340148689044e08941118049008e011401b82ab05620af415f84d10cf607fc12d826b0112087c41d824704920d041a5842908660c8c09c403780b6) (q (ReplayFast.packedGroup 6 0x17f41aa804b0006186c3a280da8097103c16b84bd014e012a031c0670c260e7c30c81bb0c1e1d9c03d806280cf186410381bb0402183c03d80670c360ec403582d7087901ae1ca876680cf01ec2fe800300c70b5c1454061858e168c16182ab040e17f403d81770c02011e074843d019100ce15f80278bfa03042fe80db0bfa11240308613008e1c2c02380610c2606dc2fe86170de200cc2e287d3004e203c07e40278b8a009c03585fd0892130c25c861b0006183c01d86070d1603f2019c02700de168c0238061036e17f4224803308a5011e0308613036e009c035848f09461244250861b0c2e1bc402385ff08b2019c03785a301d2018c00580e680cf17143e983a880c7186c309802700d617f4074815702ca002c3e982cb0c0e1e9417b827107da11ac16883cb0c1e10cc13a806306fd01860db802700d617f422488030fa614fc037802f0b46181c016806108a6128430b86f10dbd01861c483a30de21852013c5fd0892033401384a305da114c0bd81770712168c300803301f602f42ac850706ee0a1a019c10d0c260e6c1cf86170de2181c1868594804f00cc013818d0bfd011e0c484bb022a17fc165818d10161712019c0330c2e128406680670bfa112401382f708da1564229813f0f3205ec28383890736181c2d18337050e184c01c82db0dd2183c0ec821d06fa0fea013c0cd0066185c01380f90bfa171430280fc804f17f4224858b004d00ce019861b008e00cc30d84550922033403385fd0892180c0b184c3026a07240e581a103121f4c242845700ea17fc17b85530ab2158c14c84930ea2114c26e850707e209d41c48183016e0a1c21883c1063209ac28a860703b6018209ac1350bf900ce2fe80f9006604d607480fd82f6168a019c0cd01f2058c019860f04ea12dc03381cb03121f4c42585fe81f3036c2fe40338bfa00cc06dc1770c0100ce25b8321019a17f40b1814d01e205ec0e485a305960b441388032819b03042fe40678bfa019c060c1790bb502f630280fc80cf019c1e7861309420f2c3cc80c080cf032c2d183cb0bfa185c03383cd0c2605e42ed80c1076e047c29f4067819a124430b80cb0b460f2c2fe84490c0605e40bb85db0c021bc406d84c301d202b40e586070bfe06243e984570fae15642298507073e02f403340db8bfa033424880cb0b46112430180db0bfa000c30784910892141c2ac845301f203f62e287d70bfd03e62fe81770c0205e42ed80730c0a1a2c01380e7873e181a066c6170196168c2fe861b019a128c07385070ab205e40bb85db0c021bc40ab81890d4617fa073c0cd094617f4224860301b709dc05e855500ce0d6422940cd8c36185c25b80cb0b460f2c2fe817902ee176c30086f101d202b40e485ff0596116413886c3086600cc30987a506fe0b442a1860e819705ec2fe40c1804e11da05ec2f3048102ce26181c7038a036c0a940ad89860342055c1b50181029e17e825c80d30dd41a44019803214b2021c017014900ce073803300d2029402180b306950286016878481170ad425587068087010c1a5407f80720b6c051407585ee02f202dc0e701b20152025c66b026900fe073826d016100a6135834a804b05ec2cf401d80ee024200dc0770a91002e16d879a800700a400181ad034e069418b82b50932112400d801d007e09d40bd81710f861434285851908a6191c282845505da133c012833309b2002a01fc01d0036000c0d3803f02f6169a01fc5c90c8218f416c807f0afd00760018171003600a40d581ad034e11243238317056a126422a82f1003a146428d850b0abe1b1c14d844108ca114c1df841106e207f405083f8803b0bc418b82b509320094198803f0a16157c14d844106a6007201fc4550aa6114c2328415047e0994280857d0095006e15a8499007e01d402d82f108aa0c5c13a801b0f46140c28c80ac80eb00a400181a70c8d016e0148003034e0ad422486410c8e05e43b281470bbe0e24321872f0afd00fe00181a70b92000c0d381a500ea00fc13c868f0afe03fc2ff403f819a000c04580cb014e11ec0d381a500ea068401f80ab01be00a400181ab035a069418b82b5093205ec2b685b30b7e09d402d403f805205e401f85ec819b000c0d381a50c71032e0458003034e069403a81a1062e0ad424c84490ad2144c290845302f205c414d820b066a032c2ef86390157058c0e140a78006069c014831708921104323408d82f616fa045c003034e1914224818a80eb1fdc31c405b80361e8c17685030a321d540128333015601d202bc08303bd00a615a84990892114c0bc8003034e06940d0808b00ae177c31c8645097e00a202bc425079100be07e8590804b059c199400380060a4c02d802502f605e40bb82b509321124017845508be015c229408b832a18e202bc38d0722015c04585f880af0e441c6864307121e9c02b85a6805f000c149805b02f605e40bb82b50932112433b844d0ac60dec3638453071a00bc0c9808b8bc217dc26d85f2805f00940f0838d005e16cc2dc85ad042e16f2017c38d071200bc33f86850d0601ec08f81ec805f0e341c480570d4a00bc2a34057807203ec31881230ca2058c3534003856a126422484530006029c13a805b0932112433b85630ad2144c156836f099d00fe0bd817902ee12642d085e10bf207bc22a87a30aa6) (ReplayFast.packedGroup 6 0xb6c2f5858b03b2017c32d41e78cba194c32b864b04ea192415881dd03f6079c10786b709e6118c41540d78966030a028c05101ae127a100c15906fe02820fec4b7018507e6269846683ef0c8406141f58156029c0944029898600a2013c0ff032a009c0068011024b060c0538125025107c604a817b0b5507be31181ed80ea154204fc05b05a2027a0f5c0af0cad070625e81c083cf0d341c781dd0ee907962ee81e182f61682040c081003503362f382c30bce0adc16385ef0b42021c06640f387e603ca076c0ed018506a623982fb035211c20efc687093a1ab20b9c0a706d904de16981ce82070c1400d40c382e6040a014c2d5018600a2081c65f020604dc2e041038156040a071c0e30035076e0f282d91039074e03d817f0ca90746053800a839f0aec01c840280ef01dc01680a48037006c36485ca839b0af422641c9897e070200dc1c90036170a0e4c1790b8d070e0a2805a8383039c07c8470826f04dc2fd41bb800e17da088c0ab0c7103ce05585e0811708d40ea8237045a022c3ff857301e6160c08882d30a9a111c0dd855101fa151c0e087b1018205dc2a741c1888e128c0da4111822206ec224855083771fa42a3830d01e6160c25181d501161ffc2b981b5857a11a2088c0f30b06128c0ea808b0ffe15cc15e822d046e08d40eb8551089203f42a3845307120e8428e80390f6103f61b38389099503ce04580f90aa205e40e9408b845a08dc0ea823500f615cc15e808b0a9a154407e8547036a06ec2c181790f62066c0798111061506ee22484ca836b0e841c6830b0f6103f60ea87e906ce0ee40bc85408117075404585470fd20d9c1b4838900c61d9c2c1408b80f615cc0398447057a08b411a830f046e022c3e3819b0a820e842348767091e03f42c140db8aa201dc2d2400b81b6002a050c0a1001506b6122800a8227044c00541ab8382002a0a4c149001506962cc800a83470bfc00541a1881a002a0cfc65900150676197800a83371ad400541978fe6002a0c9c7ed00150646310800a8297052c005418b8e06002a0c3c7130015060e379800a824f049c005412d825a002a097c12f001504ae095800a826304c4005417d87ae002a0acc1590015056e0ad800a82eb066c00541718c66001c14f415d84e602c2003c6330686057400380c082cf051411d41658d2e002a0aec8610cb50546047807e827f0ee42c241298252002a09dc1d50519045e00581910382160a081c151001502d6074806d80da002a055c1910015015e02b80ab02ea02d41f4824706d2040c2ab40b580ae05d434a83d9016a1c042ab40b580ae02ac0ba8135032a0c3c2ab87bf033d02ae02b819508ea05742dc83d90169015e0ca80ab0e8a1ccc0ae848f097e015c2dc406182f2168202bc1350b4a01842de86270b8208e402b822b03e6113415481ff07b9015e11785ad0746155c02b813a815704d417e80ab091e12fc25a813f0b7a170431385b903e611340b340ab85fa0b842d2813502e216e408b8449015607cc2e0857b0b7a12ac385415d8e8a1ccc2e084bf0b7a05740b241758b7204fc0ca87f502aa1a5209fc4b50156170208bc5b9032a11c4399813f05fa169409a840f07fe1704030815d0042045a0b8c13503e6065423883df0b7a12ac3cc81350b4a065423883df0b7a12ac22481678aae04540b3415d854e16a40ae844308f20e6c09a84ab0b4a018422982ab0b2d05762d28179026a12642d0879902ba07ca0b2c1350932169422781668157059405541678df216b20b2c5a502f2055e0ae85a08157169409a8499089e07cc055870b0b7902ae25f815708f212fc0ca85a5026a05e42d0816306da02ac0e2415d8caa0a9404841578332083204cc099001504d60ab82a70b5204d40ab87330b51055e260814c826b055409a40c384d6096c06141558dc2002a0a6c2a70b5104fe07385bc826b0bec09a413b8d9a16ca09ac3070d29045608182a90e7d03fe07f800a81fb0f8400540fb87b6002a07cc19d001503de1f1800a81cf0f9c00540db877203dc33040cd85a2032607480c881970b840584065800a075a021c15d0015009610f851d043a0194021401b8b8e009400d80c18276002a05bc1970015029e0aa800a80d70b24150406387d6002a030c5c1000616d2025c1070235011e03d8033821a074a013c10d061a0242005c0630c02011c30680610c3201ac01382c10b4603a401986070bfa05e42ed804b001501862fe817b0bfa168c0308179061901860318601032a05b4025c0770a7d011e0538607008e018430c804b095602da05ec4490e1d012e0318601032a02f417e804a817b018c3008617097e19ac2384061808e029c303806100c617f422480bd0196168c3b2814707120e9c30985db0de2185429f40bd814e181c02384a3016f17f422486f8808f029c2fe80fd00c6180403d82d7008d029e06585a305b214fc03ac1e701060a32035c2bd004d019e03d81a2809717f407e80610bfa112402586170746019c119861880cf019c03d828e80cf019c30981bb0c1e17f40f5806b08e6199403a80030c3612d406d407585ae01ec409406b8bfa05dc0ca860080cf019c30d80630e8a1802033c04b0c2e06ec30785fd0892125c35b406382ee17f2025c1bb0c1e018c033804b0c25019e2fe87cd085a12f4001861a8097018c0dd860f040e))) (q (q (ReplayFast.packedGroup 6 0x5dc08e818f0ece18ac00f807100f60b340e985f103dd007e0bb839b079e1d9c31582bd003e02ec42f83e504c607fc01c82bb05a6087a03bc14100021f54034865d0b52084403b807100f3153c03c81470c9501de108865d094601dc003809d83360e2c3254077857a0844251870a809f05041cd8168800301dc000804f040e015405580ea80ef013c00082070349013e027804d0302013e02785a5000a0002027c00100c20016055820701d2054a000c04f02fe000403b85a48003000416b80050fa901de0bb804e80031f54000804f02fe04d406b8077013e02c203bc1410faa013c038800102fe04d40e0800700ee0ac43c3870c80ef03e40d5854c800308740a087d5009e218c0658071094a02740fe800707360f3c08e818f05ee11b42ac85070a5206fc0bb857907a6000431180c3088a01da061c11d031e12941e782f708da15640bb85070a520e6c0df85790002188c1e9845300ee0d341ad827b0a6e07e204ec4a505a207dc0388123000e0564068811d05ee0f941cf82bf0716111406183cb01390346135818301a1048e252807107360f3c09182bf023a0bdc061838a824705dc04f86228197032c03888650f0e12941c58123000e04be0cd83e482470e6c0e182dc823b0c44088c05f00e502c60e080d703ee0b440dc80b1041a0c1c0a285f50d7e0572062c39b038501de01c82db057604dc0ff83fb024601dc08e8138813f07dc058820d028a17d40d980c500fd013e027865d01ae06a2027c7d5009e087416b800580f604641458093014a00140fb809f067e080a027c21d009e196c0fe87d50de20504038816706220bdc23085950c960e7c0ee82bf04221f8c31c818908b211ac1e5809d069a008408881fb052609d40f3828104c6140c240842e8223194c0fb82d10541013e0a087d500e2059c10983cf073612840e1864b0ca601bc2d4861f0892114c097803906220504091811b02220aec027820480df12841cd83cf05ee01bc1608453086a10e43a78464807f194c30f803f0892114c088812f829203640a8411180720c4417b812302360aec085834d02520624088846d08b21564369852904f60d6a094c1ab025604bc09441678faa0c4402f816702d9027604e81a083a710dc2954005860200120e1c2b1088e08ca0d4c0f9035106f60c686388373035c0fb80b1068a070c10641af826a16fa0c1c00f0681054e0e581c70362052a06fc0a701bd050e0a9855a828305042dc88670cae05bc2a3414182f618ba097c251008103ae0758808802704bc0958013008104ee2248634823b0b4410481bc80e701cc0b6410383ae0aac06385e481e3088c2df402b90c602bc1f980f903a61f7c01540ed8102040c14540cb82fe0a9a061c437087203d40ee86ba816307dc061406b83ee01aa04dc405057e16b2002c2f905ae01ec002813a80cb17e4016c1790c69003e12681c10436019420e841f078a108c2108311023a048c0a18229043a03b402d800f00e6026c0658780801f019420e84230436070412683c5062204740a1841f0842003c114821d00b603b40b6805f0f020b8405881eb040a0272007c123038200b410e81af01e2038c3c082e101620d9c0078367043218ea016c1230b2a00b4043863a80db1c742c3406582fa019410d81c100da0c440a084c3084e07f42ca81b8828301b405a806d04360704126817d0622060c2ca8065028206e410582e1044d06e6126844b01da01c40dc864b072a08820c1c1590435021e16b80868283086c0ac818300ca086c188811d028208120c1c17d00ca086c12681c107120eec22280ed0456089c17080c280db086c10e84c302c601b4078833d0862060c0a081a4835f0be4044817b0d29038e07187d3039501560d881af00a908ae03880af0442192a112c3bb04d6130c373422382f618d210ec069029901960be806483d701a40a6844305560b5c16d807103d602bc10e84f70c95019610d837f049a019410d80f7038209340ac837f044604740838225045303c4036422580d203b40f580af0b52197400486e302d903b617c8225011101960fe80ed00c9089e3b7822582ee198a111c31104350886366821d83721bf210dc1e1016a1f5210bc121052d060e1dd80c1007a060a0f0c121052e1692090c17903c10196032812081bf037c0e542158cb6070432e42138cae12841cf82bf08a60846224861e8407080c061416780fa153a06ac0c302ce0832054c0a9061d02160548084808302a4020401b81aa006a03ec07d00350386070801a81bf037c00d41998332006a039c0730035083e23c84c6804711e401140c3890e030a106c48b0185082e24680c284130c9406142078976030a101c407018506c60d880c2835f06bc061409d813a030a0fac4b9018500d625a80c2804b00d401241ad846206b208fc3b7023d078e22186d4839f0c440fa415f838205c2056c163015903be0778070807f0b6c01f413d876e04f2089c15f022505d61da81e282df02ac0d54169800e138a034c17f006d002630f800902f21782004c6510312017c004817b0b51017e0ba801a8013124422182f70f1e0e2c2a9864b0abe00e402f865305a601a415e887b0eca196c1c4838d00121b8c37b80bf02d101a616984910336196c03482bb0616073c3718827020e027a034c45502de01a202fc0390922110c00182750562) (ReplayFast.packedGroup 6 0x2400787d480130024009807b0033000405587ea80271694030800105ce1cbc2ab400f80020b9c39781d5034500260348003012a0052001c0ab003500060018001015e004c004802b05e2033c0a0818f07de1574290801902ee110c0a38623036e05fc0a6800f03d9000e011800301e9008e01180250c3e05e40008443001205042f080790131009601180a90049009e0b78550804b008c0b780ab008e1502011c21d00060054055810100370c340b6807503090066004800109320a8a009c0130a12004c00c814d023a004c42e401980d2004e0f4817b00060164013400f85b20b343404003801200040a082790006110c24c82bd001e11a4009400f80120af400084990886027a001c00f000209e4004814110fa000a007c009000212540a08443036900260078509001e002402c400f8012000400780af0032178408e821c8033002402f8019061a01ca00cc00903d205ec09080c100fa155a004c00f01ea002400c8014801300240558019004a0bdc014801b0b42008c000849108aa110c0a0839b079e070c23285b50aa6157c01885a7034e1692018c4550cea0aec058401b8052009400480ab0032050403781bb0036085a014c0250002124400c8443028200a41c585ac805300940008491088605040bd838b0c45009600c8001028206bc0bd81e302be18d2011c1bb003702cc11481450449006600c80a9001100660008009016a05c424b804f01d2110c0a0801908aa0bdc1e7845308ca0afc2a9855f003603840558001014e0c440c887b701bd006e0b785228033045c0b780e900461502004c509043a003c0388001088602bc0a085e1001206ec10a84910139002610e800f00e2050400080af081e125c1cd87ef0132083c22a82f704260f3c062864b08ca194c01f855300120c542af81ab0f5e04da007c00f0a12006416b80ab0d810066007801583021f6a007c00f10ba003c07081e5001f003c000814100320b5400a803900fe125c012845500361c542a9807b0622019c05f805b012605243a4804a804b000403f8028803703b40c781bc802b087400d8015001d006e04b800c8033003c20780010282006c16b8589004a125c01883cf00f6011c40e804d0312029405f884d0a56016c0a48019069a041a018c001005300ac04c402580360b5c0644023898205ca00dc01b035e003c00081410886125c1cd80248037003c10e80158002110c0a080c10106040c2c5400f801e0fcc00a800f037602d42f0401583ca003e0dd801b0336006c16b81bb02b201ec188881d009a0a2c00a81870236003c096810b06fd006e10e81bb0986000400d80ad044a003c0be8029004605140d2401b803606ea012c1f108a5006e26180ab01820c4402e819701d6020c0b0803d046e0104092400d8d3e0302001c00d03ca003401b80010932110c0a0816f0076179c2a8800d0002000c2f78037015606ec021801305a602dc12d81ff061a0094088816b021204a2006c0010932110c0a0803b006e006c0dd800d0c460eec0c580310aa1003600680bb82f616b2006c1bb02f60eec060818b001a155a05bc001088602dc0a0401b806e00040dd8499088605040cd803b0156006a05bc38d099500de00081bb015e178400080af016e00dc0a640b780021264221809d0281004e0dd8001015e004c2fc81c90bc1004e00084990886050401d86f10376004c10e81c901e1004e04c801303361a1a009c0b701ce004a04cc7ef0cb9004e41e84bf035a030c04c817301ca034c009401f832a025400f87f080ff03a40334053832a130407580e900a6053c03f85228163115423f83f107f50176261816301c5013603d8118803f04340ca815700a606142a881d502da000c14682cd01b9006e0298522800300040c08001003e02ac00d814100ba0134186816d00eb020c0bd8550809b01340dd806f020901360fa80550099017600f800102f607a2000c01f0282006c00084a300ba02a405d846901520aac16181f30b5a01d42ab40a982de05e42a8405d803600042518141003e01740dd80a901621c2c05dc4490b4902c6251816f0aa2112438540a9803e000405485a103e6061406040a980020aac00f80ab02de02a4023808b019902a600082bd01e9017605581f500aa02c202cc17903d1009e01385a10b6602040604027861a02ea00dc01b005a006c2fc802701e1015618880a7015606940e580550226016402e81cf078e0492013c0010036007c060869f0d520af409d80cb014e02ac0d280d10395006e0138181004e007c01a80ab0fea1ccc000801b01ae02a40bc85a502de08d206bc027003e00d4399815502f21f9a013c01f006a055406b817b0bba009c2a840d780ae035c070c16f0a81037e15d866081ab0b8406a40d7806a05cc04c80d181ca0152065c48f03ea013c22940c38fa6037a00dc0350fa6030c0ad801b029502c605885a0817b11240bd85f10b5901de31480bd0cfd006e02a801b00ed030e0e281cb01c2015205dc7d300e502c605881c50b02071a058c1b10286015203bc0350332071a00fc01f0faa01dc3bc821c80ef05dc01b85a90faa1fbc00fc07702fe01dc00f8862813f1c2c0a0401f80ee1f540008141003e001c04f839f02ee04bc2d2409f800e027c0bb82c3043a15443b284450401027e097821c803f01dc00087d5028208741cd83cf0952)) (q (ReplayFast.packedGroup 5 0x2402c8017000203bc00f804900a5007e004802500921a1a00bc00900b2005c0e6801e802f002401280450d0d003600685a50302000c31a85dd062202442a8801700990036001800d02f606ba006c179001a05ec02b400d8012006c0018025004217e400681df05be031a00dc0030056006c0bc80188037000c00d802b8c66072431a401b800600540dd81c90119000e00d802702f2000a00dc0150007006c00180010012016400c8025015605bc3f880490a45006e0088009004a02ac226801b0059000e00180a9002a000e00480310896000c00c802380120e4c16182328033002402c8007862206ec003806703aa00aa001c009089600cc03c80190006021407a8017013900460dd800900f202ac0118043003204ac098810b002201042a040338fa60c340b6808100fa02e40ea809c806300943118179001200942f380310d0a02ec0338522806300cc012863d031a0bc424a806d006100ce012803302f2179a019c7d3004a1f94019403b801200842ce806b005b07c404d85b2804b0094031802d004a0074045402f801208e406a402d804a015c012819502f60784007803300761542012c025012602a402c4025805a009400c81e1005e0212016c047005a0f4401e802d05aa097a023c02d05aa013c02380830a8100f60388179011100b601e8117001200b4209803d0126002402c8397026605e4315402d807a017c028802d00b1017e004803d088a01fc0288059072e132c087405185a600e4028800a807b03c40f0806100120c4401281f300de1c8c0b8805f02c6027c01e82350d2901be0f984a30622003c080817b0c3a1f840ec802a80c30784027c31100c10096027802480631b64004402583c2003c012803080c7130403a405b840e0152027c079022100963e98062801301cc3ea8073043a016c188802b004a00240ea806f0142049c027407380e6021c01381e0810f07840bc805880e7016c188802b0156018e019803b03a9007607f801c80b303cc2a0830d0d3500961888058802701e4031807303aa0092003c013000d00060438000813f05d4000409d81fa000204bc43d0001024e0e8800080ff076c000406380c6000203cc7e9000101d60b2800080e71c04000407181f60002037c1150001002e005800080d320340004067823e0002030c6790001017e09e8000805f00bc000405d827e000202dc2e70001016623b8000809f152c000404d833e0002025c19d0001011e4298000808320dc000403f894e000201ec849000100ee20c8000806f1fac000403183260002015c367000100a61b28000804b0da4000402381ee0002009c3b70001003e1dc80008013) (ReplayFast.packedGroup 4 0x800302ee001c07c8005006d001e0018177001205c40088019004608cc155801d000e005c31583e5001600540a4801b0042004a001c00902e2004403c80190006007c1198017001a003c005812700510026000804b00120752000c0010fa9000e00180010131008e0008864800b001406d400b8016000a004c00300ce0022010c0d90005007e00087e30005001e15e8006803b0ac4003401b811e000a00cc4450011005e15f8006802b00e400140138146000a008c39100110036000864a800f03d4001807b000e0b5c04b40078026000443280010a120024001800707220034222807f0b760f92006c009088a16ec0064007800214240dd801107e6002400380028023002400180010bc2019c2a7400d8002000c2f0805d0c95001604a8003843a0006001802702f2000c000800500060004006805500b100360068003000200d408b400d8012000c00c844500460024001801909560e4422280250eca0ad415e8681007e01da001c0010006003431a8035032a072439980690fea00bc3b7400d800605ec02b85be8007005400480250006188c1ca85ab088a00042ee876500b5000e000800300121284012800d00761e62006c0250179000e00a8010800300340018001021a05e4032801d0aa10006006801b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480397 : (runProg 6 (evenMask 217) (s2480397,get4 s2480397 0) p2480397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h22 h28 h58 h60 h89 h90 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s2480397 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1813,Z2839,(R Z4002 u22 22)⟩,⟨(R u90 Z485 90),(R Z2138 u58 58),Z3234,Z4106⟩,⟨(R u90 Z908 90),Z2366,Z3689,(R u90 Z908 90)⟩,⟨(R u60 (R u28 Z1414 28) 60),(R (R Z2642 u113 113) u123 123),Z3910,(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1870,Z2888,(R Z4037 u91 91)⟩,⟨(R Z596 u92 92),(R (R Z2217 u105 105) u123 123),(R u60 Z3275 60),Z4130⟩,⟨(R Z1021 u92 92),Z2414,Z3762,(R Z1021 u92 92)⟩,⟨Z1553,(R u60 Z2662 60),Z3940,Z1553⟩⟩,⟨⟨(R Z295 u69 69),(R u37 Z1911 37),(R (R u57 (R Z2929 u25 25) 57) u58 58),(R Z4056 u93 93)⟩,⟨(R u71 Z739 71),(R u60 Z2239 60),Z3306,(R u71 Z739 71)⟩,⟨(R u71 Z1172 71),Z2482,Z3830,(R u71 Z1172 71)⟩,⟨(R u28 Z1618 28),(R u37 Z2716 37),Z3959,(R u28 Z1618 28)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z2000 71) 101),Z3158,Z4080⟩,⟨Z798,(R u101 Z2304 101),Z3613,Z798⟩,⟨Z1225,(R Z2567 u58 58),Z3881,Z1225⟩,⟨Z1749,Z2791,Z3984,Z1749⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1819,Z2855,(R Z4006 u22 22)⟩,⟨Z503,(R (R Z2164 u105 105) u122 122),(R (R Z3259 u123 123) u125 125),Z4114⟩,⟨(R (R Z964 u81 81) u91 91),Z2371,Z3712,(R (R Z964 u81 81) u91 91)⟩,⟨Z1500,Z2647,Z3920,Z1500⟩⟩,⟨⟨Z161,(R u37 (R Z1888 u5 5) 37),Z2906,(R Z4041 u91 91)⟩,⟨Z652,(R (R Z2222 u105 105) u123 123),Z3280,Z4138⟩,⟨Z1123,Z2427,Z3778,Z1123⟩,⟨Z1569,Z2674,Z3945,Z1569⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1937 101),(R u60 (R u57 Z3003 57) 60),Z4066⟩,⟨(R u71 Z751 71),Z2250,Z3318,(R u71 Z751 71)⟩,⟨Z1209,Z2486,Z3840,Z1209⟩,⟨(R Z1657 u92 92),(R u101 Z2742 101),(R Z3964 u93 93),(R Z1657 u92 92)⟩⟩,⟨⟨Z386,Z2051,(R Z3181 u58 58),Z4087⟩,⟨Z803,Z2336,Z3642,Z803⟩,⟨Z1232,(R (R Z2592 u113 113) u122 122),Z3885,Z1232⟩,⟨Z1754,Z2796,Z3988,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1843,Z2860,(R Z4010 u22 22)⟩,⟨(R (R Z540 u73 73) u91 91),(R Z2169 u122 122),(R u60 Z3265 60),Z4119⟩,⟨(R u28 Z978 28),Z2379,Z3721,(R u28 Z978 28)⟩,⟨(R u90 Z1537 90),(R u60 Z2652 60),Z3926,(R u90 Z1537 90)⟩⟩,⟨⟨Z183,(R u101 Z1892 101),Z2910,(R Z4045 u91 91)⟩,⟨Z694,(R u60 Z2226 60),Z3292,Z4156⟩,⟨Z1128,Z2456,Z3787,Z1128⟩,⟨Z1589,Z2680,Z3950,Z1589⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1941 101),(R u57 Z3013 57),Z4070⟩,⟨Z779,Z2256,Z3384,Z779⟩,⟨Z1215,(R u57 Z2497 57),Z3868,Z1215⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z2776 u22 22),Z3968,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z477,Z2057,(R (R Z3206 u122 122) u125 125),Z4092⟩,⟨Z864,Z2345,Z3652,Z864⟩,⟨(R u28 Z1347 28),Z2600,Z3897,(R u28 Z1347 28)⟩,⟨Z1760,Z2806,Z3992,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1859,Z2881,(R Z4015 u22 22)⟩,⟨Z583,Z2194,(R u60 Z3270 60),Z4124⟩,⟨Z1012,Z2404,Z3758,Z1012⟩,⟨Z1542,Z2657,Z3932,Z1542⟩⟩,⟨⟨Z187,(R u101 Z1901 101),(R u57 Z2921 57),(R Z4050 u93 93)⟩,⟨(R u7 Z720 7),(R u60 Z2233 60),Z3299,(R u7 Z720 7)⟩,⟨(R u71 Z1165 71),Z2462,Z3824,(R u71 Z1165 71)⟩,⟨(R u28 Z1607 28),Z2689,Z3954,(R u28 Z1607 28)⟩⟩,⟨⟨(R u71 Z362 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57),Z4074⟩,⟨Z791,Z2264,Z3470,Z791⟩,⟨Z1221,Z2553,Z3876,Z1221⟩,⟨Z1712,Z2784,Z3978,Z1712⟩⟩,⟨⟨Z481,Z2117,Z3211,Z4102⟩,⟨(R u90 Z904 90),Z2356,Z3663,(R u90 Z904 90)⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2619,(R Z3905 u91 91),(R u60 (R u28 Z1403 28) 60)⟩,⟨Z1765,Z2829,Z3997,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1814,Z2841,(R Z4003 u22 22)⟩,⟨(R u90 Z486 90),(R Z2140 u58 58),Z3235,Z4108⟩,⟨(R u90 Z910 90),Z2367,Z3707,(R u90 Z910 90)⟩,⟨(R Z1469 u25 25),(R Z2643 u113 113),Z3914,(R Z1469 u25 25)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 Z1873 37),Z2889,(R Z4038 u91 91)⟩,⟨(R Z597 u92 92),(R Z2218 u105 105),(R u60 Z3276 60),Z4131⟩,⟨(R Z1022 u92 92),Z2415,Z3763,(R Z1022 u92 92)⟩,⟨Z1557,(R u60 Z2664 60),(R Z3941 u22 22),Z1557⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1932 101),(R u60 (R u57 Z3000 57) 60),(R Z4059 u93 93)⟩,⟨(R u71 Z740 71),(R u60 Z2240 60),Z3310,(R u71 Z740 71)⟩,⟨(R u71 Z1174 71),Z2483,Z3833,(R u71 Z1174 71)⟩,⟨(R Z1653 u92 92),(R u37 Z2719 37),Z3960,(R Z1653 u92 92)⟩⟩,⟨⟨(R u71 Z368 71),Z2011,Z3172,Z4083⟩,⟨Z800,Z2329,Z3620,Z800⟩,⟨Z1226,(R (R Z2588 u113 113) u122 122),Z3882,Z1226⟩,⟨Z1750,Z2792,Z3985,Z1750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1824,Z2856,(R Z4007 u22 22)⟩,⟨Z509,(R (R Z2166 u105 105) u122 122),(R (R Z3260 u123 123) u125 125),Z4115⟩,⟨(R (R Z969 u81 81) u91 91),Z2372,Z3716,(R (R Z969 u81 81) u91 91)⟩,⟨Z1504,Z2648,Z3922,Z1504⟩⟩,⟨⟨Z179,(R u101 Z1889 101),Z2907,(R Z4042 u91 91)⟩,⟨Z664,Z2223,(R u60 Z3281 60),Z4142⟩,⟨Z1124,Z2430,Z3780,Z1124⟩,⟨Z1571,Z2676,Z3947,Z1571⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1938 101),(R u57 Z3010 57),Z4067⟩,⟨Z758,Z2251,Z3327,Z758⟩,⟨Z1210,Z2487,Z3854,Z1210⟩,⟨(R Z1658 u92 92),Z2753,Z3965,(R Z1658 u92 92)⟩⟩,⟨⟨Z440,Z2054,(R Z3183 u58 58),Z4088⟩,⟨Z804,Z2340,Z3644,Z804⟩,⟨(R u90 Z1331 90),(R Z2593 u122 122),Z3886,(R u90 Z1331 90)⟩,⟨Z1755,Z2797,Z3989,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1845,Z2867,(R Z4011 u22 22)⟩,⟨(R (R Z545 u73 73) u91 91),Z2170,Z3266,Z4120⟩,⟨Z997,Z2380,Z3722,Z997⟩,⟨(R u90 Z1538 90),Z2653,Z3927,(R u90 Z1538 90)⟩⟩,⟨⟨Z184,(R u101 Z1895 101),Z2911,(R Z4046 u91 91)⟩,⟨Z696,Z2228,Z3293,Z696⟩,⟨(R u7 Z1149 7),Z2458,Z3789,(R u7 Z1149 7)⟩,⟨(R (R Z1600 u91 91) u93 93),Z2683,Z3951,(R (R Z1600 u91 91) u93 93)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u7 Z1962 7) 37),(R (R u60 (R Z3073 u58 58) 60) u188 188),Z4071⟩,⟨Z785,Z2258,Z3385,Z785⟩,⟨Z1217,(R u57 Z2499 57),Z3873,Z1217⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2780,Z3969,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u90 Z478 90),Z2060,(R (R Z3207 u122 122) u125 125),Z4094⟩,⟨(R u90 Z901 90),Z2346,Z3653,(R u90 Z901 90)⟩,⟨(R u28 Z1349 28),Z2615,Z3898,(R u28 Z1349 28)⟩,⟨Z1761,Z2811,Z3993,Z1761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1865,Z2884,(R Z4016 u22 22)⟩,⟨Z587,Z2195,(R u60 Z3271 60),Z4125⟩,⟨(R Z1017 u92 92),Z2409,Z3759,(R Z1017 u92 92)⟩,⟨(R u90 Z1543 90),(R u60 Z2658 60),Z3936,(R u90 Z1543 90)⟩⟩,⟨⟨Z188,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),(R Z4052 u93 93)⟩,⟨(R u7 Z722 7),Z2234,Z3300,(R u7 Z722 7)⟩,⟨(R u71 Z1167 71),Z2465,Z3826,(R u71 Z1167 71)⟩,⟨(R u28 Z1611 28),Z2692,Z3955,(R u28 Z1611 28)⟩⟩,⟨⟨(R u71 Z364 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57),Z4075⟩,⟨Z794,Z2267,Z3572,Z794⟩,⟨Z1222,(R Z2562 u58 58),Z3877,Z1222⟩,⟨Z1723,Z2786,(R Z3980 u22 22),Z1723⟩⟩,⟨⟨(R u90 Z482 90),Z2119,Z3226,Z4103⟩,⟨(R u90 Z905 90),Z2358,Z3665,(R u90 Z905 90)⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2630,(R Z3906 u91 91),(R u60 (R u28 Z1404 28) 60)⟩,⟨Z1773,Z2833,Z3998,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1817,Z2843,(R Z4004 u22 22)⟩,⟨(R Z488 u73 73),(R Z2141 u58 58),Z3236,Z4110⟩,⟨Z917,Z2368,Z3708,Z917⟩,⟨(R Z1470 u25 25),(R (R Z2644 u113 113) u123 123),Z3916,(R Z1470 u25 25)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 Z1879 37),Z2896,(R Z4039 u91 91)⟩,⟨(R Z598 u92 92),(R (R Z2219 u105 105) u123 123),(R u60 Z3277 60),Z4134⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z2418,Z3775,(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨Z1560,(R u60 Z2665 60),(R Z3943 u91 91),Z1560⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1933 101),(R u60 (R u57 Z3001 57) 60),(R Z4061 u93 93)⟩,⟨(R u71 Z748 71),(R u60 Z2242 60),(R Z3311 u124 124),(R u71 Z748 71)⟩,⟨(R u71 Z1175 71),Z2484,Z3835,(R u71 Z1175 71)⟩,⟨(R Z1654 u92 92),(R u101 Z2729 101),(R Z3961 u22 22),(R Z1654 u92 92)⟩⟩,⟨⟨(R u71 Z369 71),Z2034,(R Z3179 u58 58),Z4084⟩,⟨Z801,Z2330,Z3632,Z801⟩,⟨Z1227,(R (R Z2589 u113 113) u122 122),Z3883,Z1227⟩,⟨Z1752,Z2793,Z3986,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1830,Z2858,(R Z4008 u22 22)⟩,⟨Z512,(R (R Z2167 u105 105) u122 122),(R Z3262 u123 123),Z4116⟩,⟨Z970,Z2375,Z3718,Z970⟩,⟨Z1510,(R u60 Z2649 60),Z3923,Z1510⟩⟩,⟨⟨Z181,(R u101 Z1890 101),Z2908,(R Z4043 u91 91)⟩,⟨Z668,Z2224,(R u60 Z3282 60),Z4145⟩,⟨Z1125,Z2434,Z3784,Z1125⟩,⟨Z1572,Z2677,Z3948,Z1572⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1939 101),(R u57 Z3011 57),Z4068⟩,⟨Z762,Z2253,Z3333,Z762⟩,⟨Z1212,(R u57 Z2490 57),Z3861,Z1212⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2758,Z3966,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z447,Z2055,(R Z3184 u58 58),Z4090⟩,⟨Z806,Z2341,Z3645,Z806⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z2594,Z3895,(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z1758,Z2799,Z3990,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1848,Z2871,(R Z4012 u22 22)⟩,⟨Z546,Z2191,Z3267,Z4121⟩,⟨Z1002,Z2382,Z3752,Z1002⟩,⟨(R u90 Z1539 90),(R u60 Z2655 60),Z3928,(R u90 Z1539 90)⟩⟩,⟨⟨Z185,(R u101 Z1898 101),(R u57 Z2919 57),(R Z4048 u91 91)⟩,⟨Z703,(R u60 Z2229 60),Z3294,Z703⟩,⟨(R u71 Z1161 71),Z2460,Z3791,(R u71 Z1161 71)⟩,⟨(R (R Z1605 u91 91) u93 93),Z2685,Z3952,(R (R Z1605 u91 91) u93 93)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57),Z4072⟩,⟨Z787,Z2260,Z3443,Z787⟩,⟨Z1219,Z2541,Z3874,Z1219⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2781,Z3971,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z479,(R u57 Z2067 57),(R (R Z3209 u122 122) u125 125),Z4096⟩,⟨Z902,Z2347,Z3658,Z902⟩,⟨(R Z1367 u25 25),Z2616,Z3900,(R Z1367 u25 25)⟩,⟨Z1762,Z2817,Z3994,Z1762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1868,Z2886,(R (R Z4034 u91 91) u93 93)⟩,⟨(R Z593 u92 92),Z2196,Z3272,Z4128⟩,⟨(R Z1018 u92 92),Z2411,Z3760,(R Z1018 u92 92)⟩,⟨(R u90 Z1544 90),Z2659,Z3938,(R u90 Z1544 90)⟩⟩,⟨⟨Z189,(R u37 Z1906 37),(R u57 Z2924 57),(R Z4053 u93 93)⟩,⟨(R u71 Z733 71),(R u60 Z2235 60),Z3304,(R u71 Z733 71)⟩,⟨(R u71 Z1169 71),Z2476,Z3827,(R u71 Z1169 71)⟩,⟨(R u28 Z1612 28),Z2700,Z3956,(R u28 Z1612 28)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57),Z4077⟩,⟨Z795,(R Z2270 u124 124),Z3589,Z795⟩,⟨Z1223,(R Z2563 u58 58),Z3878,Z1223⟩,⟨Z1726,Z2788,(R Z3982 u91 91),Z1726⟩⟩,⟨⟨(R u90 Z483 90),Z2126,Z3232,Z4104⟩,⟨Z906,Z2361,Z3668,Z906⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2639,(R Z3907 u93 93),(R u60 (R u28 Z1412 28) 60)⟩,⟨Z1788,Z2834,(R (R Z4000 u22 22) u91 91),Z1788⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1818,Z2847,(R Z4005 u22 22)⟩,⟨Z493,(R Z2143 u58 58),(R (R Z3258 u123 123) u125 125),Z4112⟩,⟨Z950,Z2369,Z3710,Z950⟩,⟨(R Z1473 u25 25),(R (R Z2646 u113 113) u123 123),Z3919,(R Z1473 u25 25)⟩⟩,⟨⟨Z141,(R u37 Z1880 37),Z2900,(R Z4040 u91 91)⟩,⟨(R Z621 u5 5),(R (R Z2220 u105 105) u123 123),Z3278,Z4136⟩,⟨Z1117,Z2420,Z3776,Z1117⟩,⟨Z1566,(R u60 Z2667 60),(R Z3944 u93 93),Z1566⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1936 101),(R u60 (R u57 Z3002 57) 60),(R Z4063 u93 93)⟩,⟨(R u71 Z749 71),(R u60 Z2243 60),(R Z3312 u124 124),(R u71 Z749 71)⟩,⟨Z1182,Z2485,Z3837,Z1182⟩,⟨(R Z1655 u92 92),(R u101 Z2736 101),(R Z3963 u91 91),(R Z1655 u92 92)⟩⟩,⟨⟨(R u71 Z370 71),Z2049,(R Z3180 u58 58),Z4086⟩,⟨Z802,Z2335,Z3633,Z802⟩,⟨Z1228,(R (R Z2591 u113 113) u122 122),Z3884,Z1228⟩,⟨Z1753,Z2794,Z3987,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1839,Z2859,(R Z4009 u22 22)⟩,⟨Z526,(R (R Z2168 u105 105) u122 122),Z3264,Z4117⟩,⟨(R u28 Z975 28),Z2377,Z3719,(R u28 Z975 28)⟩,⟨Z1516,Z2650,Z3924,Z1516⟩⟩,⟨⟨Z182,(R u101 Z1891 101),Z2909,(R Z4044 u91 91)⟩,⟨Z671,Z2225,(R u60 Z3283 60),Z4154⟩,⟨Z1126,Z2435,Z3786,Z1126⟩,⟨Z1588,Z2679,Z3949,Z1588⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1940 101),(R u57 Z3012 57),Z4069⟩,⟨Z774,Z2254,Z3382,Z774⟩,⟨Z1213,(R u57 Z2493 57),Z3866,Z1213⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2764,Z3967,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z453,Z2056,(R (R Z3205 u122 122) u125 125),Z4091⟩,⟨Z808,Z2342,Z3649,Z808⟩,⟨(R u28 Z1346 28),Z2597,Z3896,(R u28 Z1346 28)⟩,⟨Z1759,Z2803,Z3991,Z1759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1849,Z2880,(R Z4013 u22 22)⟩,⟨(R u28 Z554 28),Z2193,(R u60 Z3269 60),Z4123⟩,⟨Z1008,Z2388,Z3756,Z1008⟩,⟨Z1541,(R u60 Z2656 60),Z3930,Z1541⟩⟩,⟨⟨Z186,(R u101 Z1899 101),(R u57 Z2920 57),(R Z4049 u91 91)⟩,⟨Z704,(R u60 Z2231 60),Z3298,Z704⟩,⟨(R u71 Z1163 71),Z2461,Z3816,(R u71 Z1163 71)⟩,⟨Z1606,Z2686,Z3953,Z1606⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z4073⟩,⟨Z790,Z2262,Z3469,Z790⟩,⟨Z1220,Z2544,Z3875,Z1220⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2783,Z3974,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u90 Z480 90),(R u57 Z2070 57),(R Z3210 u122 122),Z4100⟩,⟨Z903,Z2348,Z3661,Z903⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2618,(R Z3902 u22 22),(R u60 (R u28 Z1401 28) 60)⟩,⟨Z1763,Z2824,Z3995,Z1763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1869,Z2887,(R Z4035 u91 91)⟩,⟨(R Z595 u92 92),Z2201,Z3274,Z4129⟩,⟨(R Z1020 u92 92),Z2412,Z3761,(R Z1020 u92 92)⟩,⟨(R Z1550 u93 93),(R u60 Z2661 60),Z3939,(R Z1550 u93 93)⟩⟩,⟨⟨Z290,(R u37 Z1908 37),(R u57 Z2926 57),(R Z4054 u93 93)⟩,⟨(R u71 Z736 71),(R u60 Z2237 60),Z3305,(R u71 Z736 71)⟩,⟨(R u71 Z1171 71),Z2477,Z3829,(R u71 Z1171 71)⟩,⟨(R u28 Z1617 28),(R u37 Z2703 37),Z3958,(R u28 Z1617 28)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57),Z4078⟩,⟨Z796,(R Z2275 u124 124),Z3596,Z796⟩,⟨Z1224,(R Z2565 u58 58),Z3880,Z1224⟩,⟨Z1735,Z2790,(R Z3983 u93 93),Z1735⟩⟩,⟨⟨Z484,Z2128,Z3233,Z4105⟩,⟨(R u90 Z907 90),Z2365,Z3670,(R u90 Z907 90)⟩,⟨(R u60 (R u28 Z1413 28) 60),(R (R Z2641 u113 113) u123 123),(R Z3908 u93 93),(R u60 (R u28 Z1413 28) 60)⟩,⟨Z1799,Z2837,(R (R Z4001 u22 22) u93 93),Z1799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480397 ok2480397)
