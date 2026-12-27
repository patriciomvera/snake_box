import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1659156 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 5973401685) (lf 141839281831940) (lf 141839281831940)) (node (lf 10330573015638421454856) (lf 15638241481) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16040468655) (lf 3244303) (lf 16040468655) (lf 16040468655)) (node (lf 125908377215173) (lf 1523770) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1302673) (lf 14564270233) (lf 1302673) (lf 1302673)) (node (lf 2080595991) (lf 16040911023) (lf 2080595991) (lf 2080595991)) (node (lf 169328347856916) (lf 3506487) (lf 169328347856916) (lf 169328347856916)) (lf 114912455614661)) (node (node (lf 14161240211) (lf 14966988961) (lf 14161240211) (lf 14161240211)) (node (lf 8338730055520019054755) (lf 1728691) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9076626847213796245654) (lf 3359063) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14027432081)) (node (node (lf 6641530511650192507012) (lf 1044961022799544484) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15503581351) (lf 206716105719896) (lf 15503581351) (lf 15503581351)) (node (lf 1417373) (lf 3408249) (lf 1417373) (lf 1417373)) (lf 118761551708308))) (node (node (node (lf 4630683653) (lf 5973401625) (lf 4630683653) (lf 4630683653)) (node (lf 6789122479188201341064) (lf 1925347) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318457409680) (lf 3490073) (lf 97318457409680) (lf 97318457409680)) (node (lf 1026932878649892996) (lf 1753174) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 1187857) (lf 122060489244826) (lf 1187857) (lf 1187857)) (node (lf 12819095707) (lf 974931) (lf 12819095707) (lf 12819095707)) (node (lf 12416622741) (lf 3375425) (lf 12416622741) (lf 12416622741)) (lf 8560262138234951729288)) (node (node (lf 46732801155093) (lf 14497218720) (lf 46732801155093) (lf 46732801155093)) (node (lf 15369281699) (lf 974935) (lf 15369281699) (lf 15369281699)) (node (lf 12416622745) (lf 3277149) (lf 12416622745) (lf 12416622745)) (lf 6107603027)) (node (node (lf 47832446984211) (lf 108203214755541699262988326) (lf 47832446984211) (lf 47832446984211)) (node (lf 1044931881714614408) (lf 16510730430) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12819325111) (lf 3187075) (lf 12819325111) (lf 12819325111)) (lf 103367511432038939215151174))) (node (node (node (lf 1122313) (lf 5973286937) (lf 1122313) (lf 1122313)) (node (lf 7969822190145161560200) (lf 1925293) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12282405043) (lf 3391797) (lf 12282405043) (lf 12282405043)) (lf 179227241021511)) (node (node (lf 14026940553) (lf 1826911) (lf 14026940553) (lf 14026940553)) (node (lf 10805829789) (lf 811059) (lf 10805829789) (lf 10805829789)) (node (lf 30239992635415) (lf 3293511) (lf 30239992635415) (lf 30239992635415)) (lf 1925325)) (node (node (lf 117108257235091) (lf 15772475619) (lf 117108257235091) (lf 117108257235091)) (node (lf 1368103) (lf 7986667575) (lf 1368103) (lf 1368103)) (node (lf 11585104751532957909018) (lf 3391845) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 14698602707)) (node (node (lf 100615985504407) (lf 9076870067985174806694) (lf 100615985504407) (lf 100615985504407)) (node (lf 1400875) (lf 3285391) (lf 1400875) (lf 1400875)) (node (lf 12819292319) (lf 126454038577176) (lf 12819292319) (lf 12819292319)) (lf 119311441748167))) (node (node (node (lf 13490069641) (lf 14564384921) (lf 13490069641) (lf 13490069641)) (node (lf 1286173) (lf 128658162942124) (lf 1286173) (lf 1286173)) (node (lf 12282388643) (lf 3522869) (lf 12282388643) (lf 12282388643)) (lf 15436792007)) (node (node (lf 1812127763) (lf 1826975) (lf 1812127763) (lf 1812127763)) (node (lf 10805780625) (lf 2023635) (lf 10805780625) (lf 10805780625)) (node (lf 105015777091763) (lf 3260747) (lf 105015777091763) (lf 105015777091763)) (lf 14027432133)) (node (node (lf 99516071190661) (lf 13134550210374361710628) (lf 99516071190661) (lf 99516071190661)) (node (lf 11745419427) (lf 16577781975) (lf 11745419427) (lf 11745419427)) (node (lf 1532077) (lf 3482023) (lf 1532077) (lf 1532077)) (lf 1744981)) (node (node (lf 963857191877664914) (lf 7047274569) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1450157) (lf 3547567) (lf 1450157) (lf 1450157)) (node (lf 1613893) (lf 1474612) (lf 1613893) (lf 1613893)) (lf 9076770979996205891734)))) (node (node (node (node (lf 1335443) (lf 48934106603545) (lf 1335443) (lf 1335443)) (node (lf 10330573015638421438472) (lf 1925227) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16040583343) (lf 3227927) (lf 16040583343) (lf 16040583343)) (node (lf 117111478853765) (lf 1638472) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 1433745) (lf 6376104027) (lf 1433745) (lf 1433745)) (node (lf 10805829787) (lf 131407344877742) (lf 10805829787) (lf 10805829787)) (node (lf 169328347742228) (lf 3522871) (lf 169328347742228) (lf 169328347742228)) (lf 8560262142083443769540)) (node (node (lf 1220629) (lf 14899937488) (lf 1220629) (lf 1220629)) (node (lf 1351717) (lf 135255098540210) (lf 1351717) (lf 1351717)) (node (lf 9076653868811560468630) (lf 3473751) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027399313)) (node (node (lf 1237015) (lf 1892455) (lf 1237015) (lf 1237015)) (node (lf 15503646887) (lf 8255266875) (lf 15503646887) (lf 15503646887)) (node (lf 102266662387868) (lf 3473785) (lf 102266662387868) (lf 102266662387868)) (lf 117112082825364))) (node (node (node (lf 11074084997) (lf 5973385289) (lf 11074084997) (lf 11074084997)) (node (lf 7969714099905612644488) (lf 16040943843) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 3522841) (lf 3691421747) (lf 3691421747)) (node (lf 1026937276964839556) (lf 1867876) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 3288473609) (lf 51133398294557) (lf 3288473609) (lf 3288473609)) (node (lf 12819095703) (lf 974899) (lf 12819095703) (lf 12819095703)) (node (lf 12148056213) (lf 3440961) (lf 12148056213) (lf 12148056213)) (lf 8560262142083443753096)) (node (node (lf 46732801187861) (lf 6913040483) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056197) (lf 974903) (lf 12148056197) (lf 12148056197)) (node (lf 101717040857240) (lf 3211615) (lf 101717040857240) (lf 101717040857240)) (lf 14430150867)) (node (node (lf 47832447049751) (lf 131407143526599) (lf 47832447049751) (lf 47832447049751)) (node (lf 1044936279761125512) (lf 16510599358) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12819325103) (lf 3219847) (lf 12819325103) (lf 12819325103)) (lf 103367511432038939215151126))) (node (node (node (lf 1188989885118226436) (lf 14564384981) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 120407194837147) (lf 1876173) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170915) (lf 3424565) (lf 12148170915) (lf 12148170915)) (lf 127008023060679)) (node (node (lf 11879587985) (lf 192420910940190) (lf 11879587985) (lf 11879587985)) (node (lf 10805829785) (lf 679987) (lf 10805829785) (lf 10805829785)) (node (lf 11437512784544503578662) (lf 3490121) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1925339)) (node (node (lf 117110136283283) (lf 15504007331) (lf 117110136283283) (lf 117110136283283)) (node (lf 56628540137507) (lf 2023655) (lf 56628540137507) (lf 56628540137507)) (node (lf 12819325083) (lf 3457381) (lf 12819325083) (lf 12819325083)) (lf 14430134419)) (node (node (lf 118209782161559) (lf 1908841) (lf 118209782161559) (lf 118209782161559)) (node (lf 58827831894059) (lf 3416479) (lf 58827831894059) (lf 58827831894059)) (node (lf 860289795624386718) (lf 1245208) (lf 860289795624386718) (lf 860289795624386718)) (lf 9076798002144061571270))) (node (node (node (lf 13490135177) (lf 14564368585) (lf 13490135177) (lf 13490135177)) (node (lf 10805813403) (lf 1957999) (lf 10805813403) (lf 10805813403)) (node (lf 12282388627) (lf 3359031) (lf 12282388627) (lf 12282388627)) (lf 1646665)) (node (node (lf 10134659219) (lf 14967070935) (lf 10134659219) (lf 10134659219)) (node (lf 725166411895472272) (lf 2023603) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015777091735) (lf 3391829) (lf 105015777091735) (lf 105015777091735)) (lf 1712333)) (node (node (lf 117108257235077) (lf 1603338648727093284) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282290339) (lf 16577781943) (lf 12282290339) (lf 12282290339)) (node (lf 1532061) (lf 3359091) (lf 1532061) (lf 1532061)) (lf 12544200349672429731860)) (node (node (lf 963870386419851410) (lf 7047258185) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1417381) (lf 3178761) (lf 1417381) (lf 1417381)) (node (lf 55531042054213) (lf 117659958689846) (lf 55531042054213) (lf 55531042054213)) (lf 9076798002144061472918)))) (node (node (node (node (lf 10872832132) (lf 5973401673) (lf 10872832132) (lf 10872832132)) (node (lf 119307280507029) (lf 7181459499) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450033) (lf 3375385) (lf 1450033) (lf 1450033)) (node (lf 125908377182341) (lf 1736788) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1433759) (lf 6241869851) (lf 1433759) (lf 1433759)) (node (lf 12819112095) (lf 1007735) (lf 12819112095) (lf 12819112095)) (node (lf 12148170901) (lf 3359035) (lf 12148170901) (lf 12148170901)) (lf 7969930299079227113608)) (node (node (lf 29139004497941) (lf 14899937440) (lf 29139004497941) (lf 29139004497941)) (node (lf 55528894341157) (lf 2023543) (lf 55528894341157) (lf 55528894341157)) (node (lf 12416639157) (lf 3490135) (lf 12416639157) (lf 12416639157)) (lf 114912656949392)) (node (node (lf 47830836387863) (lf 57731273252903) (lf 47830836387863) (lf 47830836387863)) (node (lf 828759099600830600) (lf 8255135803) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1564735) (lf 3506553) (lf 1564735) (lf 1564735)) (lf 118761551593620))) (node (node (node (lf 13221568645) (lf 48933972287513) (lf 13221568645) (lf 13221568645)) (node (lf 7969822186296669536392) (lf 16040943787) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 3309863) (lf 3959857203) (lf 3959857203)) (node (lf 1630279) (lf 1884262) (lf 1630279) (lf 1630279))) (node (node (lf 10805715081) (lf 51132995575837) (lf 10805715081) (lf 10805715081)) (node (lf 1318945) (lf 1007699) (lf 1318945) (lf 1318945)) (node (lf 828761849185206420) (lf 3522881) (lf 828761849185206420) (lf 828761849185206420)) (lf 181426532859980)) (node (node (lf 86321931657363) (lf 15504023779) (lf 86321931657363) (lf 86321931657363)) (node (lf 15369412773) (lf 7986798679) (lf 15369412773) (lf 15369412773)) (node (lf 1531963) (lf 3318163) (lf 1531963) (lf 1531963)) (lf 14698586323)) (node (node (lf 10256777044239291965458) (lf 9076870068535266394278) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1044936280432230536) (lf 15973728446) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12819325087) (lf 3416479) (lf 12819325087) (lf 12819325087)) (lf 103367511405016791359471638))) (node (node (node (lf 10268778629) (lf 119311441764505) (lf 10268778629) (lf 10268778629)) (node (lf 837756402579759250) (lf 1876141) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148170899) (lf 3473717) (lf 12148170899) (lf 12148170899)) (lf 14362935495)) (node (node (lf 14027071633) (lf 1827035) (lf 14027071633) (lf 14027071633)) (node (lf 10805813401) (lf 13651140118577370775602) (lf 10805813401) (lf 10805813401)) (node (lf 11437512784544503578646) (lf 3195211) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15705260236)) (node (node (lf 86321931657349) (lf 1603338648727339076) (lf 86321931657349) (lf 86321931657349)) (node (lf 56628540203047) (lf 2023639) (lf 56628540203047) (lf 56628540203047)) (node (lf 855786745484361882) (lf 3359079) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569875)) (node (node (lf 118209782145171) (lf 7047274597) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816082649251) (lf 3449251) (lf 102816082649251) (lf 102816082649251)) (node (lf 516129) (lf 1277980) (lf 516129) (lf 516129)) (lf 8191327264458147414166))) (node (node (node (lf 900803498022609028) (lf 14564368537) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10537361557) (lf 16040943847) (lf 10537361557) (lf 10537361557)) (node (lf 1482805) (lf 3408183) (lf 1482805) (lf 1482805)) (lf 40136939708425)) (node (node (lf 10403094675) (lf 14967070879) (lf 10403094675) (lf 10403094675)) (node (lf 1335331) (lf 1859795) (lf 1335331) (lf 1335331)) (node (lf 9076653869361651925158) (lf 3473749) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1679557)) (node (node (lf 117110136316053) (lf 15638241477) (lf 117110136316053) (lf 117110136316053)) (node (lf 15503515811) (lf 16577650871) (lf 15503515811) (lf 15503515811)) (node (lf 1482925) (lf 3252619) (lf 1482925) (lf 1482925)) (lf 12544182333624451366932)) (node (node (lf 1253401) (lf 15638257893) (lf 1253401) (lf 1253401)) (node (lf 1433647) (lf 3162383) (lf 1433647) (lf 1433647)) (node (lf 55531042021381) (lf 126456051843126) (lf 55531042021381) (lf 55531042021381)) (lf 9076798001593970114710)))) (node (node (node (node (lf 1409359877) (lf 48934106505241) (lf 1409359877) (lf 1409359877)) (node (lf 88520954912905) (lf 1958123) (lf 88520954912905) (lf 88520954912905)) (node (lf 3288719405) (lf 3408153) (lf 3288719405) (lf 3288719405)) (node (lf 954875284611965060) (lf 126458199326806) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 11678236816) (lf 14698569883) (lf 11678236816) (lf 11678236816)) (node (lf 10671579287) (lf 974947) (lf 10671579287) (lf 10671579287)) (node (lf 12416622757) (lf 3522875) (lf 12416622757) (lf 12416622757)) (lf 8560226109437932765320)) (node (node (lf 46731190542357) (lf 14899871904) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056227) (lf 974951) (lf 12148056227) (lf 12148056227)) (node (lf 12416639129) (lf 3539287) (lf 12416639129) (lf 12416639129)) (lf 5839167571)) (node (node (lf 47832447000599) (lf 108203214782563847118798918) (lf 47832447000599) (lf 47832447000599)) (node (lf 1044936280432230564) (lf 16510730462) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 4228341815) (lf 3539321) (lf 4228341815) (lf 4228341815)) (lf 1761367))) (node (node (node (lf 13221666949) (lf 5973385241) (lf 13221666949) (lf 13221666949)) (node (lf 7969822190145161576584) (lf 1925349) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959873587) (lf 3375413) (lf 3959873587) (lf 3959873587)) (lf 56630687899719)) (node (node (lf 11879456905) (lf 1567303803656044572) (lf 11879456905) (lf 11879456905)) (node (lf 2214830105) (lf 811091) (lf 2214830105) (lf 2214830105)) (node (lf 1499191) (lf 3547567) (lf 1499191) (lf 1499191)) (lf 1794253)) (node (node (lf 99516071190675) (lf 15369789603) (lf 99516071190675) (lf 99516071190675)) (node (lf 15369281669) (lf 7986798647) (lf 15369281669) (lf 15369281669)) (node (lf 11585104751532957909034) (lf 3514795) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 14295916691)) (node (node (lf 100615582834835) (lf 9076843046387410583718) (lf 100615582834835) (lf 100615582834835)) (node (lf 1044936280432214152) (lf 3195139) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12819292335) (lf 3383707) (lf 12819292335) (lf 12819292335)) (lf 103367511432038939215052822))) (node (node (node (lf 10268844169) (lf 14564384969) (lf 10268844169) (lf 10268844169)) (node (lf 981871590655615122) (lf 1679533) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550856883) (lf 3506485) (lf 12550856883) (lf 12550856883)) (lf 15436677319)) (node (node (lf 14027202705) (lf 1827031) (lf 14027202705) (lf 14027202705)) (node (lf 10805813393) (lf 2023651) (lf 10805813393) (lf 10805813393)) (node (lf 11437512780695877238806) (lf 3244363) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6241755205)) (node (node (lf 117108525703317) (lf 1603338648727339044) (lf 117108525703317) (lf 117108525703317)) (node (lf 1324114368627269666) (lf 2023607) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1532085) (lf 3457383) (lf 1532085) (lf 1532085)) (lf 981902380739747986)) (node (node (lf 819742003801809042) (lf 57731273498697) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1417261) (lf 3514795) (lf 1417261) (lf 1417261)) (node (lf 175926021586976) (lf 1409068) (lf 175926021586976) (lf 175926021586976)) (lf 9076798002144061571222))) (node (node (node (lf 148437157003280) (lf 119311307448473) (lf 148437157003280) (lf 148437157003280)) (node (lf 10805813397) (lf 16040943791) (lf 10805813397) (lf 10805813397)) (node (lf 169328347856932) (lf 3473719) (lf 169328347856932) (lf 169328347856932)) (lf 99135754527523827993837576)) (node (node (lf 10403111059) (lf 14967054545) (lf 10403111059) (lf 10403111059)) (node (lf 11208532131) (lf 1859763) (lf 11208532131) (lf 11208532131)) (node (lf 9076653869361651925142) (lf 3490133) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14027432137)) (node (node (lf 117110136283269) (lf 15369543845) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282355879) (lf 860249) (lf 12282355879) (lf 12282355879)) (node (lf 1482909) (lf 3375481) (lf 1482909) (lf 1482909)) (lf 118761551708356)) (node (node (lf 10330573015638421454868) (lf 15638257865) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819243183) (lf 3211535) (lf 12819243183) (lf 12819243183)) (node (lf 117111747322053) (lf 1490998) (lf 117111747322053) (lf 117111747322053)) (lf 1777753)))))
set_option maxRecDepth 65536 in
private def p1659156 : Prog := (q (q (q (q (q (q (q (q (w 0xe2c1c7c2750719 0xe4e0c081de8723 0x2c605b80b1004d 0xd841cac36d0621) (w 0xbd617a8312872f 0xc4e010802302e5 0x58a1ccc36d0675 0xbe4196439b82d2)) (q (w 0xe760858120865b 0xbfa1cfc35906a5 0x400f82ef06d6 0xbbe1b7831a8003) (w 0xdbc1aa43298652 0xe86066812c86ab 0xbea17bc2f7067d 0x7c00982fd06d2))) (q (q (w 0xad61ad82b48027 0x78217dc0b9004d 0xc5a028c051039e 0xdb418342fd85ee) (w 0x7ca188c311060f 0xbe418c433f8396 0x29c01f80768633 0x29e17c8322807f)) (q (w 0x4f40a080ab00f1 0xbfc1b583348647 0xc1217fc01f035a 0x3aa18dc31b06de) (w 0xa061408149019a 0x7da1adc39906c1 0x71c0ee41f785aa 0x7821d1c20106d3)))) (q (q (q (w 0xdb41a843a5839a 0xe9e052802686db 0xd6419e43a981fe 0x42c099433d86a6) (w 0x4640a043538596 0xb640fc43ab81b6 0x59c0bb41f98326 0xebe06f8026875b)) (q (w 0x2fe07680bf01dd 0x22a1d8c2bd03c1 0xbaa1d9c21f00ae 0x9a1dac23705aa) (w 0x6b20b5c16b02da 0x71c0f5416d866a 0x7e415e826e866b 0x9fc0ca41f98326))) (q (q (w 0x34c00043b78332 0x4d4099806901aa 0x1a612582568003 0x78a069c1790745) (w 0xdbc1a040d5839a 0xd061cb811e84af 0x61a17dc0b305f5 0x3ac13081bd001a)) (q (w 0xc261a78308801b 0xbc60d682f10671 0x82c19cc27905c1 0x1240ee43b9858e) (w 0xef60bd83688777 0xefe12c82af03b9 0xcea1e0c24b04a9 0xd441df4307860e))))) (q (q (q (q (w 0xcdc0d6433b8676 0x96419e81dc835b 0xd8417082a70552 0x76a12cc33b05e6) (w 0xb240e382e106b6 0xbce1af82e0854f 0x99a19bc34105c1 0xbe4185424b8496)) (q (w 0x19c168813485f3 0xc8e06d83228617 0x76a19dc17b0781 0xca4185433d855a) (w 0xca60b3810f02ee 0x4821a0c0c301c9 0xc440904351821a 0xefe022835b8106))) (q (q (w 0xaa409082fd03b5 0x71c0f642fd8556 0xf0e12b835e8783 0xf160b78171004d) (w 0xeba037c06f0111 0x1c609f813d00e2 0xdee16482cb06f5 0x7ea1d7c0d10265)) (q (w 0xba20fac1f50572 0x9ec17041fb853a 0x22600a8088878f 0xad21e4c01b0121) (w 0xcc1d442b586de 0xc961b783248067 0x96a193c32f064d 0xa02197c363073e)))) (q (q (q (w 0x9d403442818036 0x9d60e6822880d3 0xa9a0fcc2d903f1 0x51c03842a78402) (w 0x6166800080e3 0xd5a00fc301003d 0xd3c19942d986b2 0xcce1a783448603)) (q (w 0xc0a0b6c36b02d9 0xd34198430386ba 0xd1608581348663 0x5520f1c1bd03c5) (w 0xc721a6c11702d2 0x42c1a28121072a 0x9840de8186863b 0x4860248120830f))) (q (q (w 0xd3e173810305d5 0xa8a182c2570609 0x1241a84357850e 0x72411181da86b3) (w 0xbc41a4822e8393 0x76c0db81dc8447 0x4fa117c223036f 0xb2419a413f80c6)) (q (w 0xcd614981b485e3 0xb0a1a4c2970369 0x85c122435d83a2 0x80c1b44363846e) (w 0x626007818886d3 0x9ba18fc2d9063d 0xc1403f436b849a 0xc1c03f41eb83d6)))))) (q (q (q (q (q (w 0xc1e024831c860b 0x77a133c2af04cd 0x71c0f4436f8396 0xf2e02b81e48753) (w 0xbaa1e6c2b303d9 0x7d40e980770156 0x9a203bc23703e6 0x29c16c81370562)) (q (w 0x2ae16783470686 0xabc09b831f04d1 0x63c05581ed0566 0x2ae1678067040e) (w 0x47a09bc34b0465 0x24c11441f38216 0x8ce0bd83a28127 0xace0a082c103ed))) (q (q (w 0x952167c0e301d1 0x8a20eec1dd055e 0xd7201ec1d5007a 0x324002425585aa) (w 0xbc07540c9819e 0x464002402f81ce 0xb6611a82ea855f 0x7a18fc21303c1)) (q (w 0x79200fc1ad01e6 0x1202bc057043e 0x4a079c1e100a6 0x33c077401382fa) (w 0x506071814081df 0x3b20bec1190645 0x4f2005c0e70016 0x12073c0df02de)))) (q (q (q (w 0x4b2063c0c70196 0x4f60e780c70582 0x7f20d6c16905d1 0x5f203ac1d300ea) (w 0x7407540038006 0x9f41b5401d805e 0x7b2017c0e305b6 0x5f612b835504ce)) (q (w 0x65e0cb81c30485 0x23a0dcc1b90389 0x7b6010801700f6 0x4b20fec1670639) (w 0xcd2065c0590196 0xa441a44267851e 0x1d616e80748523 0xbc216ec29106ed))) (q (q (w 0xb5c07342f18402 0x9de13b833a81cf 0xc7a0bec2cd02f9 0xc6c09a431f8396) (w 0x5ec10581dc8637 0xc46188807e83bb 0xb8203bc2d500ed 0x82e105817b065e)) (q (w 0xc1a0f4c18f03d1 0x18c044430780ce 0xcbe05783be8647 0xc6018803701d9) (w 0x77c0f081bd0311 0x77c00781e08313 0xcbe155832e801f 0x8dc1da81970789))))) (q (q (q (q (w 0xcd608b82c2832f 0x18219dc18303c9 0x3c122803b013e 0x72c109831f03ee) (w 0x93c1614061846e 0x1de0c980768687 0xb0a0c9c11b055d 0x45c0a141d383a6)) (q (w 0x9ec1c142af82d2 0x2c0c943478716 0xb241c3400b81c6 0x6ec1234349858e) (w 0xd2e0b080b10532 0xd7616483b50711 0x1f408e80610711 0xb241c440618592))) (q (q (w 0x1b4181801e86d7 0x53c0a880a10072 0xe0403f81770056 0xdd4057832f0456) (w 0xbf416482a502c2 0xbd4195830f064a 0xbdc15481b70612 0x83c1558121062e)) (q (w 0x64c0e9401f8092 0x93413080cf0192 0x7c1cd834b04fa 0x5a40b2812f023a) (w 0x8dc173829d02de 0xbdc1dd8179058a 0x83c1558121062e 0x1841b583850552)))) (q (q (q (w 0xedc136401f86ba 0xb2c1bf403984e2 0xb1c1c6401f803e 0x85c03b401f803e) (w 0xa6c11882ec80c3 0xf14038406d82ca 0x8dc0cb81f480e3 0xe203bc0730432)) (q (w 0x8ec17340398542 0x32609c82548143 0xaca067c01f06e5 0x33c03981470432) (w 0xb14071836b046e 0xdf2039c2cb06fe 0xdc41a482cb00ee 0x7e03982c7003e))) (q (q (w 0x14e029805f0009 0x75a02fc3310619 0x3c40604073844e 0x306062812280ef) (w 0x4b2067c01b0115 0x12078c115009e 0x51409f411581ba 0x4fe117833c8247)) (q (w 0x64e0e3820103b5 0x65e12980cb0009 0x4820c5c1bd0315 0xc141de41218216) (w 0x74e10680af008e 0x1fa09fc2ad027d 0x3920ebc0af008e 0xb4c0fd41db802e))))))) (q (q (q (q (q (q (w 0x83616b82ae83f7 0xd12050c2d50141 0xb5c19a4227803e 0x32e0a480ca845f) (w 0xc1a0fec01f03f9 0x7c19b423b85a2 0x9c600f831c84a7 0x82a038c2d700e1)) (q (w 0x5240cb420b84f6 0xa86025839c832f 0x75a020c04100e5 0xb6c0a040738636) (w 0x38c0a14141828a 0x16c19d414385b6 0x3e00780f280b7 0x9c2079c3cd0615))) (q (q (w 0x95c07942a5808a 0x6d2079c06705de 0x4a0efc1df02fe 0xc42009c02b04ee) (w 0x484101802b80ce 0x45c0a141218092 0xe240b283b4822f 0xaa60ab838084ef)) (q (w 0x48a155c37f02ce 0x48e16b811102ca 0x5d40f5804706e9 0x71c17582310246) (w 0x59416b82c90406 0x9dc1bc82ab02be 0x69c11f81a88247 0xd34020822e834f)))) (q (q (q (w 0x37c151828b051a 0x79c0ec8117041a 0x9cc0d383828083 0xb840c6819d02f2) (w 0xd8400883a906d2 0xe541ad825705ee 0xd64086830f062e 0x7ac03180410702)) (q (w 0xb5c17582e90462 0x7c0b2812106fe 0x80c0e381230092 0x772020c17504ee) (w 0x57c1ba40df84f6 0x486061820a822f 0x3ca091c0a502e5 0x99c1c540f385a2))) (q (q (w 0x6760dd81c482eb 0x91a08bc11706f1 0x8dc1b18313033a 0x40c0b9419d876a) (w 0x674052817385ce 0x67616a83b5046e 0x69e1bf823b0711 0x1041ba815b033a)) (q (w 0xd641c041d9822e 0xdc09c800a83bb 0x934123827304aa 0xf14058820f05c2) (w 0xed40b782670546 0xb5c11b82e7050e 0x5bc17382870696 0x2e16b83b5046e))))) (q (q (q (q (w 0x2c617182e5027d 0x54414282250445 0x6dc05882b5029e 0x4341078193038e) (w 0x7c00583810712 0xd84192815b0092 0xc3c18b839505ee 0x76408b804103ba)) (q (w 0x8a2005c37502b6 0x94a024c1d102a6 0xd1c1bb8379018a 0xa4c14b81570716) (w 0x55c08583788163 0x18402481b50162 0xb9c08182870546 0xdfc1da823705aa))) (q (q (w 0x126107807d033a 0xda408380650025 0xdb40bb81d70106 0xd8419682f90732) (w 0xaa2009c2e106ce 0xde40338073021e 0xdec1bf81a70712 0x2c020820f0092)) (q (w 0x18608381768093 0xb5c11b835705cd 0xd02039c3b502de 0x5ec12c80e3028a) (w 0xcc0168383068e 0x90c123839b042e 0xa4c14b81c10716 0xed41e28237041e)))) (q (q (q (w 0x1d413582548107 0x74411480950236 0x1cc14e8083036a 0xed4173817102d2) (w 0x2c0238099046e 0x4c1bb407385ae 0xa4c14b838b0722 0x2c02380af0082)) (q (w 0x4e1c682c9041e 0xa417f832d00c1 0xf14115822d06ce 0xe3c17482a705c2) (w 0x194141828706ee 0x7ac0da829102ea 0x2bc0208231046a 0x71c10782d7008e))) (q (q (w 0x5bc1ab40418592 0xb5c02082eb05ce 0x1cc1c4800b0026 0x83408881628027) (w 0x502020c0e30286 0x106020839b0222 0x4ec019802d01d9 0xbac123827f078a)) (q (w 0x7ac0e982310706 0x6ec071804100c6 0x26414982970716 0xb5c0058047015e) (w 0xe2416481c7041e 0xb6024801300e6 0xce16c81fb0369 0x7ac14880630081)))))) (q (q (q (q (q (w 0x1861648231046a 0xb0c0ea80790081 0xa641cd824d0222 0xb5c005809900fa) (w 0xb3a020c1b502e2 0x441b082e104e6 0xd64086835b072a 0x57407d80f906f2)) (q (w 0x18417382870082 0x83c02380af0132 0xe2416481c70016 0xcc0b4838100e6) (w 0x12416b8013005a 0xe641b680de8017 0x4e13d82e106c2 0xe72016c23d0125))) (q (q (w 0xbbc1d7402b8056 0x10606281f28067 0x2aa023c0450739 0x59c185404981a2) (w 0x9e41344061821e 0x782032c2c9031e 0xe2039c13d0436 0x814170403981c2)) (q (w 0x1e6109836e80eb 0xe82041c211078d 0x47a049c111028a 0x1da04cc10d018a) (w 0x29c099814f01a2 0x7ba03bc10f064e 0x95c079817d00da 0x7c40ca406d80ce)))) (q (q (q (w 0x2ae03381fc814f 0x252058c39706a1 0x45413640df8166 0xa92070c2730722) (w 0x9fc07540ed80ce 0x5fc02b40eb8036 0x9e40c7806c80af 0x76c038406d858e)) (q (w 0x36e0a3811901b6 0x1ba079c17904b5 0xadc175406f809e 0x72c10a81e081f3) (w 0x5600a80ee81f7 0x35a015c2090055 0x67a02fc19100be 0x98c0cc40098012))) (q (q (w 0x3be126838c81af 0xe42083c2510719 0x9bc1c6411584c6 0x46e136838c822f) (w 0xe3209cc2630545 0xb4c1c6413b84fa 0x38e071838c827f 0xe320a0c29d0719)) (q (w 0x7e41c640dd81ba 0x51e0fd838c8287 0xe32017c02f0719 0x98c1ab414f832e) (w 0x3ae075838c82a3 0xce201cc0390719 0xb5c0d6416f840a 0x4440a2812c82e3))))) (q (q (q (q (w 0x5ee09f82ea82ef 0x5ba0bec20503d1 0x16a0bec17d0786 0xb340b7405b843e) (w 0x5fe10d81de82df 0x1b20bec2cd02f9 0xd7c0b7406d840e 0x91401a82428323)) (q (w 0x64e06680f0806b 0x1de170807706cd 0x196158813100c9 0x19400080070011) (w 0xbbc0c783c100d6 0xc041af835504ae 0xb1c10082e106ca 0x1e0e683928003))) (q (q (w 0x33409d82810019 0x5240c9400981de 0x1960af8378801b 0xf22066c21f0725) (w 0x87402841318442 0x5d402082dc82bf 0x57c06f82448083 0x8d413a8373043a)) (q (w 0x5641c082dd00c2 0x9a06fc37702c2 0x454059813f069e 0x8d414a8245006a) (w 0xb841bb82dd02bf 0x88400583730596 0xb841b98295068e 0x37c1c282010016)))) (q (q (q (w 0xc3c17783770596 0x50a06fc39506c2 0x9cc08a8347042e 0xd41d382448287) (w 0xa540a182e103fe 0xd4c03180d1046e 0xb9c0b28103044e 0xb2c16a8237076a)) (q (w 0xd8418782ef06ee 0x37e06f8389072a 0x50e1b9800b0709 0x5d60e781830009) (w 0x11c0c7c16106e9 0x10402183a4808f 0x8740ac838106a2 0x4fc0b9817a8327))) (q (q (w 0xe14150818e82e7 0xddc02383730326 0x9e4024404781be 0xdcc0a5801d0712) (w 0x87410981730706 0xb412e81850302 0x8d40e680d5074a 0xa4c14781b502c6)) (q (w 0x11c07b811d025e 0x5cc13c8000803b 0x7141c480290042 0x91411082190706) (w 0x1041498235048e 0xa841b98375016a 0x30c00e83850016 0x534085812f023e)))))))) (q (q (q (q (q (q (q (w 0xc641ce804302ce 0x9140ff82e106ce 0xb2c0a68163016a 0x8d402380f7023a) (w 0xe240b583b48003 0xb840ff8201006a 0xdd4150839506c2 0xb2c000838102b6)) (q (w 0x611a800b06e6 0x3e41c480d304c1 0xee408b401d876a 0xaf415c80a70706) (w 0xd411480d10442 0x5940b581530266 0xbbc17b8361003a 0x12c1878317072a))) (q (q (w 0xb2c0ad83750542 0x8d400583730216 0xbb200ec00104e6 0x8d40d9817b0272) (w 0xc3c01981168043 0xaf415c827304f2 0x8a408580010542 0x5940b4815306fe)) (q (w 0x8641c181950042 0x7c01180350442 0xdcc0ad8375046a 0x8840d440298016) (w 0x9e412f83830036 0xdfc000801d04e6 0xbac1da82d701ae 0xdcc014816b02f6)))) (q (q (q (w 0x90a000c2350016 0x7610e80cd038a 0xdcc02280af0055 0xe24011837f003a) (w 0xbac1da802105ae 0xe140e6827502a6 0x6bc0ad83750002 0x6040dc4001846a)) (q (w 0x27404d80d5048e 0x71200ec23504ea 0x2d412382450442 0x741c2800b06e6) (w 0xc200ec235035e 0xbc07181950192 0xb9c0a880ef0276 0x91c18981c305ae))) (q (q (w 0x7401180b70042 0x8d414a800102c6 0xf2a000c267023a 0x8241c2837301e6) (w 0xa7c013401d8402 0x91401a82e7014a 0xdfa010c2d5046e 0x2d41e283730616)) (q (w 0x17a011c165016e 0xea405e825304ca 0x1541c280050402 0x6c04583b3009a) (w 0x9c4099837300c6 0xdfc0cd80fd0156 0x7c1e281c5004e 0x1d2014c165021a))))) (q (q (q (q (w 0xa40e18383068e 0x91412482310472 0x7c01083890046 0x8608681b10002) (w 0x8e110821b0285 0x40ff8253068e 0x45400e82e08053 0x841da81470712)) (q (w 0x56c1c0810d0052 0x95c17780c5003e 0xd8418a839f061e 0xe2c1bb80c1072a) (w 0x1a40a3401d8002 0x70c12440218716 0x8141b983830172 0x92a015c37f01da))) (q (q (w 0x7d414d8141031a 0xe2416a823705ce 0xb600f82df0056 0x41c09f81410235) (w 0xb41298273022a 0x4cc014806301a2 0x5ac1bf810b04e2 0x58c01081650736)) (q (w 0xd541cf801d06ea 0x304187831505de 0x7c08e8377018a 0x6cc14880010716) (w 0xdcc05c8248803b 0xe240da82090382 0x7fc01a8237046a 0x5ac07a81548043)))) (q (q (q (w 0xa4404b82c102c6 0x16c02b817f000a 0xe141b9838300a2 0x6d41008209040a) (w 0x8dc11a80270712 0xb601081ff0472 0xed40508103004d 0x8041b983890166)) (q (w 0x56404a40278016 0xa6401e809f0146 0xe14017c3a504ea 0x90c0dd81b5004e) (w 0x7fc010802d048a 0x9e0d7802e8043 0x57c1c080b105c1 0x74010801f02b2))) (q (q (w 0xdcc14c811d0002 0x6bc01383850016 0x9e00e82450002 0xf140b581030245) (w 0xbe17382eb005b 0x90c01381bb0369 0x6fc0d14027803a 0x6341c1817904e6)) (q (w 0xea411983a305c2 0xe5412b82f706c2 0xc600f830f062e 0x3041c0815906ed) (w 0x27c05d403386a2 0x794124801b0032 0xe140de81bb0356 0x8d41c481b50062)))))) (q (q (q (q (q (w 0x9c1188239046e 0xd84170834704e6 0x7c1c58033072a 0x408e801d0042) (w 0xd8417083470046 0x740108033072a 0x41c5801f023a 0x31408680288033)) (q (w 0x5840ad83770702 0xdca00ec0010716 0x12c0228385043a 0x7600c801d06ea) (w 0x94c12481c3068d 0x5ac08580b90056 0x5c4174837f02ca 0x3140b181b5050e))) (q (q (w 0xb7414881bd0572 0x3ec0f281e10712 0x1141c28373074a 0xe2c08e83750096) (w 0x7400c80430002 0x5040c180e0803f 0x96c03481b5068e 0x5e40de82b9039e)) (q (w 0xe940f283b103c2 0x33c1a340218716 0x804178825300c6 0x91411882370712) (w 0xe140058373016a 0xc5412b839f0042 0x3140868099061e 0x5840ad83770702)))) (q (q (q (w 0x64021801d003e 0x912000c0010716 0xed41738035005a 0x23a00cc2d50432) (w 0x4da00ec01b0442 0x7e0db81c902da 0x792010c235048d 0x3e10d800f02ea)) (q (w 0x4b402e800300a5 0xae40888145018e 0xd0a011c1cb039e 0x86c00340278232) (w 0xcfc0d08242800f 0xa61b782d5046e 0x64200cc2370031 0xec048402b80da))) (q (q (w 0x444073402d811e 0xce00080648063 0x8c049802700a5 0x14c03c8002804f) (w 0x9c14c81e3037a 0xb5c01182c30512 0x1f400083790222 0x8e10981f68007)) (q (w 0xac0bd80a902e5 0xe0c01f80230712 0x8d40038275039a 0x1e1bf807d04ce) (w 0x20c02180730705 0xbbc184835f00fe 0x82403080670642 0xdd4057800106f2))))) (q (q (q (q (w 0x622011c2cb0066 0xe2410981cb0052 0xdfc003838b0046 0x782001c3810006) (w 0xde410e805d027a 0x57400140238002 0x41bc802306e6 0x6600c83888007)) (q (w 0x2fc177827305e5 0x1409a80250212 0x164031807b03da 0xde4098801d005a) (w 0x88400d837f0002 0x8c408a8172803b 0xccc1af82f105c2 0x4d4006832105de))) (q (q (w 0x41bc806300f6 0xb240f3800b06e6 0xdfc0b3810f0402 0x90417640238702) (w 0x40407f818b034a 0x3ac072828101ae 0x13c095800501b2 0x2cc011808d00b2)) (q (w 0x6c110801d05f6 0x79c000837902ba 0x43c0b382010592 0x2c1b9801906fe) (w 0x6e1c08003070a 0x4fc01c82bf029d 0x4b404380e4803b 0xeb415d80d1020a)))) (q (q (q (w 0xbbc196802f0266 0x5f41af83670462 0xde4063801d02de 0x43c16481e70002) (w 0xe2a00ec0ad02ce 0x3600680f10242 0xe0417d80b9003a 0x71c164800106f2)) (q (w 0xdfc00583730032 0x360068382803b 0x44c09a83230009 0x10c1af812d05de) (w 0xe2c1a3801305c2 0x4e00680c70706 0x44c09280890009 0x7c17180768047))) (q (q (w 0x4b40028043049e 0x5f413c80230196 0x18c03580d10012 0xbbc1cc81350266) (w 0x2c1b9835f06c2 0xe140e382010592 0xde40638167021e 0xdc0e240098002)) (q (w 0x99c0c38021002a 0xee409d80ef0526 0x3406380130012 0x59c00d8383003a) (w 0x41bc837f021e 0xe0400c82010592 0xc1c2800b06e6 0x21401b82488013))))))) (q (q (q (w 0x140bb80db0756 0x1c406582d7018e 0x1bc01882fb0222 0xc403882fb002e) (w 0x2c1b980090222 0x41bc8003070a 0x3a406e800e8007 0x441398347022a)) (q (w 0xc241af808105c2 0x1c19082ef020a 0x82403080670652 0xb2c1c2831f0712) (w 0xdcc1bf800b015e 0x5240a28129024e 0xcc1ba83810006 0xde2001c00106f2))) (w 0x1800102ae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1659156 : (runProg 5 (evenMask 217) (s1659156,get4 s1659156 0) p1659156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h84 h96 h110 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u63 := (R u64 (R u60 (R u32 Z3271 32) 60) 64)
  have u62 := (R u64 (R u60 (R u32 Z3277 32) 60) 64)
  have u48 := (R u64 (R u60 (R u32 Z3283 32) 60) 64)
  have u112 := (R (R (R Z4149 u48 48) u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have u127 := (R (R (R Z4164 u56 56) u63 63) u120 120)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u30 := (R u94 Z1500 94)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s1659156 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u60 Z2226 60),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z571 u28 28),(R u84 Z2689 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u71 Z1165 71),Z3385,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1752,(R (R Z4061 u56 56) u120 120),Z1752,Z1752⟩⟩,⟨⟨(R u71 Z320 71),(R u112 Z2267 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z716 7),(R u127 Z2850 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3578,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z1845⟩,⟨⟨(R u65 Z431 65),(R u112 Z2470 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z859,(R u121 Z2944 121),Z859,Z859⟩,⟨Z1391,Z3716,Z1391,Z1391⟩,(R u112 Z2052 112)⟩,⟨⟨Z487,(R Z2591 u122 122),Z487,Z487⟩,⟨(R u84 Z950 84),(R u60 (R (R Z3076 u28 28) u58 58) 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3859,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2166 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z2233 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z593,(R u118 (R u101 Z2732 101) 118),Z593,Z593⟩,⟨(R (R Z1232 u96 96) u120 120),Z3437,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z1761 u97 97),(R (R Z4143 u56 56) u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨Z334,(R (R Z2325 u110 110) u125 125),Z334,Z334⟩,⟨(R u71 Z745 71),(R u57 Z2921 57),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u94 Z1326 94),Z3614,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z1868⟩,⟨⟨Z456,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z456,Z456⟩,⟨(R u84 Z894 84),(R u60 (R u57 Z3002 57) 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u84 Z1434 84),Z3746,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z2070 57)⟩,⟨⟨Z509,Z2618,Z509,Z509⟩,⟨(R u84 Z1019 84),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u127 Z1592 127),Z3866,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2191⟩⟩,⟨⟨⟨Z141,(R u60 Z2243 60),Z141,Z141⟩,⟨Z598,(R u126 (R u118 Z2788 118) 126),Z598,Z598⟩,⟨(R u121 Z1265 121),Z3564,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z1788 u3 3) u33 33) u39 39)⟩,⟨⟨(R u71 Z367 71),Z2382,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u112 Z788 112),(R u57 Z2927 57),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1355,Z3649,Z1355,Z1355⟩,(R u101 Z1892 101)⟩,⟨⟨Z470,(R u121 Z2525 121),Z470,Z470⟩,⟨Z917,(R u57 Z3015 57),Z917,Z917⟩,⟨(R Z1470 u30 30),Z3776,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2102 121)⟩,⟨⟨Z525,Z2646,Z525,Z525⟩,⟨Z1023,Z3324,Z1023,Z1023⟩,⟨(R u127 Z1598 127),Z3955,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2198⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u112 Z2256 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z652,(R (R u118 Z2802 118) u120 120),Z652,Z652⟩,⟨(R u121 Z1276 121),Z3570,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨⟨(R u1 Z398 1),(R u127 (R u112 Z2418 112) 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u112 Z802 112),(R u121 Z2937 121),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1368,Z3666,Z1368,Z1368⟩,(R u101 Z1932 101)⟩,⟨⟨Z480,(R Z2565 u58 58),Z480,Z480⟩,⟨(R u84 Z944 84),(R u121 Z3039 121),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3830,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2117⟩,⟨⟨(R Z541 u67 67),(R u60 Z2655 60),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u118 (R u94 Z1117 94) 118),Z3339,(R u118 (R u94 Z1117 94) 118),(R u118 (R u94 Z1117 94) 118)⟩,⟨Z1712,(R (R Z4030 u56 56) u120 120),Z1712,Z1712⟩,Z2220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z572 u28 28),Z2700,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u71 Z1175 71),Z3425,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1753,(R (R Z4110 u56 56) u120 120),Z1753,Z1753⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z2278 37),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z733 71),(R (R Z2855 u103 103) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3579,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z1865⟩,⟨⟨Z440,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z440,Z440⟩,⟨Z864,(R (R (R u121 Z2945 121) u122 122) u125 125),Z864,Z864⟩,⟨Z1393,Z3721,Z1393,Z1393⟩,(R u112 Z2055 112)⟩,⟨⟨Z493,Z2594,Z493,Z493⟩,⟨(R u84 Z952 84),(R u57 Z3123 57),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u94 Z1547 94) u96 96),Z3862,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R Z2168 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z2237 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z594,(R u101 Z2738 101),Z594,Z594⟩,⟨(R u57 Z1239 57),Z3439,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1763 u97 97),(R (R Z4154 u56 56) u120 120),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u7 Z340 7),Z2336,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z748 71),(R u57 Z2922 57),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u94 Z1331 94),Z3616,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z1870⟩,⟨⟨Z459,(R u57 Z2490 57),Z459,Z459⟩,⟨(R u84 Z904 84),(R u60 (R u57 Z3003 57) 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1443 u96 96) u124 124),Z3752,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u121 Z2093 121)⟩,⟨⟨Z512,Z2632,Z512,Z512⟩,⟨(R u84 Z1020 84),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u127 Z1594 127),Z3868,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2193⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R u112 Z2250 112),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z629,(R u126 (R u118 Z2796 118) 126),Z629,Z629⟩,⟨(R u121 Z1270 121),Z3566,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z1799⟩,⟨⟨(R u71 Z368 71),(R (R (R Z2406 u39 39) u48 48) u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u112 Z791 112),(R u57 Z2928 57),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1363 u28 28),Z3658,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u101 Z1901 101)⟩,⟨⟨Z476,(R u121 Z2529 121),Z476,Z476⟩,⟨Z932,(R u127 (R u121 Z3036 121) 127),Z932,Z932⟩,⟨(R u94 Z1476 94),Z3780,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2106 121)⟩,⟨⟨Z529,Z2647,Z529,Z529⟩,⟨Z1038,Z3331,Z1038,Z1038⟩,⟨(R Z1600 u96 96),(R (R Z3956 u56 56) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2217⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u112 Z2260 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u94 Z681 94),Z2806,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u121 Z1277 121),Z3572,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z1818⟩,⟨⟨(R u65 Z415 65),(R u127 Z2420 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z805 u96 96),(R u121 Z2938 121),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1373,Z3708,Z1373,Z1373⟩,(R u118 (R u101 Z1934 101) 118)⟩,⟨⟨Z481,(R (R Z2567 u54 54) u58 58),Z481,Z481⟩,⟨(R u84 Z945 84),(R u121 Z3040 121),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3833,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R Z2140 u58 58)⟩,⟨⟨(R Z545 u67 67),(R u60 Z2661 60),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u118 (R u94 Z1120 94) 118),Z3351,(R u118 (R u94 Z1120 94) 118),(R u118 (R u94 Z1120 94) 118)⟩,⟨Z1726,Z4042,Z1726,Z1726⟩,Z2221⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u60 Z2231 60),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z576,(R u37 Z2719 37),Z576,Z576⟩,⟨Z1182,Z3432,Z1182,Z1182⟩,⟨Z1758,(R (R Z4136 u56 56) u120 120),Z1758,Z1758⟩⟩,⟨⟨(R u71 Z330 71),(R u37 Z2285 37),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z739 71),(R u57 Z2919 57),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1320 94),Z3589,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z1866⟩,⟨⟨Z452,(R (R u112 (R Z2484 u110 110) 112) u128 128),Z452,Z452⟩,⟨Z882,Z2999,Z882,Z882⟩,⟨(R u84 Z1422 84),Z3722,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2060 u103 103) u120 120)⟩,⟨⟨Z500,Z2604,Z500,Z500⟩,⟨(R u84 Z1017 84),(R u57 Z3124 57),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1553,Z3863,Z1553,Z1553⟩,(R (R Z2169 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2238,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z596,(R u101 Z2742 101),Z596,Z596⟩,⟨(R u57 Z1242 57),Z3505,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1765,(R (R Z4158 u56 56) u120 120),Z1765,Z1765⟩⟩,⟨⟨(R u71 Z365 71),Z2347,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z758,(R u57 Z2924 57),Z758,Z758⟩,⟨(R Z1338 u122 122),Z3619,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨⟨Z467,(R u121 Z2516 121),Z467,Z467⟩,⟨(R u84 Z905 84),(R u57 Z3013 57),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1447,Z3756,Z1447,Z1447⟩,(R u121 Z2096 121)⟩,⟨⟨(R Z519 u3 3),Z2642,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u84 Z1021 84),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u127 Z1595 127),Z3875,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2194⟩⟩,⟨⟨⟨(R u84 Z181 84),Z2253,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z646 u69 69),(R u126 (R u118 Z2797 118) 126),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u121 Z1271 121),Z3568,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨⟨(R u71 Z369 71),(R u127 (R u112 Z2411 112) 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u112 Z797 112),(R (R u57 Z2929 57) u58 58),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R Z1364 u28 28),Z3663,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨Z477,(R (R Z2562 u54 54) u58 58),Z477,Z477⟩,⟨Z935,(R u127 (R u121 Z3037 121) 127),Z935,Z935⟩,⟨(R Z1499 u125 125),Z3784,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2109 121)⟩,⟨⟨Z535,(R u60 Z2649 60),Z535,Z535⟩,⟨Z1060,Z3333,Z1060,Z1060⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z3976 u56 56) u120 120),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,Z2218⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u112 Z2262 112),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u94 Z684 94),(R u127 Z2843 127),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1288,Z3574,Z1288,Z1288⟩,Z1822⟩,⟨⟨(R u65 Z418 65),(R u127 Z2424 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z811,(R u121 Z2942 121),Z811,Z811⟩,⟨Z1389,Z3712,Z1389,Z1389⟩,(R u118 (R u101 Z1937 101) 118)⟩,⟨⟨Z482,(R u118 Z2579 118),Z482,Z482⟩,⟨(R u84 Z947 84),(R u121 Z3041 121),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3854,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R Z2141 u58 58)⟩,⟨⟨Z546,(R u84 Z2677 84),Z546,Z546⟩,⟨Z1129,Z3382,Z1129,Z1129⟩,⟨Z1732,Z4045,Z1732,Z1732⟩,Z2222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z583,(R u118 (R u101 Z2729 101) 118),Z583,Z583⟩,⟨(R u32 Z1184 32),Z3433,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1760 u97 97),Z4142,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z2320 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z742 71),(R u57 Z2920 57),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u94 Z1325 94),Z3596,(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z1867⟩,⟨⟨Z453,(R (R u112 (R Z2485 u110 110) 112) u128 128),Z453,Z453⟩,⟨(R u84 Z892 84),(R u60 (R u57 Z3001 57) 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u84 Z1428 84),Z3724,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z2067 57)⟩,⟨⟨Z503,Z2615,Z503,Z503⟩,⟨(R u84 Z1018 84),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u32 Z1554 32),Z3864,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2170⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z2239 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z597,(R u126 (R u118 Z2784 118) 126),Z597,Z597⟩,⟨(R u57 Z1248 57),Z3563,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z1773⟩,⟨⟨(R u71 Z366 71),(R (R Z2353 u48 48) u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z770 32),(R u57 Z2926 57),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1341,Z3620,Z1341,Z1341⟩,(R u101 Z1891 101)⟩,⟨⟨Z469,(R u121 Z2523 121),Z469,Z469⟩,⟨(R u84 Z906 84),(R u57 Z3014 57),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1469 u30 30),Z3763,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2100 121)⟩,⟨⟨Z522,Z2644,Z522,Z522⟩,⟨(R u84 Z1022 84),Z3319,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u127 Z1597 127),Z3881,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2195⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u112 Z2254 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z647 u69 69),(R u126 (R u118 Z2799 118) 126),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u121 Z1274 121),Z3569,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨⟨(R u71 Z370 71),(R u127 (R u112 Z2414 112) 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u112 Z799 112),(R u121 Z2936 121),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1365 u28 28),Z3665,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u37 Z1910 37)⟩,⟨⟨Z479,(R (R Z2563 u54 54) u58 58),Z479,Z479⟩,⟨(R (R Z940 u3 3) u20 20),(R u127 (R u121 Z3038 121) 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3789,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R Z2112 u97 97)⟩,⟨⟨(R Z540 u67 67),Z2650,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1076,Z3337,Z1076,Z1076⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),(R (R Z4013 u56 56) u120 120),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩,Z2219⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2264,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u94 Z690 94),(R u127 Z2847 127),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3577,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z1842⟩,⟨⟨(R u65 Z424 65),(R u112 Z2466 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z840 65),(R u121 Z2943 121),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1390,Z3713,Z1390,Z1390⟩,(R u112 Z2048 112)⟩,⟨⟨Z486,(R u118 Z2586 118),Z486,Z486⟩,⟨(R u84 Z948 84),(R u64 (R u60 Z3069 60) 64),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3858,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2164 u110 110) u122 122)⟩,⟨⟨(R Z569 u28 28),(R u84 Z2683 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u71 Z1163 71),Z3384,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1749,(R (R Z4046 u56 56) u120 120),Z1749,Z1749⟩,Z2223⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1659156 ok1659156)
