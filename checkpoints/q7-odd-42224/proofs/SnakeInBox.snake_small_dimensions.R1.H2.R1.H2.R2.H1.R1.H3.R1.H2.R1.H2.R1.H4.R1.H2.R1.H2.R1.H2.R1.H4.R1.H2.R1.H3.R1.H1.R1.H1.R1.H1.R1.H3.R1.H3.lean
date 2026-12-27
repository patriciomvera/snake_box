import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2375133 : Store4 := (node (node (node (node (node (lf 286725) (lf 69823350956091) (lf 3457321) (lf 138552693194836)) (node (lf 1286297) (lf 6241787981) (lf 3285391) (lf 1286297)) (node (lf 1026915284316102788) (lf 1612345848116068390) (lf 11275567144) (lf 1026915284316102788)) (node (lf 62126769446929) (lf 136904768684216) (lf 13087752250) (lf 62126769446929))) (node (node (lf 11074117765) (lf 11806208975238779568176) (lf 3178813) (lf 131956831289446)) (node (lf 118209782145171) (lf 101553901283135817486237712) (lf 3506559) (lf 118209782145171)) (node (lf 57727649128487) (lf 136904835915945) (lf 16644276344) (lf 57727649128487)) (node (lf 1396146674501730326) (lf 1720444884026638398) (lf 116561118134336) (lf 1396146674501730326))) (node (node (lf 40134926082057) (lf 46734143692805) (lf 3375433) (lf 40134926082057)) (node (lf 12684894365) (lf 136903762026697) (lf 1105987) (lf 12684894365)) (node (lf 58827831877675) (lf 139104396091565) (lf 131952670539816) (lf 58827831877675)) (node (lf 16711622839) (lf 3285391) (lf 15435874371) (lf 16711622839))) (node (node (lf 1140957193) (lf 12101532530700077023240) (lf 3490135) (lf 1140957193)) (node (lf 53330676293649) (lf 105784551419033653416149022) (lf 94568200896536) (lf 53330676293649)) (node (lf 12819226795) (lf 13577312605488510795824) (lf 139649520484396) (lf 12819226795)) (node (lf 1423205656064114732) (lf 3227927) (lf 131954818023496) (lf 1423205656064114732)))) (node (node (node (lf 548899) (lf 69823216705591) (lf 3391789) (lf 126458199326806)) (node (lf 1745029) (lf 647239) (lf 3482023) (lf 1745029)) (node (lf 56628003282983) (lf 1071984270166769830) (lf 12886179904) (lf 56628003282983)) (node (lf 132503030800529) (lf 16980598971) (lf 123157785346106) (lf 132503030800529))) (node (node (lf 73735) (lf 11806208974138999439392) (lf 3350935) (lf 139654083887216)) (node (lf 18143619768329) (lf 188022797295686) (lf 1277959) (lf 18143619768329)) (node (lf 89464347790445215167578120) (lf 136905372803241) (lf 100066832859176) (lf 89464347790445215167578120)) (node (lf 855785096552530086) (lf 17114800353) (lf 126456722931776) (lf 855785096552530086))) (node (node (lf 110512261177481) (lf 125907571875973) (lf 3490121) (lf 110512261177481)) (node (lf 6375596055) (lf 6376104027) (lf 15033171975) (lf 6375596055)) (node (lf 1417261) (lf 69826572574827) (lf 100067101294636) (lf 1417261)) (node (lf 16711688377) (lf 3482023) (lf 16644595832) (lf 16711688377))) (node (node (lf 5436219409) (lf 119310502125705) (lf 3375457) (lf 5436219409)) (node (lf 2886000675) (lf 1585320401457348640) (lf 13087473688) (lf 2886000675)) (node (lf 1450033) (lf 2056403) (lf 13087719478) (lf 1450033)) (node (lf 12685107357) (lf 3424537) (lf 15033172047) (lf 12685107357)))) (node (node (node (lf 1204359) (lf 140200551833775) (lf 3408183) (lf 125359358771296)) (node (lf 47830433718291) (lf 1827023) (lf 3187075) (lf 47830433718291)) (node (lf 127005875314855) (lf 62129454243881) (lf 1278031) (lf 127005875314855)) (node (lf 1466515) (lf 16980598973) (lf 136351925076026) (lf 1466515))) (node (node (lf 1122439) (lf 581699) (lf 3473729) (lf 1122439)) (node (lf 1261038684137005064) (lf 119311441649815) (lf 11543085063) (lf 1261038684137005064)) (node (lf 6789194545579406164104) (lf 16040960235) (lf 13087604776) (lf 6789194545579406164104)) (node (lf 1515577) (lf 16980582593) (lf 13422362691) (lf 1515577))) (node (node (lf 42334217674757) (lf 98531217785703672605851654) (lf 3260747) (lf 42334217674757)) (node (lf 12819095703) (lf 14967070875) (lf 16107044871) (lf 12819095703)) (node (lf 90673421238059478307602444) (lf 69826438324271) (lf 109962706092076) (lf 90673421238059478307602444)) (node (lf 1414164371881812010) (lf 3162383) (lf 17047249022) (lf 1414164371881812010))) (node (node (lf 1812127763) (lf 745549) (lf 3514795) (lf 1812127763)) (node (lf 55528357437477) (lf 15772475619) (lf 116558433779736) (lf 55528357437477)) (node (lf 62126769446959) (lf 1728691) (lf 117659958689846) (lf 62126769446959)) (node (lf 16980123837) (lf 3195163) (lf 16913129596) (lf 16980123837)))) (node (node (node (lf 4630585349) (lf 1581121) (lf 3522871) (lf 139653010145376)) (node (lf 84022336846697872777953286) (lf 62127843418185) (lf 3383707) (lf 84022336846697872777953286)) (node (lf 1384489) (lf 136904835916005) (lf 15033663584) (lf 1384489)) (node (lf 103366442500260) (lf 2089087) (lf 13087801408) (lf 103366442500260))) (node (node (lf 1122313) (lf 1859779) (lf 3178821) (lf 1122313)) (node (lf 120409073885339) (lf 999917878962077846) (lf 12483354682) (lf 120409073885339)) (node (lf 8560118009301034107016) (lf 62129722662957) (lf 117659019165736) (lf 8560118009301034107016)) (node (lf 35737953443865) (lf 1144052859925168320) (lf 14362894422) (lf 35737953443865))) (node (node (lf 1302663) (lf 1646665) (lf 3211601) (lf 1302663)) (node (lf 53330676293663) (lf 1826911) (lf 16912539772) (lf 53330676293663)) (node (lf 7449468971) (lf 1974385) (lf 125355869110316) (lf 7449468971)) (node (lf 9224227824150620029082) (lf 3293455) (lf 117661166649416) (lf 9224227824150620029082))) (node (node (lf 14161207443) (lf 1925315) (lf 3457383) (lf 14161207443)) (node (lf 15369314469) (lf 1062977070777794724) (lf 126454038577176) (lf 15369314469)) (node (lf 62126769446957) (lf 1024085) (lf 131953610063926) (lf 62126769446957)) (node (lf 139100905906333) (lf 3309861) (lf 123159530176596) (lf 139100905906333))))) (node (node (node (node (lf 548869) (lf 69823350956087) (lf 3506473) (lf 139652204838996)) (node (lf 1253509) (lf 100344827939109294114897932) (lf 3309935) (lf 1253509)) (node (lf 1368103) (lf 1071984270166999238) (lf 11544002604) (lf 1368103)) (node (lf 91882494582086001678942224) (lf 17114833147) (lf 109963645616186) (lf 91882494582086001678942224))) (node (node (lf 1351813) (lf 11806208975238779568160) (lf 3195197) (lf 138553901154406)) (node (lf 118209782210711) (lf 14430134419) (lf 3539327) (lf 118209782210711)) (node (lf 26940786647049) (lf 136904835899593) (lf 16912711804) (lf 26940786647049)) (node (lf 11437260579666835849238) (lf 17114718399) (lf 117660629778496) (lf 11437260579666835849238))) (node (node (lf 79791760605864921497911300) (lf 46734412128261) (lf 3408201) (lf 79791760605864921497911300)) (node (lf 8117414157133615939724) (lf 136904298930377) (lf 13422878792) (lf 8117414157133615939724)) (node (lf 58827831861283) (lf 139104127590605) (lf 136350717116456) (lf 58827831861283)) (node (lf 101717107875993) (lf 3293443) (lf 15436636262) (lf 101717107875993))) (node (node (lf 2214731785) (lf 12101532530700077006856) (lf 3211615) (lf 2214731785)) (node (lf 8265006124671624773784) (lf 9371954918371161129118) (lf 100065759117336) (lf 8265006124671624773784)) (node (lf 12819226791) (lf 13577312605488242360368) (lf 102266795671606) (lf 12819226791)) (node (lf 1423205656265465900) (lf 3277079) (lf 138551887888456) (lf 1423205656265465900)))) (node (node (node (lf 9518817198302440767492) (lf 69823216705583) (lf 3178801) (lf 131955757547606)) (node (lf 954848893111255172) (lf 778319) (lf 3539313) (lf 954848893111255172)) (node (lf 56628540153895) (lf 1908841) (lf 1278019) (lf 56628540153895)) (node (lf 8855301943827497320616) (lf 16846119099) (lf 125356808634426) (lf 8855301943827497320616))) (node (node (lf 188423) (lf 12953575613) (lf 3375425) (lf 138555109113976)) (node (lf 1261038684137005078) (lf 188022797295638) (lf 1278087) (lf 1261038684137005078)) (node (lf 89464347826474012186542088) (lf 136904835670185) (lf 102265856147496) (lf 89464347826474012186542088)) (node (lf 855785096552530070) (lf 17114800321) (lf 131954281152576) (lf 855785096552530070))) (node (node (lf 1155085) (lf 7822338331541218279556) (lf 3539273) (lf 1155085)) (node (lf 10671579287) (lf 6376087579) (lf 15033491552) (lf 10671579287)) (node (lf 33538393350181) (lf 69826572574823) (lf 102266124582956) (lf 33538393350181)) (node (lf 16711622825) (lf 3547567) (lf 16912449603) (lf 16711622825))) (node (node (lf 82209907429036952849055752) (lf 119310502109321) (lf 3408225) (lf 82209907429036952849055752)) (node (lf 1351717) (lf 1585320401457250336) (lf 109961363914776) (lf 1351717)) (node (lf 26941189365801) (lf 2056371) (lf 109963377180726) (lf 26941189365801)) (node (lf 16980091067) (lf 3473689) (lf 15034081376) (lf 16980091067)))) (node (node (node (lf 1597587) (lf 140200551833759) (lf 3424567) (lf 126458870415456)) (node (lf 30238650343447) (lf 1958095) (lf 3219847) (lf 30238650343447)) (node (lf 127005875364007) (lf 62129454227497) (lf 1695900) (lf 127005875364007)) (node (lf 12550856883) (lf 16980484285) (lf 138550948364346) (lf 12550856883))) (node (node (lf 1237127) (lf 1614019) (lf 3506497) (lf 1237127)) (node (lf 119307280507017) (lf 999917878962176198) (lf 11543830572) (lf 119307280507017)) (node (lf 8560118009301034123428) (lf 16846282987) (lf 109962437656616) (lf 8560118009301034123428)) (node (lf 35737953558569) (lf 16712081633) (lf 13423370312) (lf 35737953558569))) (node (node (lf 918828891648401540) (lf 98531217821735768159698950) (lf 3342667) (lf 918828891648401540)) (node (lf 14966841503) (lf 1810525) (lf 16107233392) (lf 14966841503)) (node (lf 8707709976289488486564) (lf 69826438291503) (lf 116559775957036) (lf 8707709976289488486564)) (node (lf 1414164371881811994) (lf 3211535) (lf 13422420040) (lf 1414164371881811994))) (node (node (lf 1237139) (lf 12175328519692063703106) (lf 3539297) (lf 1237139)) (node (lf 10773348923200854310916) (lf 1062977070778040516) (lf 117657945423896) (lf 10773348923200854310916)) (node (lf 35737416605737) (lf 137454121795762) (lf 123157516910646) (lf 35737416605737)) (node (lf 12684992669) (lf 3244315) (lf 17046683727) (lf 12684992669)))) (node (node (node (lf 4630814725) (lf 35738356228145) (lf 3359035) (lf 131956697071716)) (node (lf 84023517438318590189256710) (lf 62128917192781) (lf 3408255) (lf 84023517438318590189256710)) (node (lf 22542605918217) (lf 128108608659657) (lf 15302099044) (lf 22542605918217)) (node (lf 1499191) (lf 210015244632158) (lf 109964048269376) (lf 1499191))) (node (node (lf 22541666164741) (lf 1613893) (lf 3227975) (lf 22541666164741)) (node (lf 120409073868947) (lf 999917328870719638) (lf 12885426183) (lf 120409073868947)) (node (lf 1400875) (lf 62129722466349) (lf 123156577386536) (lf 1400875)) (node (lf 66524279021593) (lf 3195139) (lf 15033172035) (lf 66524279021593))) (node (node (lf 1433735) (lf 44535120437257) (lf 3391829) (lf 1433735)) (node (lf 35736342700049) (lf 69825498701915) (lf 17046757502) (lf 35736342700049)) (node (lf 7449468967) (lf 62129856716849) (lf 126455380754476) (lf 7449468967)) (node (lf 9224218816401005428890) (lf 3326223) (lf 123158724870216) (lf 9224218816401005428890))) (node (node (lf 1253523) (lf 1925339) (lf 3506535) (lf 1253523)) (node (lf 11611185285) (lf 1892455) (lf 131951596797976) (lf 11611185285)) (node (lf 35737416572945) (lf 827477) (lf 138550679928886) (lf 35737416572945)) (node (lf 9298023808194401632412) (lf 3260711) (lf 125358553464916) (lf 9298023808194401632412))))) (node (node (node (node (lf 286739) (lf 69823350956079) (lf 3522857) (lf 123159664394326)) (node (lf 1286277) (lf 15906480325) (lf 3441009) (lf 1286277)) (node (lf 30239321546787) (lf 1071984270166999206) (lf 12215091254) (lf 30239321546787)) (node (lf 132503030849705) (lf 16980599019) (lf 116560715481146) (lf 132503030849705))) (node (node (lf 1613957) (lf 11806208975238779502624) (lf 3244349) (lf 139653412798566)) (node (lf 7895918115861830975622) (lf 1744981) (lf 10200743943) (lf 7895918115861830975622)) (node (lf 89462576903014139050622984) (lf 136904835899561) (lf 17046929534) (lf 89462576903014139050622984)) (node (lf 1396149973036613654) (lf 17114833145) (lf 123158187999296) (lf 1396149973036613654))) (node (node (lf 92918464454789) (lf 97926681079912863791333380) (lf 3424585) (lf 92918464454789)) (node (lf 1302559) (lf 136903761928345) (lf 14228185172) (lf 1302559)) (node (lf 10994736874783114616866) (lf 139104127590573) (lf 138549740404776) (lf 10994736874783114616866)) (node (lf 136901614297257) (lf 3350935) (lf 16107044931) (lf 136901614297257))) (node (node (lf 3288473609) (lf 119310502125765) (lf 3277151) (lf 3288473609)) (node (lf 8265006124671490523280) (lf 53332690051105) (lf 102264782405656) (lf 8265006124671490523280)) (node (lf 16040452263) (lf 13577312604388730732592) (lf 105565330604086) (lf 16040452263)) (node (lf 12953559227) (lf 3375385) (lf 139651399532616) (lf 12953559227)))) (node (node (node (lf 1204357) (lf 69823216705567) (lf 3309873) (lf 138552827412566)) (node (lf 1237015) (lf 909391) (lf 3252619) (lf 1237015)) (node (lf 88859811084653856798556166) (lf 62129454243941) (lf 1597596) (lf 88859811084653856798556166)) (node (lf 1499315) (lf 2072701) (lf 126456320278586) (lf 1499315))) (node (node (lf 319495) (lf 1597507) (lf 3408193) (lf 139654620758136)) (node (lf 1261038683667218440) (lf 188022327394326) (lf 11274616839) (lf 1261038683667218440)) (node (lf 89464347826477860678582280) (lf 7449960491) (lf 105564391079976) (lf 89464347826477860678582280)) (node (lf 828762948696850582) (lf 16980582641) (lf 138551351017536) (lf 828762948696850582))) (node (node (lf 24740152582149) (lf 1630279) (lf 3195211) (lf 24740152582149)) (node (lf 12819095707) (lf 14832853147) (lf 15301927012) (lf 12819095707)) (node (lf 59926403915789) (lf 69826572574767) (lf 105564659515436) (lf 59926403915789)) (node (lf 16711622809) (lf 3178761) (lf 16913031292) (lf 16711622809))) (node (node (lf 7674638256168252833928) (lf 8560262138234951729288) (lf 3440993) (lf 7674638256168252833928)) (node (lf 24741763391523) (lf 1585320401323032608) (lf 10201194520) (lf 24741763391523)) (node (lf 35737416622125) (lf 1859795) (lf 13893025846) (lf 35737416622125)) (node (lf 12953559213) (lf 3490073) (lf 16107044943) (lf 12953559213)))) (node (node (node (lf 106662426886276) (lf 9371810785588751483038) (lf 3473719) (lf 131956428636256)) (node (lf 47830836387863) (lf 1712209) (lf 3416479) (lf 47830836387863)) (node (lf 819750800968704134) (lf 57731139051561) (lf 14228357204) (lf 819750800968704134)) (node (lf 12282388627) (lf 16980353213) (lf 139650460008506) (lf 12282388627))) (node (node (lf 1368199) (lf 1630403) (lf 3522881) (lf 1368199)) (node (lf 1269787) (lf 999917878962176150) (lf 12214255623) (lf 1269787)) (node (lf 8560118005452542083208) (lf 15772442795) (lf 11274936360) (lf 8560118005452542083208)) (node (lf 35737953558553) (lf 16712081601) (lf 14228676692) (lf 35737953558553))) (node (node (lf 9961593105864873607174) (lf 127008023060679) (lf 3440973) (lf 9961593105864873607174)) (node (lf 35736342749209) (lf 53332555817045) (lf 16644104312) (lf 35736342749209)) (node (lf 3288719399) (lf 110620845065368920025317422) (lf 117659287601196) (lf 3288719399)) (node (lf 1414164371814563866) (lf 3244303) (lf 13893173320) (lf 1414164371814563866))) (node (node (lf 1269907) (lf 1679555) (lf 3359079) (lf 1269907)) (node (lf 11611218085) (lf 1062977070778040484) (lf 123155503644696) (lf 11611218085)) (node (lf 62125695672361) (lf 991317) (lf 125356540198966) (lf 62125695672361)) (node (lf 16980091053) (lf 3277083) (lf 17047347326) (lf 16980091053)))) (node (node (node (lf 9592613182895642705925) (lf 35737953509409) (lf 3391803) (lf 138553766936676)) (node (lf 84023517546408279781031942) (lf 62128917192777) (lf 3441023) (lf 84023517546408279781031942)) (node (lf 57727112241189) (lf 132506789404841) (lf 15436316774) (lf 57727112241189)) (node (lf 1396149973103861798) (lf 210015244632126) (lf 12885549120) (lf 1396149973103861798))) (node (node (lf 22541666230281) (lf 46734412161093) (lf 3260743) (lf 22541666230281)) (node (lf 981871590655615122) (lf 136903762043093) (lf 12886007872) (lf 981871590655615122)) (node (lf 32438747504683) (lf 139104127639781) (lf 125355600674856) (lf 32438747504683)) (node (lf 12953526455) (lf 3227907) (lf 15033983072) (lf 12953526455))) (node (node (lf 1695903) (lf 12101532530700077023300) (lf 3359063) (lf 1695903)) (node (lf 53328528744465) (lf 69825498701911) (lf 10470227992) (lf 53328528744465)) (node (lf 12819243183) (lf 62129722499121) (lf 131952938975276) (lf 12819243183)) (node (lf 1548349) (lf 3457297) (lf 125357748158536) (lf 1548349))) (node (node (lf 1286291) (lf 1053962173398220994) (lf 3391851) (lf 1286291)) (node (lf 15369347237) (lf 1612349146718330950) (lf 138548666662936) (lf 15369347237)) (node (lf 62126769446953) (lf 16712016057) (lf 139650191573046) (lf 62126769446953)) (node (lf 1564735) (lf 3375401) (lf 126458065109076) (lf 1564735))))) (node (node (node (node (lf 548883) (lf 69823350956063) (lf 3309867) (lf 125358687682646)) (node (lf 1745053) (lf 663631) (lf 3457393) (lf 1745053)) (node (lf 30239724216359) (lf 1044962122311188646) (lf 12483526714) (lf 30239724216359)) (node (lf 132503030833321) (lf 16980599003) (lf 117660227125306) (lf 132503030833321))) (node (node (lf 1105927) (lf 11806208975238511067168) (lf 3277117) (lf 138554572243056)) (node (lf 1253401) (lf 186923151433796) (lf 10201653272) (lf 1253401)) (node (lf 89464347826477860678582308) (lf 136905372803273) (lf 94569274638376) (lf 89464347826477860678582308)) (node (lf 101717107859607) (lf 17114800369) (lf 125357211287616) (lf 101717107859607))) (node (node (lf 110512261111941) (lf 125907840344261) (lf 3457353) (lf 110512261111941)) (node (lf 6375596059) (lf 8265118743802991411352) (lf 14362402902) (lf 6375596059)) (node (lf 128654538801323) (lf 1957999) (lf 139649252048936) (lf 128654538801323)) (node (lf 12953526441) (lf 3424517) (lf 16107724912) (lf 12953526441))) (node (node (lf 5435957257) (lf 119311039013063) (lf 3318163) (lf 5435957257)) (node (lf 2885984291) (lf 53332689952801) (lf 105563317338136) (lf 2885984291)) (node (lf 16040583343) (lf 2056419) (lf 12214362166) (lf 16040583343)) (node (lf 12685107373) (lf 3408153) (lf 14228774996) (lf 12685107373)))) (node (node (node (lf 1597573) (lf 105015911309471) (lf 3359031) (lf 139652339056726)) (node (lf 30238247673875) (lf 1695943) (lf 3449251) (lf 30238247673875)) (node (lf 100617059377319) (lf 57731273498665) (lf 13423050824) (lf 100617059377319)) (node (lf 1532083) (lf 16980599021) (lf 131953878499386) (lf 1532083))) (node (node (lf 581639) (lf 565315) (lf 3440961) (lf 139654889193596)) (node (lf 10330428900450345598984) (lf 119311441748167) (lf 11275395112) (lf 10330428900450345598984)) (node (lf 89464347826477860678565896) (lf 1630363545496281130) (lf 11274838056) (lf 89464347826477860678565896)) (node (lf 855785096552431766) (lf 16980582625) (lf 139650862661696) (lf 855785096552431766))) (node (node (lf 42334217707533) (lf 98530627489893313900199942) (lf 3244363) (lf 42334217707533)) (node (lf 14966579355) (lf 14967070931) (lf 15436144742) (lf 14966579355)) (node (lf 90673421184014633310388236) (lf 69826438324327) (lf 13087637548) (lf 90673421184014633310388236)) (node (lf 1531963) (lf 3227913) (lf 17046683715) (lf 1531963))) (node (node (lf 1204243) (lf 8560262142083443769480) (lf 3490145) (lf 1204243)) (node (lf 24741763391493) (lf 15504023779) (lf 13892780056) (lf 24741763391493)) (node (lf 35737416622121) (lf 1859763) (lf 116560447045686) (lf 35737416622121)) (node (lf 12953559197) (lf 3522841) (lf 16912449615) (lf 12953559197)))) (node (node (node (lf 1089541) (lf 9371810785588483047582) (lf 3506487) (lf 138553498501216)) (node (lf 47832447000599) (lf 53331750395977) (lf 3359103) (lf 47832447000599)) (node (lf 1035923583082487942) (lf 62129453998121) (lf 14362574934) (lf 1035923583082487942)) (node (lf 12550824083) (lf 1139548160517701820) (lf 12885450816) (lf 12550824083))) (node (node (lf 1630343) (lf 1728707) (lf 3547567) (lf 1630343)) (node (lf 1270064574955216914) (lf 972895731106496662) (lf 12214919222) (lf 1270064574955216914)) (node (lf 8560118009301034123400) (lf 1941613) (lf 116559507521576) (lf 8560118009301034123400)) (node (lf 31339772715033) (lf 16711950529) (lf 14362001475) (lf 31339772715033))) (node (node (lf 1302673) (lf 7896134315035445444742) (lf 3178833) (lf 1302673)) (node (lf 53328528793625) (lf 53332555767885) (lf 16912449543) (lf 53328528793625)) (node (lf 7449485359) (lf 9372026984762365821102) (lf 123156845821996) (lf 7449485359)) (node (lf 9224227824150620029098) (lf 3260687) (lf 116561655005256) (lf 9224227824150620029098))) (node (node (lf 1728659) (lf 1794243) (lf 3424615) (lf 1728659)) (node (lf 11342749829) (lf 1044961022799544484) (lf 125354526933016) (lf 11342749829)) (node (lf 35737416605713) (lf 1024101) (lf 126456051843126) (lf 35737416605713)) (node (lf 16980091037) (lf 3326235) (lf 117661971955796) (lf 16980091037)))) (node (node (node (lf 1122437) (lf 96716463925156082222497824) (lf 3522875) (lf 139653278580836)) (node (lf 100615985488019) (lf 62128917192721) (lf 3473791) (lf 100615985488019)) (node (lf 26940786663433) (lf 136904835915977) (lf 16107405424) (lf 26940786663433)) (node (lf 1396149973103861782) (lf 210015244501054) (lf 13893107776) (lf 1396149973103861782))) (node (node (lf 40133852274697) (lf 55531042054213) (lf 3342663) (lf 40133852274697)) (node (lf 14832345243) (lf 136903762043081) (lf 1597447) (lf 14832345243)) (node (lf 32438613270563) (lf 139104396091621) (lf 126455112319016) (lf 32438613270563)) (node (lf 12416639145) (lf 3252619) (lf 15302418532) (lf 12416639145))) (node (node (lf 927837191354318982) (lf 12101532526851584983048) (lf 3424599) (lf 927837191354318982)) (node (lf 53330676293657) (lf 69825498701855) (lf 92369177608216) (lf 53330676293657)) (node (lf 11745452199) (lf 13577312605488510992432) (lf 138550008840236) (lf 11745452199)) (node (lf 35738222026797) (lf 3211543) (lf 126457259802696) (lf 35738222026797))) (node (node (lf 1745043) (lf 5436448837) (lf 3260783) (lf 1745043)) (node (lf 15369281669) (lf 1612349146718330918) (lf 139648178307096) (lf 15369281669)) (node (lf 62125695639569) (lf 16711884985) (lf 105565599039546) (lf 62125695639569)) (node (lf 35738356244535) (lf 3424553) (lf 131955623329876) (lf 35738356244535))))))
set_option maxRecDepth 524288 in
private def p2375133 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137a142c50303be141a119c2330a06141c29084dd0a02148c0b981ff044210ac31e83e908ba145c28e83a5091e1492119c5030a0e148426e85010a1e148c0b981df03fe0104110842b085e18f41ff845d0a3a0eb428f8317025e03ac078851b06320bbc17b82f5050a08ca249c49303fe152c2c18173008208a433d80b08927088c215842f0c7a0f4c05580b10076010401e85b10ba6124624482e3020a0672247c675033a1236046810305a11226083819c890f14d429783ba84ef0e2c0ec80bb04ed0d560088354802b134c00a44818996122223fc4d9090d11f6253848088f3135423f4471896e11f2233c4bd08f1118626285b488ab131c238444d899e119a224c4ab08c1111e2668454888b136c2264429895e1122147c4b3088d09f62618444804f009c2144235806e08d2116c4c10459095e1478256805f0a24017424f8512093a125c289049500be118802e849f08c4127424b8462092a007c00f04f9004e009827c802b171c00a44898b7a0052243c5cd00291206274801488ff172400a447d8ad2005223cc599002911c62dc801488cf170c00a44618a1a005222ac5bf002911362e88014889314c400a44478a9e0052222c5b3002910a625f801484ef09dc00a4235846a0052116c22d002908de11b801484eb09d400a4239847200521fbc42907ed015623380548017119c005443b890211fa1f0c48d07c110de246843a8847124c226441d8926108a1e1c4910785101621b8404803b123c00e4401891e1112197c495065d0f7624a841c87b311c423043d588e21122035c48900d50f462448486879b122423c43c78912111a197c47d065d0a0e22a828280d70f74035405587b201521e1c3d100a90dae1ea8054803b0f1c00e400b8786002a1abc1bf0c910d56009836a85c700ac20042e180520f32168c2bf05a102660158098821b00b408642a1850e0a82122c22f0489094e146835484a30a2c17040438052010a017c02f04a5093e0178250849700bc127409d8056027204dc02b013508ce119824a822f00d408b4115806a0452148c29105c50a4e149835684af08d412b40bd817e02f2067c291019d1a5e04b82aa87af0f5c02a4695816a030a24cc23f04bd107e21b841e8837126420d43bd816e002c1de83f2800b02dc00281448d1f028c0d5468184aa0ae21ebc48107ad195e2c4859505ba161a329c293051e0c22109c2110426017a31dc2ef0605114e046824d05590f3e24683ce84e7114c139462d83960e022fac1c10cad0fbe23682ec84df09bc184803907dd1006049808f07750fbe081812c87d3025c0cf43d3891e0fa21e5c3cb07dd0f261e98054870f0f2420043838542015422b849107a10dae1b580730c7606b40b181aa83770e0c0dd824786f6187a0ddc383037617942e885f5070e0d9c1a1824705e60c8c34041bb8706136c2e8836b06f6187c1c8868f0362066432980f909fe151c0dc81bb0b5e0ec4316468f87220e0c2e885f5070e0dec30f8343071216541ba862d07620eb41d785af0c52186434980fd01f215842a381730d1d1a4e1b5836705ea0df40cc468f862e03ac07e856103be1a3c0e081cd0afa13fc0ff8041044218dc09743ff891e0ffa347c31709b61744329868f09fd071e07c81c70331194e1b586528cc3198417646378c6e0ffa348c29d05d91a3e06f817d0372010409780b1080212241f5468d83ee1492342c38507060d9c1818307075a1a12162c2c507011a2e06f80aa8d1308fc1534687808202c2342c16506ad1a0e077812e8d030dd4316445183be08821e0c2730782114233fc0850a490fb623883ec8cfb092417b421f835a06a404681fd0156087c33dc63707d119e618b829d04c10c6e177825506360c1a168c31f05a11176085819c834300ac01681a0859b126422e40bd80ea0b3405e41e583ca063c0cc465186ea145428684ab0ca10cce1998372830b061402f467786960b741d0463183020a7c1b242d184aa19a41b6830681cb0d2c188863081c7038c02b80e480c701940318226819f033c16882e28ceb08240cf467389e2021c26e444d889a09ca338c2090b5d19be16e839e870f0e141c3827c8cdb0bbc17b4135822204d2335c1f5033110f6240843c8cd3095415b426d802a08cc11a826c8ca7066403d86528cbf0f7c1f8c49307e1102624a840888b7197c22d45b58b6a00522c0c581097200521fdc48107f5199e24b82248ccb196c234440f881e12641f2466380aa09cc1e98493089902960d481ad01a20292330c43308df11c4237465f892a11aa32ec1790c9f0d2c112864d892e0e7231fc2dd0c99125e31f8496886b10d4327839e88ef123c23b44198796106232dc499092d19660dc82268c87190c1ce4657831a06aa32ac38906e5194e07f80148ca301fc04480148c9f0f2c251464d836a080c04b839f033e192e24e8413891e104a324c18d022206a4183830905e2059c1ab464780fa143a322c1c10701190e1558641893a117e247845e8c7f126421543cd80aa010c1e8849107990f6e21f83c580aa0f141ed4475893211d231ec499081d18ee00a81170c7301cc0d64637891e10ba1ddc00b00aa0eec24983d2877f002c1dec3bf077918d61e584348c67125422d444f801609cc1de848d089d102e02a818307a21244205431d863a044409b427984f20052318c10b05fd) (ReplayFast.packedGroup 6 0xb9c1a3834b0692168c2d4827306760d9418583170626166c2d382550c7500be01780c787620e94338402f829207d41d885a107620ff41d283ad0b5e16ac11f802f036e08cc2ce85970976142406383e908ba19d40ce85a30b52023408182d10b36010414e80b502fe1a1c1f283eb083601ac0e9804b0d2902d602081b70cea024c24a80b4818f104420b841304820f741f6849d07ea074c1cf80c705960352017c1b70466167425d80d701ba0f5c02a83c507ea101c21f800507d2117433a819d0b4600bc2d4808d011e02a408182d10b3619e4220841b0cb6074c1cf82cb016d0016208841307ba12740e981d1073e0e74165832d000908fe0db83b1074a16bc1d685ab04660ff42ce84bb047e078c0db82330b3a165c25d8425084e10dc12083e908ba19d40ce85a3005e16a4046808f020604141df82d10076166c05ac0b1016a19e2120c417082611bc24e839f073a0b7c16d834907ae0f0414f82d705d908fe06b80dd03c610741e44233820e0d340ce864b073907e61d884e6800300040d0c52102b3021403e847880030004090413f847608fc30e831901fa19b2092c39d03aa056419680550906094a090c52301cb021404d40b5878e0faa04dc07d08fd0006247809b016a000427283af074a0eb42c485950b1e037c101817d01c90006000811f810a032603e847c8003123c04283ad075e07fc000803701be036c0be8227085618f401b80df03fe036c0be822707d210bc1e9868701920afc03e8454819301f413e403780fa1202000c3ad074a0ebc0fc8149006e07fc2088415082e18f420983dd0c660e1c1e383d90856127406480010c320ef4314400183fe0e741cf800101be089c0be80db80fa005206ac0b7011e02aa000c28d03fe13242dd861502fa0d341a58349044e035406d83c300aa0f5c1e28439080e119421f800104a209cc04b82ad049e010418b823d0532098a000c27105920b2c0ea8145000204140738125024e01041898245054d03262fc83bd0bfd00de1d683a5075e07fc1f4845d006e180c30786190c4a18a40dd80df02fa0e5c1138337068a10bc218861f07a60ffc1e8831306be1a1c1b283470bca0a5412a831f04dd00de0ff845d07d20eb41d78675033a068404680930206041c0648037027e037c113817b02fa048408f84950bda1714305862105c60b442f080b104820fac1e3825e827f07fc0ce8107020619d4049808d034211741f485bb0bd21814309861505a205f42ed822700820c5c06d849107ae1254120846504be1104221865b0c660e7c15382c904a100de1d6842b085e10c432d83d308020f441ce839f068e0b6409f80df05b600dc1cb836706d20ad43048687060a0c7c2ec4037851a0cdc1a2823302fa0d2401b85b70c0e0c4c1b286310536198a01bc2b9056a00dc27442338c16188430d82d1057217841268041062a126209fc3af0996181427482b4819317e42ff85f70bfa037c0be82d1044e175c215842f0082196c200839f0cf20b6412682b8816b141c26e83ad074a0ebc0ff848f0a32149428f80df02fa089c215842f0c7a0f4c1f4845d0cea067434385170a3a023408182d10a1d026e04d80850a0e026c00b848f09ba140c1d2852503fe0eb41d784d50856196c20d863d050a19d40d0808f0126142c09f409b8466123c04d854b09ca02d410183a50b2902d60b983af074a0eb42c485950b1e037c072409b891e07fc05a84e10136114205ac0c9091e07dc0ff83af074a0eb426a842b085e10c431e841b0cb60f4c1f4836d087602d42a8855708c7037c343436d8c1e186415f80df0d0e179205ac1ff091211741f4867503420e741cf808f012602d213ac42f07a61a1a064c48f019209d40198035006e12cc25c817303be07fc0fb8221085610bc31e83ff07d2117426384cf05a20adc1d684c306da0dc42698041062e0c1c097837d01d60662064c4e109ca05cc0ef81ff0442026e215863d0cb60ebc27a83a509fe19d41cf84cd01920b7416d8071016e197c04d4275891e0ebc1d283ad04ea152c2c485950b1e05cc06f820301cb089c215842f0c7a11d41e980e50b1a1a1c231858285670c0c1b682b288c70fa40ce819f091a161a13ac1f703fe1354215842f086218f420d865b07a609d421d86190be6173c06f8492887707fc22e83e90cea06840ce839d073e023404780930206041c05a855505a2156a05ac28d02e6077c26681d1016a0b2c0a080c3016e012c1fa83f108760f5c2318253007a036c035829f04a109d60ff84d508620f44215863d03ee130413a81bb0ac218642f28629072e05cc14e8317066e0d9226ac4510aae15741dec0df02fa089a13ac1ff0cea0fa404684d50aaa0ef4302405384ea014a26ac4d509d30a8c11b44d5856e01f411a44cd82e6077c11081d307ba10b2260c5530bf20ef60ef83bc88a305cc22844bf84420d1c3264233833608ca248c209036e124433a44af857e178a255c0130891124e05880ab007600f424843f3808219e2171c10705c50ef606f8492827f07440e9839f027e0b2c1de428987e602da119c23305110ff61d883af0b490b8e08282e287df0dec2d342898a42098628483b10a4505ae1e983ee825701041fe844102560984131823105120904171810702d604b2095c10501da04aa24ac28907b600ba119c505050a08cc247c1b3036a)) (q (ReplayFast.packedGroup 6 0x4ac0bf842b0622196c30986090cde189202bc17d014606340e081b9074a0ebc02b80eb01de19ac1c9805d029b053406f8165085610bc32d83d30d1602340d581fd037619bc30f80f10ac106ee30380f10aa90176177831905e9015e0be80a3031a07040dc83a5075e015c02e81fd040217d40d486190c3e02340818313025f049c20183ed0d1501760be81c1074a0ebc097805d063e06340dc812b085610bc166865b07fe07240f184db0376187a0f1c66f073a18441a38313024e040c0d68453061107260c684c70c0e06ee18981270206069e31c80a480bb0e941d785d90bb607242f24057831a0e941d782ef0632069c02b81fd040217d40dd84db06e601e411b80ff0cf9015e0e083a506320e040dc812b085e0f4c02981f700ae1492029c1c1075e0c641c082ef031a03bc02980ff0bd6078c240405785de07741c982f304ca12fc181405383820e941d8831907020bbc0c680ef01fa03fc345808d035606b40b18035042a017402b80cd00a6022c0f1c07706e60e3c342826505e5014e03e80530185072610082dd086a04aa0d3c2c70c89028e0dc817d075e028c0e0818d027e02d415f81130702069c075814d01de037c0ee8165043e10bc1e9868b011a06ac08bc163022d069e18583a502fe0804123417f831a07040dc817d074a0ebc095842b085e196c1e983ff024e040c0d6808d02fe0074345861882ff1a2c309413f874a04bc07580ef03ee04fc1008524827f05f41d283af025610ac0a2865b0c320074309411386460afc1c040b582fa0e942ef85e5069608041ce84970255028e0be83af016a028c075814d01be05940a28113027d05960dc822903ba03ba0a6c0eb0c2207040c680f10cd6155a0a2c42f07a606e4231413f81d617740e0818d01e219ac2a840a3816a06e40be83a5075e0ec409780a306160df418f85db0bca063406f8201044e10bc1e983ff024e040c0d6808d0d15028e08980a2825f06e40be83a5075e010418b812f08060e1c1f68431025608042318618825706e41d7822701be00de28c8085006d044e0e0804c814706e40be85db0bca17740e0818d01be08041898381044e10bc1ff8127020606b40d480a3056208540b38308816b0eb41d282ef0632044c09580b501d60bd41c980ee82270c64177804d057e095418d8303006a069c089866905260a8c13c833104920bca095c31905de175426181c1031a03241c082af06e60e3c1798025022b191c13e40ef838206340cc40b5863206e40be83ad074a0ebc0208317025e100c1c383ff07aa10c424280b5053a18640e0818d0402135407e866a81ab06e40be83a5075e15cc2be80df0402089c215842f0cb60f4c00e86870aee15ac06a866f0ae1035618f80d501bb0dec2ba40d786060c1c0b2829281ab0954177831b0606059408a40c585aa0b5c13940998402088424b801c800b138c0c681c109ca0ec41d783a5075a139c27a84ff09f6080400284f305ba0e7c25184a1093e107c1ec846f07a20aac154808d035606b40b18215018a026417d8116813305f410084e3031a13b425280d501320f8c1f0843d049e0c5c14e82eb06c603841a6836a81ab01bc038847d03a607740ef819901f61382002c3b1075a0e941d7800509ce13ec0be84ff09ea06340e082fb06960c4400e849f07a20d8c1af829d066e13ac15f8381064613dc19c84e103ea19ac1cb80fb06aa11f2002c4f9000a0dec27b40058382063427784a705de0c641c080c9055e0dcc1c8819900460012064c31905de0eb41d2818d0d0a0c1c181837302260a4c1518237066203fc17a40c7849a0abc12e837304760e3c17940b585de0d941b18337068e0bcc181823b049a0972035c1f709b9013615f802f863e0e0200ec34b0739001606484dc80030004017860109fa164c31585ad039206dc1d5862f04120ed43138233076e185c2f785cb09ae001403583e908ba19d40ce860d0c4602340478103020a0b442f18317053a02d432d839f073a0b6c1a4801d009a0cec02740b5836e0f9401e812a80d705d42f785cb09ae105420b841307a20fb424e803d073e0e7416e83490c1a013c19d829b06ca0c2c18b84af070100162d683b70c2e0eac3178209076a189c0db85ef09ae157c00283e908ba19d40ce860d0c46023408182d10bc6010409f8317053a098c2208443078e196c31980d7073e0b941534005836e0824119841708260fb424e803d073e0b7c1e1805507ae108420383f503c60012017c001005e15fc1d88590805f00bc0d0405180aa0f5c20383f5028a02dc0ea404f85b60b7c331403d807a0374058401d836e19d4047804d092203bc00e404d82ea00f406e829f01620fac035804f009a113a00ec1b70cea024c24883c5007609cc14d82d700a2090c00e8282805f00040fc80c7005d02a61d883a50b5d00be01781b707620ff41d283ad097615342d585af02ea08cc05480d507d2117433a819d0b4616a4046810305a2166c0208317053a02d406b838707a201ac097814d06c9035e1f5868681ab105c20983ed093a1a1c1cf839d0b360b6416e83470696168c2d482bf04aa0c7c15940a9836e08cc0ba859d0b2e12ec06b80dd078a03541f4845d0cea067424885a3092a16a404680a9020603bc168859b062e19e40978405089503560ba859d0b2e105420983d1093a0e7c1ce82db05ba) (q (ReplayFast.packedGroup 6 0xd2c09a81f908f5059e10481a4826b0c3417f40d1810e1412059c54902f215e2024c32b009204e203cc1950352059c1d181ad00f202cc199829281670dbc17881a907460a4a022c03102220c843298233060e0d9c1b781ad035203c40688167008a017a052c32107020444329818d035a06a401980d1038602941588233060e0e8c0b3836706ae017c0788185008a0c72052c111031a06b40198321070202940e680b304ae04d418380f706ce03c20e1c18d022218e2007c513001d04d60e18134820f0af41c04105820e04141dd423b873e1994174416b82d602c211cc32b05820e0211bc34d0692198a119c321061108a615f832b070107360e682c484430d6c1ce421f81ea19aa108c1a9035a07f40468642841b0a74175420b844e079c1b041e1879210740f0420781be1962085c31102fa0d2c08541ff865618b20f3c3d1086106260e581e682bf057c0a34185831206120f3c0f5031e079c0cc410b8216080c11382ff079a10c2084c2ff05fa04241ed824a83f30f6415541f187a611b2095c12b0a0d07b628e8085034d078e282808508e10726337864b07d106f622e864b003906ee292807d0889069e28e807d0899062e1a8839c82ff03fc07e8175851e01f428140ed81da0efc01d868282cb02dc0e940ed81da04140934151833a0b8c0cf414d810a11fa000c001027d051606f8222827f145409ec07d010a1182079c34101e504be2ae833f0ab104b60c681bd033104ae03e80850b0104a60ab839c822f0b541744113805600a4057400186ea0002086c28104fe0a9a07dc1f503ee140a079c3450c3503c611b823906e503a6143828b05d501c6038809d07be0fc405b40e788ba049206dc3ed016101b616f806c805f082c1a6839c8003000429585370a8a150c017852909be0ec41d783a5075a14b429d85470a82123c06f8501013607dc0ef8527009603f41a28693072d035633a840f0d1503260428428813707fc111842b0c7a106c32d8675033a07440e98005073e0e74047809302b603a416580b7021a0fec1fa4091875a1502005c1dd01de002c280404b86f614f2017c50103ee03bc005c02300fa10a2002c2010039000600080050af613f42c9862b0016189c1da85ad038206e406a802f0bc60e9c1d9862f0c2e080406f8275044500be19383b30702185c1d382bf01be18bc3068201015a125c111400b8af6164c30084fd005e18bc1d583a90b5a185c0dc817d01aa037c114842b085a10bc0a2841b08120f4c1ff85e30136070430e81130c1a0c8c1c083a90c2e0eac2d680df01aa05f40dc818d09b217c42f785cb09ae087c34580b1007a040c0468095012200e401d85f503fa08441d1821300960744073800b077e0fe41b5813d01e5012e2d6817d06b2049c188862305de0c0c133826505ee0bcc07e83370abe062c025409b8b5a05f406a81b901be08a421783ff03820c4c0c6821f0206049c07580f101de157c0f98522805f00bc0ba817d0abe16b40f6809b01dd010623f807d0a4500be1cc81c106b213f406485ad077206e410080d504420264217862307a60ffc01780410bc500be161802e81ab07740ef80ef0abe026e29180fb013503261bd861d0a4607bc07780ff013502860c681a6800b00140d0406d841a0e7a025c151009601b2026c385067a0e5a002c001000a15bc278858503820ec41d783a5075a16842fc86030bfe06e406f820102fa089c215842f0cb60f4c1ff80ad003a17dc2fe804d0bae010602083170141003e00784aa818f10ac32d83a081870814103836a814707c405140ad840219ba050c18d025a040c0d6808d0159004e2b6800f002611c2029c1b902fa037c0a28226800b00041d680050af2014c02bc1f70a3d014e07780230043036c28f4005874a0ebc1d88001000a00842b1857f0b1205f40dc80570b0e195c061858b00a6163418880a0818705f418980a18142037c0c681c1037203bc07580c3011a06ac0d681fd0206089c31b812681871a2c15582cd07c9014e1d781c106320e041638053014307dc283405d8c660a9a029c3b10afe0ebc2c480df01de014c07e80ff07da1604219807d050a08a202bc3b10afe0ebc2c480df038206e40be83a50b2a015c2c68311069601742c1811306f6162a02ec29d06c6122c1e5868680af15fc2c480df038206e40be804d0b060514113822903fa07742fa80ef0142008c2c040218762000400280570aca0ff405481c1031a00842d4834b00ba168c16e839b09420f64155808d022d01761d883ef0762070402e80a301dd01760c680ff08ce028408b402187fa02a41d8805d0b46008433781fd0bea14240fb80ef004601cc233402181520ff416e818d03820e941d884a107b20aac04681ab035a058c10a80cd0a1207dc06180ef004202d603e8466814707dc284405d80ba07041d8804d014601042cd405d831a07041d880eb01de19ac1c9854d00ba03c42d340a387620fbc1fe83b1038201342cd829d062e063425e859f05de0c64064838105620abc06381ad06e6112c0818391080a03bc09480fd02ea153202bc005037205f41d283af01aa028c0e0818d00ae04fc05a812b01d603bc335839303ee053419182f90492022c03981178356045c0d6412b82fa06340e081b9074a0ebc09581fd040217d40d486190c4a02340818311025d04ae0be83a5075e) (ReplayFast.packedGroup 6 0x1660c78654806b03fc2144033806600d402c805b0142043c10a411783ba077c0bf80ee80f3064c1c4807901e1017e02f81d8809f0b6c08b4031873a00c41a7804e82670dd429040c386d6030c0b7822681b303641744081810201ec0418448825f0fd405b412d875a147a08fc2bf0d01043e0c981ac820b0414113410b80320b82083c337029d003e03e800e820b079c1b140f788b61a22026c2090339004e1c4804d072e0d0c00940f380ce02c2076c1e90a4502be057840f0345026e0da809a802306cc085400d80220032072c1b701d9035e0db815081ab0a3411b40d3805a0412068c1b501a9013e145804e8177046400040b3895a121a006c38b001902960e280a4810f021c09e40ad8102047a054c0f3025d028e2178226813f01f4042844480bf034c1678290801b02ec0cb800d04f609dc0a381da8083010405980a308cd007e1da83ad013e007c02f40a380fa0082020c085004314140da8508803f007c1d983290042191403f82c6803f0eb41da83290362041c02084c50bce007c06b4041875a0ed40d8837909b217c4020801f831a0ca407b801f01de061c0c280850d1e083c0fd401f81ee007c09c40898a36021405a407f80fe021c0448448814300cc01a81ae80f300cc01a81ac80bf017c03c81c3035101e60da837901a215ba02fc57b036a16b2022c37908fd00c610283530739008602381b1006208e4010810f035202a2010c32b008a191416181b1006200841ac8229073202842d1805f0b4a028c03c40a1808a0cac32282c3036208e40c6802104520ec405081ef045602940d5808d0a3214541bc860d0c460b741a582ab0c820e6a050c1b1065601141d88645058608e40c68021045204b40e380f7015a0294045801103ea0282056c13d06f20392022c031008a02b405483ab076218ba056c045006206c405681a9021f0eac09981cd0332064433f8444815b06c411c4045836201141bc8031036208a402481ff0586084c08780ad0b5904d60a68522821f0ec4284807d010a119a056c60d03620b740b3869703ca117c095849d041219ba018c1b10062011611c813e806300840d88031015a011411481ff0586181406f810f026a0de43064135874a04d4307410f831a0664011810e826b07740f5812b014a08043278608815b02b41bc83a5024102b605681ff058600da056c21900420d6419581b1015a07e402f868d01de04ce07b81ba815b008406f821906b206c4018832b0166017c03c81dd03d604ac05682010ccd01e60c681b101de03dc07c80b500f202940d340b5888e01f428d40b3836a012202bc389031e07ac0ec40498a0a01f40f14047823e1372010c1b1004202d41bc823902650086023802109f60eb427e4021808e06d409083ad0af2015c07780f70041011e0d8823906f204fa022c1b1036a08a42b840318362011c02480b3047203e41148031008a17dc1bd8606808b03e40d88239008a186c2fd83ad06f21872022c04506ee04d41d683a70c5d04d631383a50c51011607b809703620cac3228239058601141bb82dd01ea096405a84d70bde157c10d821d02da05dc33784a107b211bc15582eb05d202541408382808b0dec2fc4031865602cc32282c3036208a40c6804701ea03e40b4803106b2011411980a1026a06541088399077208fc03c83fd02f2155a11fc5a302f21552108c21102f202a605485ac8423157c1d2856080f30b7403c834b02060842050c18d04320eac1d880a1042618bc30e860d0c46040c03c42338362011c07c823906ee0de42fd41958b5205e42ad41358b4e05e42ac4079869604d40ca8477011a12740d581fd0ced01161958381022204dc134830900f2011205ac0b5076a0ec431340b58b560eb42d640b38362012405980b5036a08e42b740b58166011c07c80f7016a08cc03f8467076211fa119c5a10762180205ac0d706ee01fc22340b3808e03d40248379016a06d405983ad0af502d60b383b1016a1422109c3fd0c2d02ce0da80b283f316bc0da857c82c30cd40a3c161028d00c60188035026d07d616083790a2902d607b80b482cf03dc0204049808e012427e80f906ee13da024c3b1075a139c27d817901ea1382023c04903fe0b042788047076207d2023c04903fe0b04278832b02d206c409c816709f6011c273817909c211f40c8866b03eb0de427e41a5868a0be20b3c049013f0eb427e83790ce5012619581b102d204e40248239008e025c04f41338b420ed42ff410f88aa01f428b409f813e035e230807d0a29027e1bc8040812f0eb4010404983620cac0b48139008e04cc1ac80490732025c1c0805f04d60b0c1148269013e066433581f7014605e42814097809206c411c832b02d204e4023813302060ec41c0822903ca0edc13582690256027c0cc81ef0456022c03985f5034a145c01b80970412059c325866e813f0e641ac803502060dbc0c6819105ee120413c8455088e11c406b8097032a1132024c32b02d206c409c80470092027c0e681990322111204fc359036216bc0da81790afa158407781f500bf0e0416183b880930cac0b481b10272011c0998049074a0eac11c81f900be16841bc85ac80bf06d40bc81a5006a043c10980ef00be17d404f808b03e60a3a0fcc5e706f217c20e6c1ef0a49070e043850883530de42d041a58af60de42b7419585ba)))) (q (q (ReplayFast.packedGroup 6 0x10241e980b1015602340078027053e00f403082d3072e0cdc105814f069604ec0ed8075001a072c0f681e30222043a006c00d0a51003e06f842f07a602ac046843308de054402781130856196c0c78011001e072c024801d035a04440f6400f87120b4c1cb808d0272037c00685670a52031c07f80530aee02542b5805f0ae100360c78389038203bc0198023020203c419e8343001a003a008c43308de037c0c5802a8007037c21783d30156024c219846f02a2013c215865b0272100431e802907120dfc07f8231000614bc1f980110085019e09c80d6803304cc00c81fd04060804095805b831e0e2402b807503c601460e080ef0066008c0784031817e02f428280cb0be90066099816d003200c40288055002b0054096403d81be00f40bd83d30145015606f8181044e10ac217865b07a619bc002839f05b202c4055803d007e023405485330a7e047c29c405182560eb403282d307120e5c19b80df03020a7c113820b085610bc219834b07a611bc17582d905ba015405880ab007a00fc04680a90a7e14a429c8533057e019a018c16d0266006416a82d705a6037c02d800900a2046403b8069009203440148093011e01bc215863d0836196c0268139073a0e7c0ad803107ae04bc092406f81be00a4113806f0946128420c846f009a03a40aa840a80df04e40944051839e0e34040800101c6005603e808500170eb400a400981be002c215842f0836196c1e9813900da0e74017811306920354003800900a1002e06f8145044e05a40be800b00b2072c024802900d2053425183cb083202c40268039020604c401180f502e901a6285807d010a08b2005c0770015016e1d6805b00cb04b403e80850029016e0958389031e037c02a8063044e10ac217865b07a6044c055805b011a0b5416b805300ca18fc049810901fe17042db85b100bf0afc02f4065831e141425b807d010a03c2031c12b031e05f402dc05903960624034819880b3140403e80c880ab063c0e080ef00ee008c0bf805502fa089c21783d307fe02ac04681ad0206049c18980b480ab140403e807880870fa40cf80d7011a16dc2d8805f0b81006606f8019005a018c02c80e0805b10bc21983d308de016c058402783020a7c330822680330064254807d010a009a00cc02d0256037c02a8227028a08ec16e82df05b60a2c032846908e611ac31e865b079618cc1ce80b101560a9c0ab8019045e0dac1e783e100de010c205849101e5010e117801902fa035411e804280df066c0778117013a008c037837b088d0196016812b01be0154113823b05ba0b7c14582d905da019408c80770092034404680a9053a0282054c1cb028e021403e8235022a115415f82b880ef03bc0ac8069804605d2032c0df05da00b40958055044e08ec16f828b00ee019403485290143102c0ab8155073a192c026406981be015411d82df0516037c113816f07ae0fd416d818701a2023c05b8069007602c41f2863d0836196c073406581be089c11d828b02fa14a409e80d10946126c04783cb0c6601940588019054d01de06f8055028a045c077802300e70dec05a4069812201cc06f8227030e05a416f82db051605bc06183d707ea02dc0344073875a1712034c43705ba0b7c145818501a6104420a841307ba0f3424e812503aa00c409d829704960c0418780a101520eb405781530ab90196176822704760b7c16d828b02e205f40a8835b06ba0f14059852f027a09cc24d8143065d015611d82df086611bc015402d81be03640c58055005a01a4032816a80b307c40584055896206241d684ad02fa1342016c0d9031e0e240e78073005a072c0c4819900460a3c03a807700ae076c0b08058805b037c0c3802d08d211cc235863d0cb60f2c319813901620a9c11780fc805b037c07482ed0056051401683ad0a8205c434880550946126c1e586330162042c15340fd803208ec1ce82db02ae060c1b5823d079e035c02140af875a03f42ae407381b2063c1c481c101de00cc01180af043e03c4039807500ee043c0ed8059066a057a057c0df021a11a4239846b0cb618d41e586330272051405882a7045e006411d839d05b602bc0ab82e102ee102a086c0ef01be03a40158145015e149c07e804a815f073c016c38d02de0782015c2ed009e10ac216842f0cb618cc1e9810c805300ac014802d015d062e16f823a830f14a4079c17d0209036606f8227085610b421784330cb618cc1e9846f01b20bb407982ed009e04320c1c13901fe0612086c113027202c4153810d045e060a0c2c10501ae0242083c389031e075c1cb813b020d05660c681bf043d04ce0ac81328307096c0a68182825304a4205413d81b204f20c1c2a108b2115c211818b078505661ba815880d701ac0774177847a03fa0b6c081008d059e19281a4829b0e740a6839e819f00ec05840c7818e0c44067415185ae0a6c176414d85be035209ec13d073902660bc8098828f143c1148516827f07dc09940d985be036209ec22705da055c02a40e181c2089c03482ec80f701ec2244139851a0a2c1d041098366080c0de4105875a15e207fc0d50739033e1a5817d05ba0b7c113810508560a7414f84750211031e0be834b018e089a050c3ad0c3501560348055044210340c140678c7a1a04046819e80bf1a0433480cf06e2017a02dc06705d9) (ReplayFast.packedGroup 5 0xa400781dd028a10bc21983d308de044c067804f002f005c000c1f701c6000200bc1dd028a10ac32d806d085e0ffc20d863d0b96148c2bd800703e619d4026855f03a6023c08e80e50511003e010802702da00a4095802306f20014075819906e206440f1806901a218fc0468135001e021411a8455056e0afc13e80530029003e06f800f01d200f41bc80050432020415280e3011602ec00b82d30922006406d84168053008c1bc800501d6086404082a501de07740a2803d00220b4c05d80c101c5009e1bc800501d602040dc81b309fa01ac271402186f200840024023800a0de4099820304020e640958021038215ec0f581fd0432016a010c18f01d6066400fc1eb01d9007627e81b9003e151200cc03d02460044103400587320864152800500270de4090400f81be11a4239863d0cb618d41e58207019e001e0bd8066800b00dc0b68081000a07dc0718007001b07ac095820103ee077406f80fb000206e40108501075a029428f865d0a3900060fb84a90a16144407d81eb025608040ee80df044610ac219863d0836196c237806d073a013c00085050cea013404781d103a6056c0a080b707ea0fdc1eb80c5005900060f5812b03ba03ec0fb8001075a029428f80990a3900060f5838d072a0002003c13f000b05b40998007036a06e402080ef00460034009812b012e077c100804101de037c0bc82250856196c002800f014a07b2007c1b9001d004e0d8818f0332008c00780f900e5003e280807d006a012a006c05900ee0122003c13302da006400381fd04060804095818f0712015c03a803100a2141405c801301b9001e06f800d0256077c111842b085e10cc20d865b07a611bc036866f009e001c0cd80ab00e2074a003c0df03be088c219846f009e10bc1e981130856196c1ce866f00da04e420d863d000e041433a804d03a2074c0ad8141011e02dc05883f507ee0f5c016803d007e031429785b70b62072c114400781be077c111843308de013c21783d3022610ac32d839d00da04e420d802f02a2001c01e809b0091001e06a83d7000e0fd40b2400d831e003400e800f012200f4013400f8396003c0cc402781be05cc113842b085e18f432d83d3027202c401d83ad0b8a035a00ec00d0c7e066c0c7838901be05e4113842d085e10c420483d307a202c40558039011a0074013829f007a00fc03082d3020e0e5c19b86310416053c185834b0276076c066821702c6057401481cb026d00a629c853300be14fa00ec0df085e0f4c0558093086611bc0a8804f0856196c014806901fd0036006810501de003e0118096801b063c1c4814901be05e4113842d085e)) (q (ReplayFast.packedGroup 4 0x5b406f8001038206c40118379000a086404082a5000607740a2842f08660f4c2378113019e013c00f80170255000e0b680010362000c095801301be07040118379000a086404082a50012001c16980bb01c601f4042800b085610bc31e83d3009a046c058400b840e05f40054009807a12d42b3810502fa081c21580110cb60b5416b814c8007004c0b68001039606c40118005073200f4004800d00060052006c3ad039e0514103814b00c60192003c0df0032001c058822f00ba0f9a004c16d000206c4011801301be07040e584b7001210bc1e98687016214141bf837d0ad600e403e808504d900260c38206800f00f406f8019002202c410383e507ce18f432d8633000e006c153400180460de400280eb01020084095800f001a011c06f8121000206640778371032201240e480d1011a00240428429046a115404b82bb04520b6413e839f0cca0832004c00d01020de401180210256003c023800501d6048400080ef009207240cc819101be0a94280814701160eb4012851f0136077c14281670112007402a82d505ae002200ec0f70d2100061bc800d043202040238121054a0002006c379000a03ac10c8081054a05b402080ef003a07dc071800c803b08641cc801d0771003e010812b00460de4002821901020a94013816d01be) (q (ReplayFast.packedGroup 2 0xe000808501061372000c0070002001400180850a12001c1d88012800f01fc0028003010a1452002c07f00fa1454000807d06f20982001c0a700fe022c043800500fa0214001400587620112001c46700030004001809f0a49000e00983a5026500061ba81a100020ebc0094001806e04cc00081cb00b2) (ReplayFast.packedGroup 0 0x206841ba808700021944290400180060004056807b008d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375133 : (runProg 5 (evenMask 217) (s2375133,get4 s2375133 0) p2375133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h58 h64 h74 h81 h90 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375133 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1557,Z3512,Z4138⟩,⟨(R u90 (R u74 Z478 74) 90),(R u37 Z1907 37),Z3823,(R u90 (R u74 Z478 74) 90)⟩,⟨(R Z913 u81 81),(R (R Z2618 u49 49) u59 59),(R Z3960 u14 14),(R Z913 u81 81)⟩,⟨Z1202,(R (R Z3102 u122 122) u123 123),Z4052,Z1202⟩⟩,⟨⟨(R u65 Z67 65),(R Z1628 u64 64),Z3598,Z4158⟩,⟨Z535,Z2034,Z3885,Z535⟩,⟨Z977,Z2682,(R Z3977 u14 14),Z977⟩,⟨(R (R Z1365 u25 25) u59 59),(R (R Z3236 u59 59) u64 64),Z4070,(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨Z161,Z1727,Z3652,Z161⟩,⟨(R u74 Z690 74),Z2263,Z3913,(R u74 Z690 74)⟩,⟨Z1032,Z2794,Z3995,Z1032⟩,⟨(R u90 Z1424 90),Z3324,Z4093,(R u90 Z1424 90)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1843 u44 44),Z3722,(R u7 Z335 7)⟩,⟨Z778,Z2404,Z3941,Z778⟩,⟨(R u71 Z1169 71),(R Z2883 u64 64),Z4016,(R u71 Z1169 71)⟩,⟨(R (R Z1525 u14 14) u26 26),Z3425,Z4110,(R (R Z1525 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1566,Z3528,Z4142⟩,⟨(R u90 (R u74 Z486 74) 90),(R u37 (R u7 Z1971 7) 37),Z3830,(R u90 (R u74 Z486 74) 90)⟩,⟨Z924,(R Z2645 u123 123),(R Z3965 u14 14),Z924⟩,⟨Z1227,(R u121 Z3138 121),Z4058,Z1227⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1632 u64 64),Z3613,Z4164⟩,⟨Z551,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3897 u14 14),Z551⟩,⟨Z993,Z2691,Z3982,Z993⟩,⟨(R Z1389 u123 123),(R u128 Z3296 128),Z4074,(R Z1389 u123 123)⟩⟩,⟨⟨Z186,Z1754,Z3658,Z186⟩,⟨(R u7 Z723 7),(R u37 Z2278 37),Z3925,(R u7 Z723 7)⟩,⟨Z1076,Z2808,Z4000,Z1076⟩,⟨(R u90 Z1433 90),Z3335,Z4098,(R u90 Z1433 90)⟩⟩,⟨⟨(R u7 Z344 7),Z1853,Z3758,(R u7 Z344 7)⟩,⟨(R u1 Z823 1),(R (R Z2458 u44 44) u64 64),Z3947,(R u1 Z823 1)⟩,⟨Z1182,(R u121 Z2940 121),Z4037,Z1182⟩,⟨(R u90 Z1532 90),Z3434,Z4118,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1597,Z3574,Z4147⟩,⟨Z497,(R u101 (R u71 Z1999 71) 101),Z3866,Z497⟩,⟨Z952,Z2654,(R Z3969 u14 14),Z952⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u128 Z3188 128),Z4062,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1672 1) 37),Z3617,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z572 u10 10) u44 44),Z2205,Z3901,(R (R Z572 u10 10) u44 44)⟩,⟨Z1017,(R u101 Z2729 101),Z3986,Z1017⟩,⟨Z1394,(R u128 Z3303 128),Z4079,Z1394⟩⟩,⟨⟨Z266,Z1788,Z3666,Z266⟩,⟨(R u71 Z748 71),(R u101 Z2317 101),Z3931,(R u71 Z748 71)⟩,⟨Z1102,Z2821,Z4005,Z1102⟩,⟨(R (R Z1469 u25 25) u61 61),Z3382,Z4102,(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1875 37),Z3763,(R u1 Z398 1)⟩,⟨Z877,(R u121 Z2525 121),Z3951,Z877⟩,⟨Z1191,(R u121 Z2944 121),Z4042,Z1191⟩,⟨(R u90 Z1539 90),Z3443,Z4129,(R u90 Z1539 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1606,Z3579,Z4152⟩,⟨Z514,Z2023,Z3881,Z514⟩,⟨Z970,Z2675,(R Z3973 u14 14),Z970⟩,⟨(R (R u90 Z1336 90) u122 122),Z3211,Z4066,(R (R u90 Z1336 90) u122 122)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1704 65) 101),Z3632,Z141⟩,⟨Z635,(R Z2221 u123 123),Z3908,Z635⟩,⟨Z1022,Z2766,Z3991,Z1022⟩,⟨Z1411,(R u128 Z3314 128),Z4088,Z1411⟩⟩,⟨⟨(R u71 Z327 71),Z1818,Z3690,(R u71 Z327 71)⟩,⟨Z768,Z2382,Z3936,Z768⟩,⟨(R u7 Z1145 7),Z2859,Z4011,(R u7 Z1145 7)⟩,⟨Z1496,Z3388,Z4106,Z1496⟩⟩,⟨⟨(R u65 Z428 65),(R u101 Z1899 101),Z3789,(R u65 Z428 65)⟩,⟨(R u90 Z905 90),(R Z2593 u122 122),Z3955,(R u90 Z905 90)⟩,⟨Z1197,(R u58 (R u57 Z2952 57) 58),Z4046,Z1197⟩,⟨Z1546,Z3495,Z4133,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1560,Z3514,Z4139⟩,⟨(R u90 (R u74 Z480 74) 90),Z1931,Z3824,(R u90 (R u74 Z480 74) 90)⟩,⟨Z917,(R Z2641 u123 123),(R Z3961 u14 14),Z917⟩,⟨Z1205,(R u121 Z3132 121),Z4053,Z1205⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R Z1629 u64 64),Z3599,Z4160⟩,⟨Z538,(R u121 Z2106 121),Z3886,Z538⟩,⟨Z982,Z2687,(R Z3978 u14 14),Z982⟩,⟨(R Z1366 u59 59),(R u128 Z3246 128),Z4071,(R Z1366 u59 59)⟩⟩,⟨⟨Z164,Z1730,Z3653,Z164⟩,⟨Z702,Z2266,Z3916,Z702⟩,⟨Z1041,Z2796,Z3996,Z1041⟩,⟨Z1428,Z3325,Z4094,Z1428⟩⟩,⟨⟨(R u7 Z339 7),(R Z1844 u44 44),Z3752,(R u7 Z339 7)⟩,⟨Z807,Z2432,Z3943,Z807⟩,⟨(R u71 Z1172 71),(R Z2884 u64 64),Z4034,(R u71 Z1172 71)⟩,⟨(R (R Z1526 u14 14) u26 26),Z3427,Z4112,(R (R Z1526 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1568,Z3545,Z4143⟩,⟨(R u74 Z488 74),(R u37 (R u7 Z1973 7) 37),Z3832,(R u74 Z488 74)⟩,⟨Z926,Z2647,(R Z3966 u14 14),Z926⟩,⟨Z1230,(R u121 Z3150 121),Z4059,Z1230⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z1636 128),Z3614,Z4165⟩,⟨(R (R Z569 u10 10) u44 44),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3898 u14 14),(R (R Z569 u10 10) u44 44)⟩,⟨Z994,Z2693,Z3983,Z994⟩,⟨(R Z1390 u123 123),(R u128 Z3297 128),Z4075,(R Z1390 u123 123)⟩⟩,⟨⟨Z247,Z1760,Z3660,Z247⟩,⟨(R u71 Z742 71),(R u37 Z2291 37),Z3926,(R u71 Z742 71)⟩,⟨Z1087,Z2811,Z4001,Z1087⟩,⟨(R u90 Z1435 90),Z3339,Z4099,(R u90 Z1435 90)⟩⟩,⟨⟨Z360,Z1859,Z3759,Z360⟩,⟨Z864,(R (R Z2460 u44 44) u64 64),Z3948,Z864⟩,⟨Z1183,(R u121 Z2941 121),Z4038,Z1183⟩,⟨(R u90 Z1533 90),Z3436,Z4119,(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1598,Z3575,Z4148⟩,⟨Z499,(R u101 (R u71 Z2000 71) 101),Z3868,Z499⟩,⟨Z961,Z2660,(R Z3970 u14 14),Z961⟩,⟨(R u121 Z1274 121),(R u128 Z3199 128),Z4063,(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1692 65) 101),Z3618,(R u71 (R u65 Z125 65) 71)⟩,⟨Z581,(R Z2217 u123 123),Z3902,Z581⟩,⟨Z1018,(R u101 Z2740 101),Z3987,Z1018⟩,⟨Z1399,(R u128 Z3307 128),Z4080,Z1399⟩⟩,⟨⟨(R Z296 u69 69),Z1791,Z3670,(R Z296 u69 69)⟩,⟨(R u71 Z751 71),Z2329,Z3932,(R u71 Z751 71)⟩,⟨Z1124,Z2824,Z4008,Z1124⟩,⟨(R (R Z1470 u25 25) u61 61),Z3384,Z4103,(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u37 (R Z1888 u5 5) 37),Z3764,(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z889 u26 26),(R Z2588 u122 122),Z3952,(R Z889 u26 26)⟩,⟨Z1193,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4043,Z1193⟩,⟨(R u90 Z1543 90),Z3445,Z4130,(R u90 Z1543 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1611,Z3589,Z4154⟩,⟨Z515,Z2025,Z3882,Z515⟩,⟨Z973,Z2676,(R Z3974 u14 14),Z973⟩,⟨Z1341,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4067,Z1341⟩⟩,⟨⟨Z155,Z1712,Z3645,Z155⟩,⟨Z644,(R Z2222 u123 123),Z3909,Z644⟩,⟨Z1023,Z2769,Z3992,Z1023⟩,⟨Z1414,Z3319,Z4089,Z1414⟩⟩,⟨⟨(R u71 Z328 71),Z1831,Z3708,(R u71 Z328 71)⟩,⟨Z775,Z2385,Z3938,Z775⟩,⟨(R u7 Z1148 7),Z2869,Z4012,(R u7 Z1148 7)⟩,⟨Z1498,Z3390,Z4107,Z1498⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R u101 Z1901 101),Z3791,(R u90 (R u74 Z469 74) 90)⟩,⟨(R u90 Z907 90),Z2594,Z3956,(R u90 Z907 90)⟩,⟨Z1199,(R u58 (R u57 Z2954 57) 58),Z4048,Z1199⟩,⟨Z1550,Z3503,Z4134,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1562,Z3515,Z4140⟩,⟨(R u90 (R u74 Z483 74) 90),(R u101 Z1937 101),Z3828,(R u90 (R u74 Z483 74) 90)⟩,⟨Z919,(R Z2642 u123 123),(R Z3963 u14 14),Z919⟩,⟨Z1215,(R u121 Z3136 121),Z4056,Z1215⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R Z1630 u64 64),Z3601,Z4161⟩,⟨Z541,Z2117,Z3895,Z541⟩,⟨Z991,Z2688,(R Z3979 u14 14),Z991⟩,⟨(R (R Z1367 u25 25) u59 59),(R u128 Z3291 128),Z4072,(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨Z179,Z1735,Z3654,Z179⟩,⟨Z705,Z2269,Z3922,Z705⟩,⟨(R Z1046 u5 5),Z2797,Z3997,(R Z1046 u5 5)⟩,⟨Z1429,Z3328,Z4095,Z1429⟩⟩,⟨⟨(R u7 Z340 7),Z1846,Z3754,(R u7 Z340 7)⟩,⟨Z810,Z2439,Z3944,Z810⟩,⟨(R u71 Z1174 71),(R Z2885 u64 64),Z4035,(R u71 Z1174 71)⟩,⟨(R u90 Z1527 90),Z3432,Z4113,(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1569,Z3550,Z4145⟩,⟨Z493,(R u37 (R u7 Z1974 7) 37),Z3854,Z493⟩,⟨Z940,Z2648,(R Z3967 u14 14),Z940⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3158,Z4060,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1659,Z3615,Z4166⟩,⟨(R (R Z570 u10 10) u44 44),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3899,(R (R Z570 u10 10) u44 44)⟩,⟨Z995,(R u37 Z2716 37),Z3984,Z995⟩,⟨(R Z1391 u123 123),(R u128 Z3301 128),Z4077,(R Z1391 u123 123)⟩⟩,⟨⟨Z259,Z1765,Z3663,Z259⟩,⟨(R u71 Z745 71),(R u101 Z2311 101),Z3928,(R u71 Z745 71)⟩,⟨Z1095,Z2815,Z4002,Z1095⟩,⟨(R u90 Z1436 90),Z3351,Z4100,(R u90 Z1436 90)⟩⟩,⟨⟨Z386,Z1868,Z3760,Z386⟩,⟨Z865,(R (R Z2461 u44 44) u64 64),Z3949,Z865⟩,⟨Z1184,(R u121 Z2942 121),Z4040,Z1184⟩,⟨(R u90 Z1537 90),Z3437,Z4124,(R u90 Z1537 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1603,Z3577,Z4149⟩,⟨Z500,Z2011,Z3875,Z500⟩,⟨(R Z964 u81 81),Z2663,(R Z3971 u14 14),(R Z964 u81 81)⟩,⟨(R u121 Z1277 121),(R u128 Z3200 128),Z4064,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u65 Z1698 65) 101),Z3619,(R u71 (R u65 Z126 65) 71)⟩,⟨Z599,(R Z2219 u123 123),Z3905,Z599⟩,⟨Z1020,(R u101 Z2745 101),Z3988,Z1020⟩,⟨Z1400,(R u128 Z3308 128),Z4086,Z1400⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1799,Z3674,(R u7 (R Z317 u5 5) 7)⟩,⟨Z764,Z2330,Z3934,Z764⟩,⟨(R u7 Z1135 7),Z2829,Z4009,(R u7 Z1135 7)⟩,⟨(R (R Z1473 u25 25) u61 61),Z3385,Z4104,(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u101 Z1890 101),Z3784,(R u74 (R u65 Z418 65) 74)⟩,⟨(R u90 Z901 90),(R Z2589 u122 122),Z3953,(R u90 Z901 90)⟩,⟨Z1195,(R u58 (R u57 Z2949 57) 58),Z4044,Z1195⟩,⟨(R u90 Z1544 90),Z3446,Z4131,(R u90 Z1544 90)⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z1623,Z3591,Z4156⟩,⟨Z519,Z2028,Z3883,Z519⟩,⟨Z974,Z2680,(R Z3975 u14 14),Z974⟩,⟨(R (R Z1363 u25 25) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4068,(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨Z158,Z1723,Z3647,Z158⟩,⟨(R Z647 u69 69),Z2252,Z3910,(R Z647 u69 69)⟩,⟨Z1025,Z2784,Z3993,Z1025⟩,⟨(R u90 Z1421 90),Z3321,Z4090,(R u90 Z1421 90)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1839 u44 44),Z3716,(R u71 Z331 71)⟩,⟨Z776,Z2388,(R Z3939 u14 14),Z776⟩,⟨(R u71 Z1163 71),Z2875,Z4013,(R u71 Z1163 71)⟩,⟨Z1500,Z3395,Z4108,Z1500⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R u101 (R Z1904 u69 69) 101),Z3803,(R u90 (R u74 Z472 74) 90)⟩,⟨(R u90 Z908 90),(R (R Z2615 u49 49) u59 59),Z3958,(R u90 Z908 90)⟩,⟨Z1200,(R u128 Z3096 128),Z4049,Z1200⟩,⟨Z1553,Z3508,Z4135,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1563,Z3524,Z4141⟩,⟨(R u90 (R u74 Z485 74) 90),(R u37 (R u7 Z1962 7) 37),Z3829,(R u90 (R u74 Z485 74) 90)⟩,⟨Z922,(R Z2644 u123 123),(R Z3964 u14 14),Z922⟩,⟨Z1221,(R u121 Z3137 121),Z4057,Z1221⟩⟩,⟨⟨Z88,(R Z1631 u64 64),Z3602,Z4163⟩,⟨Z546,(R (R (R Z2139 u10 10) u41 41) u44 44),Z3896,Z546⟩,⟨Z992,Z2690,Z3980,Z992⟩,⟨Z1375,(R u128 Z3295 128),Z4073,Z1375⟩⟩,⟨⟨Z183,Z1750,Z3656,Z183⟩,⟨(R u7 Z720 7),Z2271,Z3924,(R u7 Z720 7)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2806,Z3998,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u90 Z1431 90),Z3332,Z4096,(R u90 Z1431 90)⟩⟩,⟨⟨(R u7 Z341 7),Z1849,Z3756,(R u7 Z341 7)⟩,⟨(R u1 Z817 1),Z2444,Z3945,(R u1 Z817 1)⟩,⟨(R u71 Z1175 71),(R u121 Z2939 121),Z4036,(R u71 Z1175 71)⟩,⟨(R u90 Z1531 90),Z3433,Z4115,(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1591,Z3572,Z4146⟩,⟨Z496,(R u101 (R u71 Z1997 71) 101),Z3861,Z496⟩,⟨Z948,Z2651,(R Z3968 u14 14),Z948⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u128 Z3186 128),Z4061,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1666 1) 37),Z3616,Z4167⟩,⟨(R Z571 u44 44),Z2198,Z3900,(R Z571 u44 44)⟩,⟨Z996,(R (R Z2722 u49 49) u61 61),Z3985,Z996⟩,⟨(R Z1392 u123 123),(R u128 Z3302 128),Z4078,(R Z1392 u123 123)⟩⟩,⟨⟨Z263,Z1787,Z3665,Z263⟩,⟨(R u71 Z746 71),(R u101 Z2313 101),Z3930,(R u71 Z746 71)⟩,⟨Z1099,Z2817,Z4004,Z1099⟩,⟨Z1447,Z3353,Z4101,Z1447⟩⟩,⟨⟨Z387,Z1869,Z3762,Z387⟩,⟨Z876,(R u121 Z2516 121),Z3950,Z876⟩,⟨Z1187,(R u121 Z2943 121),Z4041,Z1187⟩,⟨(R u90 Z1538 90),Z3439,Z4128,(R u90 Z1538 90)⟩⟩⟩,⟨⟨⟨Z35,Z1604,Z3578,Z4151⟩,⟨Z503,Z2022,Z3880,Z503⟩,⟨(R Z966 u81 81),Z2666,(R Z3972 u14 14),(R Z966 u81 81)⟩,⟨(R u121 Z1280 121),(R Z3209 u122 122),Z4065,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1703 65) 101),Z3620,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z621 u5 5) u14 14),(R Z2220 u123 123),Z3906,(R (R Z621 u5 5) u14 14)⟩,⟨Z1021,Z2753,Z3990,Z1021⟩,⟨Z1402,(R u128 Z3309 128),Z4087,Z1402⟩⟩,⟨⟨(R u71 Z320 71),Z1813,Z3689,(R u71 Z320 71)⟩,⟨Z765,Z2340,Z3935,Z765⟩,⟨(R u7 Z1139 7),Z2856,Z4010,(R u7 Z1139 7)⟩,⟨Z1495,Z3386,Z4105,Z1495⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u101 Z1898 101),Z3787,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u90 Z904 90),(R Z2591 u122 122),Z3954,(R u90 Z904 90)⟩,⟨Z1196,(R u58 (R u57 Z2951 57) 58),Z4045,Z1196⟩,⟨(R u90 Z1545 90),Z3449,Z4132,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1627,Z3596,Z4157⟩,⟨Z531,Z2031,Z3884,Z531⟩,⟨Z976,Z2681,(R Z3976 u14 14),Z976⟩,⟨(R (R Z1364 u25 25) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4069,(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨Z159,Z1726,Z3651,Z159⟩,⟨(R u74 Z685 74),Z2257,Z3912,(R u74 Z685 74)⟩,⟨Z1028,Z2790,Z3994,Z1028⟩,⟨(R u90 Z1422 90),Z3322,Z4092,(R u90 Z1422 90)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1842 u44 44),Z3719,(R u71 (R Z333 u69 69) 71)⟩,⟨Z777,Z2392,Z3940,Z777⟩,⟨(R u71 Z1167 71),(R Z2881 u64 64),Z4015,(R u71 Z1167 71)⟩,⟨Z1502,Z3424,Z4109,Z1502⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R u37 Z1906 37),Z3822,(R u90 (R u74 Z476 74) 90)⟩,⟨(R u90 Z910 90),(R (R Z2616 u49 49) u59 59),Z3959,(R u90 Z910 90)⟩,⟨Z1201,(R u128 Z3097 128),Z4050,Z1201⟩,⟨Z1554,Z3510,Z4136,Z1554⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2375133 ok2375133)
