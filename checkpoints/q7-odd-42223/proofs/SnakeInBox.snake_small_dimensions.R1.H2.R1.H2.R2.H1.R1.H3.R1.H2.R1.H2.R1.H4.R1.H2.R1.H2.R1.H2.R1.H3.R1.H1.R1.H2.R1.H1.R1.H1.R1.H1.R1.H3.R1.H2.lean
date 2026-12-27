import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2292840 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 97926090784102505085681668) (lf 62129856929895) (lf 13892812828)) (node (lf 116560313417877) (lf 123709085524113) (lf 140754468700348) (lf 647232)) (node (lf 3288670217) (lf 8255168603) (lf 3408193) (lf 138554572243056)) (node (lf 532533) (lf 12986944728738600517664) (lf 3375473) (lf 532533))) (node (node (lf 110512261243017) (lf 128107132035269) (lf 13577312605488510992464) (lf 116559507521576)) (node (lf 50031738724379) (lf 121510599237829) (lf 141304358904033) (lf 16912449603)) (node (lf 59926672416781) (lf 68725987057693) (lf 3457357) (lf 59926672416781)) (node (lf 35738222026781) (lf 1603338648727093284) (lf 3187075) (lf 35738222026781))) (node (node (lf 1695889) (lf 14631420108) (lf 974899) (lf 11543543852)) (node (lf 8117288054694580748428) (lf 48934106603593) (lf 3522821) (lf 15034081376)) (node (lf 1450159) (lf 139103322218701) (lf 3473751) (lf 1450159)) (node (lf 68723570810909) (lf 7584161893) (lf 524295) (lf 68723570810909))) (node (node (lf 5570207763) (lf 1712335) (lf 8389615675) (lf 131953475846196)) (node (lf 123705863938201) (lf 119311441764505) (lf 3211559) (lf 14362132566)) (node (lf 132503030833297) (lf 69825498701855) (lf 3375461) (lf 132503030833297)) (node (lf 2089147) (lf 59930565189677) (lf 13892780056) (lf 2089147)))) (node (node (node (lf 78582687194285503361908741) (lf 1630279) (lf 62129856897071) (lf 10469802012)) (node (lf 10330573015638421438472) (lf 6107603027) (lf 69827243663455) (lf 15033172032)) (node (lf 127555161366664) (lf 14967070875) (lf 3522881) (lf 127555161366664)) (node (lf 532505) (lf 123710025212113) (lf 3482023) (lf 532505))) (node (node (lf 24740957888517) (lf 8560226109437932765320) (lf 132507192107241) (lf 11275124776)) (node (lf 1286173) (lf 120960776315028) (lf 141304291786976) (lf 117661166649416)) (node (lf 90673421238057828838834188) (lf 68725718491165) (lf 3342673) (lf 90673421238057828838834188)) (node (lf 68723570860085) (lf 13208400238713586106406) (lf 3416479) (lf 68723570860085))) (node (node (lf 5435957261) (lf 14027432133) (lf 1666398940255895602) (lf 139649520484396)) (node (lf 6375612447) (lf 5973401673) (lf 3326217) (lf 16107823216)) (node (lf 62126769446959) (lf 121510330736797) (lf 3244381) (lf 62126769446959)) (node (lf 139100906021045) (lf 7047258153) (lf 15033171975) (lf 139100906021045))) (node (node (lf 46731190509587) (lf 1712209) (lf 8255266875) (lf 12482797626)) (node (lf 123156108116112) (lf 123709622493385) (lf 3326251) (lf 15033204832)) (node (lf 3557187603) (lf 105785658223678075989245982) (lf 3506533) (lf 3557187603)) (node (lf 4362575921) (lf 68727060930605) (lf 10201366552) (lf 4362575921)))) (node (node (node (lf 1122313) (lf 14362984647) (lf 69826438291503) (lf 139648446742556)) (node (lf 10805780617) (lf 6107586579) (lf 1720444884832075870) (lf 16912449600)) (node (lf 1342130966160048171) (lf 68725987057755) (lf 3227973) (lf 1342130966160048171)) (node (lf 11584825526706189451290) (lf 9445746397716005191840) (lf 3252619) (lf 11584825526706189451290))) (node (node (lf 112711552966797) (lf 647245) (lf 141303419314353) (lf 98967589650476)) (node (lf 85837127663781805736280076) (lf 103367511432038939215151174) (lf 3227907) (lf 131954818023496)) (node (lf 129754184654988) (lf 139103322218715) (lf 3391829) (lf 129754184654988)) (node (lf 35738221977645) (lf 7047274597) (lf 3539325) (lf 35738221977645))) (node (node (lf 11879456905) (lf 13758931085) (lf 8523800679) (lf 109963242962996)) (node (lf 53330676293663) (lf 53332287332377) (lf 3260687) (lf 123159530176596)) (node (lf 62125695672337) (lf 9298167940976811344028) (lf 3277151) (lf 62125695672337)) (node (lf 103915996946589) (lf 15638003880) (lf 92369177608216) (lf 103915996946589))) (node (node (lf 46731190509573) (lf 53331750363153) (lf 1711436586065690684) (lf 117660227125306)) (node (lf 55528894341157) (lf 1008925627905638600) (lf 3424565) (lf 139653010145376)) (node (lf 33538661720085) (lf 140202699612375) (lf 3424615) (lf 33538661720085)) (node (lf 581699) (lf 139104396091597) (lf 139648178307096) (lf 581699)))) (node (node (node (lf 79791760605864921497911300) (lf 99135754527527676485877828) (lf 1974385) (lf 11274813480)) (node (lf 1269787) (lf 12544200349672429731908) (lf 17114718431) (lf 14362001475)) (node (lf 33538393350181) (lf 68725987057749) (lf 3195211) (lf 33538393350181)) (node (lf 12617998490) (lf 57731139018789) (lf 3449251) (lf 12617998490))) (node (node (lf 647199) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 13892943916)) (node (lf 88521223348365) (lf 14967054551) (lf 3350935) (lf 14228774996)) (node (lf 7449485359) (lf 139103053766813) (lf 3539285) (lf 7449485359)) (node (lf 68723839311917) (lf 62129454243913) (lf 3441023) (lf 68723839311917))) (node (node (lf 14027202705) (lf 663631) (lf 206716105719896) (lf 117659824472116)) (node (lf 53330676293657) (lf 6510288921) (lf 3391773) (lf 138552693194836)) (node (lf 132503030849709) (lf 53332690034775) (lf 3408225) (lf 132503030849709)) (node (lf 851282596235411612) (lf 13355992209000642732074) (lf 10201071640) (lf 851282596235411612))) (node (node (lf 117110136316053) (lf 101553901350691461298487312) (lf 141304224653501) (lf 138550948364346)) (node (lf 1324114368224616454) (lf 6241869907) (lf 3309881) (lf 17046683748)) (node (lf 12617949332) (lf 53332555800657) (lf 3441003) (lf 12617949332)) (node (lf 55531042054213) (lf 138554573168844) (lf 102265050841116) (lf 55531042054213))))) (node (node (node (node (lf 4630585349) (lf 117111747322053) (lf 69826572574827) (lf 116558702215196)) (node (lf 1761433) (lf 132505178546321) (lf 1153060608667254972) (lf 1695808)) (node (lf 11812544648) (lf 6376087579) (lf 3440961) (lf 139654083887216)) (node (lf 434217) (lf 12986944728738332016672) (lf 3408241) (lf 434217))) (node (node (lf 109961364504713) (lf 128107668971721) (lf 13577312605488510992432) (lf 117659019165736)) (node (lf 120409073885339) (lf 121510330671253) (lf 141304224686305) (lf 17046683715)) (node (lf 59927477723173) (lf 68725718556749) (lf 3178833) (lf 59927477723173)) (node (lf 68723839311931) (lf 13134568226422339960868) (lf 3219847) (lf 68723839311931))) (node (node (lf 1695919) (lf 5436448837) (lf 1007699) (lf 11543560236)) (node (lf 8117414157133615939732) (lf 5973401685) (lf 3547567) (lf 819279)) (node (lf 1958063) (lf 123709890863261) (lf 3490135) (lf 1958063)) (node (lf 68723570745373) (lf 62129454227529) (lf 13422362631) (lf 68723570745373))) (node (node (lf 1220629) (lf 1695943) (lf 8523833451) (lf 138550545711156)) (node (lf 123705863938193) (lf 123709622509769) (lf 3227943) (lf 131955757547606)) (node (lf 132503030800529) (lf 69825364451415) (lf 3391845) (lf 132503030800529)) (node (lf 17114292399) (lf 68726792478765) (lf 116558433779736) (lf 17114292399)))) (node (node (node (lf 73735) (lf 56630687899719) (lf 69826572574767) (lf 10469818396)) (node (lf 10805780629) (lf 5704933395) (lf 14093884496544902529118) (lf 819264)) (node (lf 127555161366664) (lf 122060556427418) (lf 3547567) (lf 127555161366664)) (node (lf 335897) (lf 123710025212065) (lf 3359091) (lf 335897))) (node (node (lf 42334217805837) (lf 8560262138234951729288) (lf 132507192107217) (lf 131952670539816)) (node (lf 51129237020685) (lf 118761551593620) (lf 141304157569248) (lf 123158724870216)) (node (lf 90673421238059478307602444) (lf 105181121531399715726917660) (lf 3227987) (lf 90673421238059478307602444)) (node (lf 33539064438813) (lf 13208400242012120989734) (lf 3441021) (lf 33539064438813))) (node (node (lf 5435957257) (lf 15906513101) (lf 1040503) (lf 102266661453876)) (node (lf 6375596059) (lf 5973401625) (lf 3162383) (lf 16913129596)) (node (lf 62125695672361) (lf 139103053717661) (lf 3277149) (lf 62125695672361)) (node (lf 103916399599773) (lf 7584161865) (lf 819207) (lf 103916399599773))) (node (node (lf 15944596496389) (lf 53331750395977) (lf 8255135803) (lf 109963645616186)) (node (lf 55528357437477) (lf 123709622493337) (lf 3522861) (lf 15033221216)) (node (lf 3959840787) (lf 123710025195735) (lf 3539301) (lf 3959840787)) (node (lf 4362575905) (lf 68726792429645) (lf 10201382936) (lf 4362575905)))) (node (node (node (lf 40133852209157) (lf 1646665) (lf 110621361578709332567638062) (lf 94569274638376)) (node (lf 14563877001) (lf 102157552558725185994768402) (lf 1720444884563640414) (lf 17046683712)) (node (lf 1417261) (lf 53332555816989) (lf 3211591) (lf 1417261)) (node (lf 11585104750433446281258) (lf 9445746397716005126304) (lf 3375481) (lf 11585104750433446281258))) (node (node (lf 112160656195725) (lf 745551) (lf 9445818464107210014928) (lf 102266124582956)) (node (lf 85837127663781805736230924) (lf 12618104422856315822162) (lf 3252619) (lf 138551887888456)) (node (lf 1062952877965025420) (lf 123709890977949) (lf 3424597) (lf 1062952877965025420)) (node (lf 35738221977629) (lf 57731273498697) (lf 3359103) (lf 35738221977629))) (node (node (lf 14026940553) (lf 15906611405) (lf 8523800663) (lf 12080242740)) (node (lf 53328528777241) (lf 5973385289) (lf 3293455) (lf 14227898452)) (node (lf 62126769446953) (lf 9298154428528259072156) (lf 3318163) (lf 62126769446953)) (node (lf 139100905971885) (lf 7315742763) (lf 94568200896536) (lf 139100905971885))) (node (node (lf 46732801187861) (lf 62128917192721) (lf 1711436586065559612) (lf 123157785346106)) (node (lf 55528357404677) (lf 1008925627905540248) (lf 3473717) (lf 835684)) (node (lf 11363464594523139899412) (lf 1144036915530088654) (lf 3457383) (lf 11363464594523139899412)) (node (lf 680003) (lf 139104396091565) (lf 92369446043676) (lf 680003)))) (node (node (node (lf 92919001391241) (lf 99135754527523827993837576) (lf 62129856946257) (lf 109962437656616)) (node (lf 17044376608787) (lf 12544200349672429731860) (lf 140754603065566) (lf 15033172035)) (node (lf 26941055082509) (lf 53332555767837) (lf 3244363) (lf 26941055082509)) (node (lf 1548349) (lf 1603340847951945796) (lf 3473785) (lf 1548349))) (node (node (lf 647215) (lf 1695949) (lf 9445818463007429755056) (lf 116559775957036)) (node (lf 103914654638229) (lf 122060287959238) (lf 3416479) (lf 14362001487)) (node (lf 7449468971) (lf 123709890928845) (lf 3359063) (lf 7449468971)) (node (lf 68723839311901) (lf 62129454243881) (lf 3473791) (lf 68723839311901))) (node (node (lf 7674638256168252833928) (lf 647239) (lf 8523849851) (lf 123157382692916)) (node (lf 53330676293649) (lf 5973286937) (lf 3440925) (lf 139652204838996)) (node (lf 132503030849705) (lf 69825498701915) (lf 3440993) (lf 132503030849705)) (node (lf 1135011022429913244) (lf 1941613) (lf 10201096216) (lf 1135011022429913244))) (node (node (lf 117110136348821) (lf 123709085556937) (lf 141304224522429) (lf 139650460008506)) (node (lf 1384489) (lf 8255152219) (lf 3359035) (lf 16107044966)) (node (lf 1482900) (lf 53332555735073) (lf 3211631) (lf 1482900)) (node (lf 55530236715013) (lf 131957301805228) (lf 10469507100) (lf 55530236715013))))) (node (node (node (node (lf 4630683653) (lf 13691846853) (lf 62129856929839) (lf 117658213859356)) (node (lf 1753240) (lf 132506252353681) (lf 139104060407996) (lf 14227767360)) (node (lf 15570698409) (lf 104576584825608357357961242) (lf 3473729) (lf 139654889193596)) (node (lf 434201) (lf 12986944727638820388896) (lf 3441009) (lf 434201))) (node (node (lf 1155085) (lf 8560262142083443769540) (lf 13577312605488242360368) (lf 123156577386536)) (node (lf 12483526811) (lf 120960776315076) (lf 141304291885296) (lf 13893173320)) (node (lf 59926403915789) (lf 51132995575837) (lf 3211601) (lf 59926403915789)) (node (lf 33539064504365) (lf 13208400242012188368966) (lf 3375485) (lf 33539064504365))) (node (node (lf 13825851536) (lf 6241755205) (lf 1007667) (lf 131952938975276)) (node (lf 8117414157133615939724) (lf 53332287348809) (lf 3211529) (lf 1695844)) (node (lf 1450033) (lf 139103322218653) (lf 3359067) (lf 1450033)) (node (lf 103916399665325) (lf 62129454227497) (lf 14227767303) (lf 103916399665325))) (node (node (lf 15944596496403) (lf 1827023) (lf 8523833435) (lf 139650057355316)) (node (lf 123705863905425) (lf 123709622509721) (lf 3309863) (lf 138552827412566)) (node (lf 1080961229026328720) (lf 69825364418591) (lf 3424613) (lf 1080961229026328720)) (node (lf 2089135) (lf 68727060930661) (lf 117657945423896) (lf 2089135)))) (node (node (node (lf 319495) (lf 98530627489893313900199942) (lf 69826438324327) (lf 131951865233436)) (node (lf 10268876937) (lf 6107619411) (lf 1720444884832141422) (lf 835648)) (node (lf 32438747504683) (lf 1810525) (lf 3178821) (lf 32438747504683)) (node (lf 1405158271601672216) (lf 9445746397716005191888) (lf 3391859) (lf 1405158271601672216))) (node (node (lf 95118293082253) (lf 8560262142083443769480) (lf 141303419347177) (lf 138549740404776)) (node (lf 85835946946058649289785356) (lf 120960574849172) (lf 3162371) (lf 13422592072)) (node (lf 103365905588364) (lf 105181121517887267174711324) (lf 3277139) (lf 103365905588364)) (node (lf 68723570860077) (lf 1908841) (lf 3473789) (lf 68723570860077))) (node (node (lf 5436219409) (lf 14832738501) (lf 974951) (lf 12080119860)) (node (lf 1318945) (lf 53332287332425) (lf 3211535) (lf 17047347326)) (node (lf 35737416605713) (lf 139103053652125) (lf 3211615) (lf 35737416605713)) (node (lf 139100906021037) (lf 132506789159081) (lf 17046683655) (lf 139100906021037))) (node (node (lf 46731190542357) (lf 62128917192781) (lf 2072701) (lf 13893058618)) (node (lf 55528894308389) (lf 119311307448473) (lf 3440943) (lf 131956428636256)) (node (lf 1482805) (lf 140202833862875) (lf 3359079) (lf 1482805)) (node (lf 1441187618913386528) (lf 68726792429613) (lf 131951596797976) (lf 1441187618913386528)))) (node (node (node (lf 40134925950981) (lf 44535120453701) (lf 140203907735727) (lf 98967321215016)) (node (lf 88520954912905) (lf 1744981) (lf 17249067247) (lf 13422362691)) (node (lf 26941055131685) (lf 51133398294557) (lf 3457353) (lf 26941055131685)) (node (lf 11585104750433446281242) (lf 9445746397715736690848) (lf 3408249) (lf 11585104750433446281242))) (node (node (lf 112161730035853) (lf 876623) (lf 8892402629997261095088) (lf 11543248940)) (node (lf 103914654638235) (lf 12618104419557713788998) (lf 3285391) (lf 139651399532616)) (node (lf 129754989961356) (lf 139103053766869) (lf 3473749) (lf 129754989961356)) (node (lf 68723839311925) (lf 57731273498665) (lf 3383707) (lf 68723839311925))) (node (node (lf 11879587985) (lf 14832738445) (lf 7986798679) (lf 13893009460)) (node (lf 35736342732817) (lf 5973385241) (lf 3326223) (lf 14227914836)) (node (lf 91882494582086001678942224) (lf 9298167940976408625308) (lf 3342687) (lf 91882494582086001678942224)) (node (lf 139100905971869) (lf 8255299691) (lf 98966247473176) (lf 139100905971869))) (node (node (lf 99516339658901) (lf 101553310987325458780586000) (lf 14020088513050138345532) (lf 12483067962)) (node (lf 55528894275589) (lf 1794139) (lf 3506485) (lf 16107044964)) (node (lf 12617949332) (lf 1843297) (lf 3506535) (lf 12617949332)) (node (lf 1613893) (lf 132507057627309) (lf 94568469331996) (lf 1613893)))) (node (node (node (lf 110511187435657) (lf 99135754527527676485861384) (lf 62129856913489) (lf 11274936360)) (node (lf 32437673631771) (lf 12544182333624451366932) (lf 141304359002353) (lf 819267)) (node (lf 59926672416805) (lf 68725987057741) (lf 3260747) (lf 59926672416805)) (node (lf 35738222026805) (lf 1603340847951945764) (lf 3506553) (lf 35738222026805))) (node (node (lf 9961593105864873607174) (lf 1794253) (lf 1007735) (lf 117659287601196)) (node (lf 121508719763613) (lf 1777753) (lf 3449251) (lf 14362992726)) (node (lf 7449468967) (lf 139103322218709) (lf 3408215) (lf 7449468967)) (node (lf 33538661785629) (lf 7047274569) (lf 10200743943) (lf 33538661785629))) (node (node (lf 1812111379) (lf 778319) (lf 8389615723) (lf 12080414772)) (node (lf 87045020344130017658339344) (lf 123709622509781) (lf 3522845) (lf 123159664394326)) (node (lf 97318390276241) (lf 53332690034719) (lf 3490145) (lf 97318390276241)) (node (lf 1135011022429847708) (lf 62129722712165) (lf 109961363914776) (lf 1135011022429847708))) (node (node (lf 98966516727957) (lf 132506252353741) (lf 140754468831452) (lf 548928)) (node (lf 2751782949) (lf 6241869851) (lf 3350935) (lf 16912449638)) (node (lf 12617949332) (lf 53332287299617) (lf 3285391) (lf 12617949332)) (node (lf 55531042086981) (lf 138554371571884) (lf 10469531676) (lf 55531042086981))))) (node (node (node (node (lf 4630814725) (lf 14228750533) (lf 69826572574823) (lf 123155772080156)) (node (lf 1253401) (lf 5839167571) (lf 2089087) (lf 14362001472)) (node (lf 15570641032) (lf 14967087323) (lf 3506497) (lf 15570641032)) (node (lf 532521) (lf 123710025212121) (lf 3457393) (lf 532521))) (node (node (lf 24740957921293) (lf 7969930299079227113608) (lf 13577312604388730732592) (lf 11275108392)) (node (lf 14631256219) (lf 990910679573102740) (lf 141304291885280) (lf 116561655005256)) (node (lf 90673421238059478307651620) (lf 68725718556701) (lf 3244369) (lf 90673421238059478307651620)) (node (lf 33539064504349) (lf 13208400242012188368934) (lf 3391869) (lf 33539064504349))) (node (node (lf 1187857) (lf 100344827939109294114897932) (lf 679987) (lf 138550008840236)) (node (lf 8117414157133615890572) (lf 6510288983) (lf 3293449) (lf 1695846)) (node (lf 35737416622125) (lf 139103053717709) (lf 3195229) (lf 35737416622125)) (node (lf 103916399665309) (lf 7047258185) (lf 14362001415) (lf 103916399665309))) (node (node (lf 46730922074131) (lf 1958095) (lf 8523833403) (lf 12482773050)) (node (lf 88521156264080) (lf 119311441666201) (lf 3326247) (lf 139652339056726)) (node (lf 3959857203) (lf 105785658228184424664121374) (lf 3457381) (lf 3959857203)) (node (lf 17047175342) (lf 62129722662957) (lf 123155503644696) (lf 17047175342)))) (node (node (node (lf 581639) (lf 13826064583) (lf 69826438324271) (lf 138548935098396)) (node (lf 14563877013) (lf 5839151123) (lf 1720444884832141406) (lf 16107044928)) (node (lf 58827831877675) (lf 53332555817045) (lf 3195205) (lf 58827831877675)) (node (lf 1531963) (lf 8302034753247350751392) (lf 3424627) (lf 1531963))) (node (node (lf 112711552868493) (lf 8560262142083443753096) (lf 132507057660081) (lf 139649252048936)) (node (lf 85837127663781805736280084) (lf 1761367) (lf 3195139) (lf 13422608456)) (node (lf 129754989985965) (lf 123709890978005) (lf 3375445) (lf 129754989985965)) (node (lf 68723570860061) (lf 62129454243941) (lf 3506557) (lf 68723570860061))) (node (node (lf 10805715081) (lf 15906480325) (lf 974935) (lf 12080144436)) (node (lf 35736342749213) (lf 6510288981) (lf 3244303) (lf 117661971955796)) (node (lf 62126769446957) (lf 9298167940976811344076) (lf 3244383) (lf 62126769446957)) (node (lf 139100906021021) (lf 16108036296) (lf 85772107743256) (lf 139100906021021))) (node (node (lf 46732801155093) (lf 62128917192777) (lf 1711436586065690716) (lf 116560715481146)) (node (lf 55528088969221) (lf 123709622395033) (lf 3309873) (lf 138553498501216)) (node (lf 3557072917) (lf 140202833862871) (lf 3408231) (lf 3557072917)) (node (lf 565315) (lf 59930162339885) (lf 138548666662936) (lf 565315)))) (node (node (node (lf 79790579942186610048679940) (lf 57729796874309) (lf 139654017433774) (lf 102265856147496)) (node (lf 972865490711117960) (lf 48933972369477) (lf 17249067231) (lf 14227767363)) (node (lf 59926403964965) (lf 68725718605853) (lf 3490121) (lf 59926403964965)) (node (lf 11585104750433446215706) (lf 9445746396616225063072) (lf 3424633) (lf 11585104750433446215706))) (node (node (lf 647185) (lf 876635) (lf 9445818464107209818288) (lf 109962706092076)) (node (lf 86322065875085) (lf 12618104422856315822150) (lf 3293443) (lf 14227767375)) (node (lf 1433647) (lf 121510733455517) (lf 3490133) (lf 1433647)) (node (lf 35738221912093) (lf 7584161895) (lf 3408255) (lf 35738221912093))) (node (node (lf 14027071633) (lf 15906480269) (lf 860249) (lf 116560312827956)) (node (lf 53330676293661) (lf 6510288969) (lf 3522841) (lf 131955623329876)) (node (lf 97318524526761) (lf 1826911) (lf 3375457) (lf 97318524526761)) (node (lf 139100905906333) (lf 7449960491) (lf 102264782405656) (lf 139100905906333))) (node (node (lf 117108525703317) (lf 101553901283135817486237712) (lf 1711436585126035516) (lf 131953878499386)) (node (lf 1324083581899038726) (lf 6376104027) (lf 3522869) (lf 16912449636)) (node (lf 1540277) (lf 53332689952801) (lf 3359083) (lf 1540277)) (node (lf 55530505183301) (lf 139104127393965) (lf 98966515908636) (lf 55530505183301)))) (node (node (node (lf 110512261177481) (lf 128106595147913) (lf 62129856716849) (lf 13892911144)) (node (lf 32437539397651) (lf 12544200349672429617172) (lf 141304359002337) (lf 16107044931)) (node (lf 59927477755949) (lf 53332555702301) (lf 3342667) (lf 59927477755949)) (node (lf 35738222026797) (lf 13134568226422339960868) (lf 3539321) (lf 35738222026797))) (node (node (lf 1433745) (lf 1794255) (lf 974931) (lf 123156845821996)) (node (lf 121506572181645) (lf 53332287348821) (lf 3514795) (lf 15033172047)) (node (lf 11142328842871013457958) (lf 123709890928797) (lf 3424599) (lf 11142328842871013457958)) (node (lf 68723570810925) (lf 7047274537) (lf 11274616839) (lf 68723570810925))) (node (node (lf 3422724115) (lf 909391) (lf 8389615707) (lf 12080431156)) (node (lf 88521223381137) (lf 119311441764553) (lf 3178785) (lf 14362116182)) (node (lf 132503030833321) (lf 69825498701911) (lf 3514795) (lf 132503030833321)) (node (lf 1532079) (lf 68726792478821) (lf 10201194520) (lf 1532079))) (node (node (lf 116558702772373) (lf 132506252353737) (lf 140754468831420) (lf 13422362688)) (node (lf 22542605918217) (lf 6376087635) (lf 3375425) (lf 17046683750)) (node (lf 4362510377) (lf 12986944728738600517712) (lf 3309935) (lf 4362510377)) (node (lf 55531042021381) (lf 1957999) (lf 109961632350236) (lf 55531042021381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1e1e083b10df5 0x1c1c37983b70de9 0x1b3c16386d08e13 0xb1c16c85e48e17) (w 0x1b7416486aa8e1b 0xb1c16b86a88e1f 0xc7c1c2470f8e1e 0x72c099471184da)) (q (w 0x1c562d485948e27 0x118423847178b4e 0x12f625e84f08e33 0x8e425885910a35) (w 0x18c0be44f18002 0x1c762d485308e37 0x142238fc3b10d59 0x60433f45098986))) (q (q (w 0x1c8e2c485668e43 0x1c961ce84f389e6 0x12c600084b30961 0xf425785a30999) (w 0x27c04e84b38002 0x2be05980af0052 0x5ea393c0830d51 0x16d42b6472980c6)) (q (w 0x1cb6052830a8e57 0x40a397c01b0215 0x1cce0b187318036 0x177239ac07902f5) (w 0x16a42d347378312 0x14da39dc5010e73 0x1d40bd44bf897e 0x1cf60fa829c8a6f)))) (q (q (q (w 0x12e601e84b909a9 0x5f226ac1c702f9 0x162c224473f80f6 0x1d0e07280448e83) (w 0x13d23a2c32708e5 0xb2c3544747897e 0xd0c19982408e93 0x16e42cc853e8667)) (q (w 0xd2c242453f8566 0x1d3620384228e97 0x16ca3a7c5990b2d 0x35c1c047518b6a) (w 0x16642b847538636 0x1d563a885808ae3 0x15623abc7390b05 0xe042d387598b52))) (q (q (w 0x15762af855c8eb7 0x12023aec33d0551 0x7d4155475f8696 0x13342d185188ec3) (w 0x155a3b1c03d0472 0x127c34445578ea2 0x1d9e2cc85648ecb 0x8b23b4c2ed0455)) (q (w 0xa1c224476b84fe 0x1dbe38e85948edb 0x1dc631a815f0d1d 0xa7a3acc7590a61) (w 0xa723b9c31b059e 0x1dde1618775850e 0x8b41158249040d 0x9262d485628457))))) (q (q (q (q (w 0x1c542b145838b06 0x1c5626184dc8ac7 0x1de613082630459 0x14d23bdc1410089) (w 0xca3bec5670b12 0xce096812f04ae 0x40a12bc3b10741 0x16242d6477f82ae)) (q (w 0x1e0e23084728f03 0x1e1622d83ed08e1 0x12ec3c3c59508b1 0x1e260e981768977) (w 0x1e2e127824d08f9 0x57c085478d840e 0x1e4612682068f1f 0x13623c9c19b02ed))) (q (q (w 0x1d1c0b944d98b52 0x6c40da86468e8f 0x1e5e1e681088f2b 0x18ca3ccc7510b49) (w 0xaa23cdc1b1033a 0x504081479d8696 0x1e860ea81768f3f 0x12023d1c07b02f5)) (q (w 0x1d40bc47a583aa 0x1ea60ab80448f4f 0x9023d5c35f091d 0x1dc3ce47ad8146) (w 0x1ebe1d684588f3b 0x5e23d8c3cd020d 0x67c33c47b383aa 0x1ede05181988f6b)))) (q (q (q (w 0x1123dcc3db08f9 0x146411c47bb83be 0x1ef60bb85d48a33 0x14ca3d9c0750f65) (w 0x1f062d587bf8b32 0x11062208445091d 0x12423e1c4670325 0xa72248c493087a)) (q (w 0x12c10c4493888e 0xa1c159404b8436 0x1f1e22d84708f8b 0x12423e4c273084d) (w 0x18223e5c40706be 0x56c02247cd8762 0x1f3e38b847082b7 0x1f461e083e508b2))) (q (q (w 0xab23e9c5b50a75 0x1e6423947d5866a 0x116c1af8319091e 0x12d428e47d788a6) (w 0xf3421d44b58472 0x1f660fc829e8a3b 0x1f623bac1f90ee9 0x1f6e18d87d9859a)) (q (w 0xf0c1d147dd80e6 0x16d42c543a383f2 0x115414e876d0a5e 0x146c11c458b850e) (w 0x1db63b7829a8a37 0x11643b7c5630739 0x1f8628481ec8fbf 0xf429185a10995)))))) (q (q (q (q (q (w 0x13ce27981728fc7 0xf23f2c20b0749 0x130c26b44cd899a 0x135e1f284708987) (w 0x10da2b3c7810acd 0xe6a3c0c3a507fe 0x82c1d447e78ace 0x1d5e3ab84268fd3)) (q (w 0x11d43e0c7c10535 0x1fb60e881768fd7 0xa6a3f7c1f90735 0x100427847f18886) (w 0xa743be839a8fe7 0x1fd614382c103f2 0x11d43fbc5670739 0x68c38c47f9888a))) (q (q (w 0x1ff60d487828ff7 0x8e23ffc3350615 0xc8423948018a3e 0x254011480388c2) (w 0x16642c24095809e 0xf0422c48058b2e 0x1442404c44f100f 0x12b400045118b22)) (q (w 0x113c22c44ad8b42 0x203622d848e9017 0xd6614683590561 0x203e0b381a902e5) (w 0x58c408c01f0211 0x20561f6868a9027 0xd461aa823d06a1 0xad21aac44d08b1)))) (q (q (q (w 0x10fc14d4817850e 0x16a42ca845902de 0x16ac2cc85330b4e 0x11cc221829882df) (w 0x16642d485ab0a62 0x1a32298c5970b2a 0x15941ce85338762 0xfb423b85ab0b32)) (q (w 0xc340df868b01e2 0x206600d805a8acb 0x1a3240dc7d30b25 0x20c343481d889a) (w 0x112410c2c3103f 0xe54142882383ca 0x16d429d82b306ae 0x1a1c143829b0a5e))) (q (q (w 0x1a0c04b80630106 0x20960c186188a77 0x1b8a413c4070919 0x20c31148298106) (w 0x17ac1d885e89057 0x12ec2d3482d88b2 0x20be143829a8977 0x1a34418c3b10d15)) (q (w 0x8ec11f834e9067 0xb3c16186dc869f 0xb3c16a85e6906b 0x13462be84d0906f) (w 0xd4a2bec081012d 0x11ca41cc23b047e 0x9841ca483b88b6 0x168426f483d84ca))))) (q (q (q (q (w 0x37601e80dd0996 0x137e1b283630ec5 0x1a2c346853306a9 0x1ff42d385a90b2a) (w 0xb3c18681e10cce 0xb438943558d12 0x72c016812c8a67 0x1dc441fc7bb0e27)) (q (w 0xd3c2b281830c32 0x1162420c46d052a 0x169c2d485951066 0x112c42086670ffa) (w 0xb3c18683550d26 0x57438943558d12 0xd3c0c186190f76 0x11621a7c46d052a))) (q (q (w 0x1a34389c44d076e 0x1ff42d385a90b2a 0xb3c1aa834f0cce 0x1bd21a7c30d0d12) (w 0xf34082435581da 0x210638b846e9067 0xf3422c82d30cfd 0x8404b4843875a)) (q (w 0xd3c3418332908b 0xd3e04186bc8667 0x1a32085c8430215 0x6c085868f080e) (w 0x18640c285d90896 0x16cc2ca848d0306 0x16942d385b50b52 0x11422d844b08e6)))) (q (q (q (w 0xc340f081df0d26 0x70423682951072 0xe92085c3330bf6 0xa6c29785b50ada) (w 0xef4143820b07fe 0xb9433f86870936 0x14ec346838705de 0x17ec039830d0942)) (q (w 0xd44410801b103a 0xd4623682950666 0x1a2a29dc5950f5d 0xd44347856d8fa2) (w 0x70401f81e71042 0x42c33384610bf6 0x76c0198333103a 0x42c236833302da))) (q (q (w 0x2cc012812c86a3 0x1ff42d8850b09ba 0x2092012c1c1019a 0x6142ec802506a2) (w 0x5b4085866703b6 0x17ec039846d061a 0x57402240258666 0xccc23682951072)) (q (w 0x9641280250282 0x15f2085c7c108e5 0xb542f241db8036 0xd5c15d43338586) (w 0x206412a803486a3 0x1594012863484ab 0x13763a88592804b 0xb4c1cb82810cfd))))))) (q (q (q (q (q (q (w 0x5640224565857a 0x16d43a0415982c2 0x3141fa87ac82c3 0x77c022802d0a66) (w 0x1f5c40f40c58396 0x1162299c1e10d26 0x19fc2ca857d877a 0x169c34682ef0b52)) (q (w 0x116c239882103b6 0x7840ef8693008a 0x17ec1938683052a 0x18642998689103a) (w 0x3142fd81c10306 0x316341802502da 0x1120edc683107d 0x7840ef84a50aca))) (q (q (w 0x14ce16786890d06 0x14cc349845b0ad9 0x2074347846d03c2 0x3140ed85fb0382) (w 0x37c3dd40c5804a 0xeb421c868e83b7 0xe1422c83ff083a 0x16cc2ac8595091a)) (q (w 0x16942d385b50b52 0x15c22d844b08e6 0x7840748693094e 0x3a634480cd08da) (w 0x3a2299c53108b1 0x17ec1938689059e 0x1d0a074c68303b6 0x17ec0e080e903be)))) (q (q (q (w 0x31634180c503b6 0x13a4246813b0221 0x147c41184fd0d26 0xf4c0988239005a) (w 0x16ac0c9847107b6 0x16d42cc84fb0b66 0x19f408985930b2e 0x11840b386830d02)) (q (w 0x41430c40e98352 0x3a2088c3ad0306 0x13ec0b3819505fa 0x11cc19185930b6a) (w 0x6a42cb85990b56 0x2074088845908c2 0x5ba074c0c50cce 0x142c27b880f0222))) (q (q (w 0xc9c03987fd0b62 0x31433380e90bf6 0x6142ec40c59042 0x2092062c0c501d3) (w 0x504341804502ba 0x1543bd40c5818a 0x5062da84fa8223 0x20b7c38f0d81)) (q (w 0x134401e41db895e 0xbf61cc85e88473 0x5ba191c0830dcd 0x105a0b7c26504c2) (w 0x9941b943d384ce 0x105e41a870a86e7 0x9d213cc25904f1 0x3c106427584b2))))) (q (q (q (q (w 0x5e0058016841b 0x802005c00b0031 0x9741b3401983de 0xd9e12e83688403) (w 0x104a13bc25904ed 0x7cc149436984be 0x3e600680f88527 0xe7207bc00d01ed)) (q (w 0xf3440944138762 0x1346163880a895f 0x2057c1ab015d 0x13040044001896e) (w 0x12de267803c8013 0xf2260c4cb0079 0x13b409f403d89a6 0x91e2908246827f))) (q (q (w 0xa4a265c52d0525 0x151418242938a56 0x133e2bb83d8860b 0x11221ecc57907b1) (w 0x163c22444d38b1a 0xc162da83048893 0x1452267c5b5099d 0x16242b944e98b12)) (q (w 0x13de2c4858689db 0x145a123c589048d 0x157c2a144fb8abe 0x134e2d484d28a2b) (w 0x13aa224c5990891 0x142c00444eb8a16 0x13062d084c08013 0x151a285c5a30a1d)))) (q (q (q (w 0x168c0ed450f8b46 0x145e2d1851883b7 0xa4a271c59109c5 0x154c26342938b22) (w 0x62a98000898f 0x132201ec5530079 0x13f427344c989fa 0x96c0f8820c89cf)) (q (w 0x83e131820e841b 0x16a108c2630421 0x1792131c01d0506 0x177227ec2c905b6) (w 0x1af227ec4fd0e92 0xb5c3604519858e 0x1464360451f8d4a 0x1b0416c85e08a33))) (q (q (w 0x6c0ae81028a43 0x14b60ef80450a57 0x18ca2a1c15d0f51 0x17e22a2c1a1036e) (w 0x15162a285f5033e 0xe722a3c14f084d 0x434259455381d6 0x12ce3a8848c821b)) (q (w 0xe8a136c26d0ec5 0xa2c14d43a387ce 0xdde1bb84268abf 0x15961ad83610ec5) (w 0x209a2b9c3f30905 0x114c3d5457788a2 0x161e23385768af3 0xa6a2c4c4670af1)))))) (q (q (q (q (q (w 0xb46168806d0636 0xe822c1c5830845 0x1c8c1d0458d8ad6 0x1a0c120458f8a6a) (w 0x165e3aa84228b23 0x122a1eec3dd0739 0x1f122ccc40708a2 0x3d41d045a18fa6)) (q (w 0x119c1b0848e81eb 0x326064848e8b47 0xa24187835b0609 0xa2417b829a8b4f) (w 0x1a4c24e868e8b53 0x7cc0f7829c8b67 0xc542d483048b6b 0xcaa182c2890142))) (q (q (w 0xa72195c4b50a96 0x17d22a5c29b048a 0x1092385c1d303aa 0x1bb2212c25904be) (w 0x1bc23a0c49f093a 0x1d063a087030946 0x5f23a4c7650d25 0xd741c047558336)) (q (w 0x1dee0ea85fa8ecb 0x16a414d854b0655 0x5ac14584d28657 0x16a622787c489a7) (w 0xfdc3d4c6c90481 0xfc434747ab87e6 0x1ae412047ad8b22 0x1ff636582408f5f)))) (q (q (q (w 0x109c09e87e304e9 0x5ac25847e38846 0x203e3e982b49017 0x1d8a409c4010749) (w 0x172e361869d0b96 0x1b4a34ec0630e79 0x7bc14c46c387ca 0xb6c353473d83e6)) (q (w 0x18340e886449033 0x103e207848c903b 0x209e0d181a90c99 0xe8241ac3e50bd1) (w 0x924077c1ff01de 0x18cc1f68674907f 0x28605085a69087 0xe422d3c73908e5))) (q (q (w 0x154a111c3930446 0xd7c245484787da 0x5dc325484988a6 0x1312425c19b036a) (w 0x13c2285c0190a16 0x154a426c28d051e 0x814152455387c2 0x1fce3f983a4909f)) (q (w 0x1fcc10681db0a25 0x144e0bb8662841b 0x5da3f9c1f5044d 0x58c0ad4851838a) (w 0x7b439d847082b7 0x212a429c14f07d2 0x68c325484b8346 0x1e2c1024855836a))))) (q (q (q (q (w 0xaa4126820490af 0x21664078560849b 0xe6c42dc77d0531 0xac438e853c90bb) (w 0x212242fc2870536 0x14542dc82b10886 0x15c61d285750ae2 0xe8410d80ff0751)) (q (w 0x150412484e909da 0xd7c1bf40ff8a7a 0x218e19a848090c3 0x3fa432c3e70845) (w 0x74c23f40ff8766 0x9b2434c3f310cf 0xcd4154426d84e6 0x21ae14382b084e7))) (q (q (w 0x12423acc7590531 0x118c246453f8a7e 0xe0a136c41f04da 0x215c152441f84de) (w 0x21b606681ec90af 0x21be11381f50735 0x1162438c3d502c1 0x101c3f248419082)) (q (w 0x101c1d247e588a6 0x11ca439c3af08a2 0x100c3b1475b8eb6 0x1d5c23b440b8816) (w 0x21d622f84728eaf 0x101c33b48778622 0x21ee3a8857690f3 0x165a43ec077054d)))) (q (q (q (w 0xe6a43fc577080e 0x220e2db88818492 0xe022cbc5970919 0x1f1a2abc48f0aae) (w 0xebc43f48858ace 0x11741f18470910f 0x211e124884687c7 0x138407b48898b2a)) (q (w 0x762446c1db1117 0x143400c488f87e6 0xd6c1bf44ad895a 0xc34241450d8626) (w 0xc5e18b88749123 0x14ca43ac1810ccd 0x14ce16981f9064e 0xf3a3fbc7f70f09))) (q (q (w 0x224e08281030042 0x2256189835b0701 0x225e22e83df08e1 0x11ba44cc1d10e7d) (w 0x6ac0ca489b8fe2 0xb141af8570913b 0xdfa2b8c20b08a6 0x180412047598eb2)) (q (w 0x7040d98690913f 0x228e190875a9143 0x1460828051020d 0x101c3e384b30b49) (w 0x2032259c45b08a2 0xb743ae47998f32 0x1dc17682a68ebb 0x99c132849a914b)))))))) (q (q (q (q (q (q (q (w 0xd7c18d8556914f 0x22ae1d7839c9153 0xf9444288ad87ca 0x1a340a78642910b) (w 0x1a140a7863a915f 0xd7c203853e9163 0x18f229fc28708aa 0x81a459c687029e)) (q (w 0x6e43c248b5849e 0xdfc20d8848916f 0x16ac2ad85b908de 0xafc18c835f08b6) (w 0x116c1f288868ab7 0x1144208848c910f 0x138c07b83aa9173 0x1cac3b184b7081a))) (q (q (w 0xfa43e343ab88a2 0x41402881649177 0x93612682aa82cb 0xc341cd856708ed) (w 0x22f615582a903ea 0x11d245fc7d3102d 0x13cc45548c18fce 0x15a2279c3e701e2)) (q (w 0x8143ea45158a2a 0xf4e1e984389187 0xac2462c023020d 0x231e1af85790886) (w 0x23260fb81fb09e1 0x4123f4c3b30fd1 0x11442f548cb82be 0x9c406d8384919b)))) (q (q (q (w 0x231602888c484e3 0xea2267c10f099d 0x7240bb48cf8766 0x234e03687da91a3) (w 0x15c61dc84070ae1 0x235607883e71155 0x1bda46bc0870109 0xc343ec48d987d2)) (q (w 0x236e3a885868fb3 0x11ba46ec1890c99 0x7e414e48df8e72 0x23760c288dc853b) (w 0x1b7a470c3b30739 0x3d22b8c6ad0ae2 0x72424040f583f6 0x9bc1dc821891c7))) (q (q (w 0x7e442c83a091cb 0xb0410582870766 0x239e183837290b3 0x836144828b0419) (w 0x16a2474c66d0481 0xecc3f745a98586 0x28623580a091d7 0x200a3f2c3af0fc9)) (q (w 0x7cc4264803835e 0x12b60f784ac909b 0xc122b2c25d0ac9 0x97426f430588d6) (w 0x102e12f840a88d7 0x232226fc453118d 0x115442c48c783de 0xcae12e832a90b3))))) (q (q (q (q (w 0x13c2212c4250fc5 0x1d442bc47e383de 0x214e0dc88528af3 0x14fa195c5b50655) (w 0x34212453f857e 0x96612c826c884b 0x1352136c3f50ff9 0xb0408545b580ea)) (q (w 0x226a464c327050e 0x2302476c71d0e72 0x15fa460c3ed03f2 0xf1c3f7457f807a) (w 0xc64167884091df 0x23ce38b878491e3 0x157a47ac4070b05 0x72c3db406780ce))) (q (q (w 0x1ede21e84708abf 0x23de23f82530901 0x189c31583af0c51 0xed41e286fa91f3) (w 0x1bcc1dd86f4876b 0x22121dac8f9076a 0xfdc1204885836a 0x157c018824091f3)) (q (w 0x23ee10882268063 0x18ac31788870c51 0x221430c48fd8c4e 0x18b4315862f0c52) (w 0x1a2a442c6150c4e 0x16dc0a98249115a 0x54e22d857710fe 0x54c349817f0cc9)))) (q (q (q (w 0x197c0bf868c82a7 0x5fc347415382a6 0x19820a9c1530cc2 0x4b21aac62b06aa) (w 0x60c32648ff8a86 0x23fc3164901830e 0x72c01881349207 0x4d447c826c920b)) (q (w 0x7843a68704920f 0xe743b385850dfa 0x72c28983c501da 0x240c0a286f70e02) (w 0xc448288f907b6 0xc409681cb0abe 0x157c0e589070396 0x114c32c43c58062))) (q (q (w 0x1d3601286848a27 0x240e37980ed0cbd 0x5fc32e88870cc9 0x1fb433049039206) (w 0x3b4326490582fe 0x157c12040ed8d16 0x5140ac88fc8abf 0x11b40a9888491fb)) (q (w 0x240c0764153876a 0xd54096814511fa 0x5fc32e40ed8396 0x1a3a0bfc90507ca) (w 0x1a2c3468693110e 0xf6c099814502fe 0x72c076888502a6 0x7841e2817708da)))))) (q (q (q (q (q (w 0x3b60e5803111fe 0x3b40ac83f50265 0xc60e580310abe 0x160a076c8f51155) (w 0x4ce1f388d5075e 0x54e37985710dd1 0x15f20bfc14f0265 0x19521aac6a50a3e)) (q (w 0x72434183b58302 0x147e0c08682878b 0x157e28f81770ca9 0xb2422c43c5878a) (w 0x15f624e88a68ae3 0x1b241e2804303ce 0x160e11d83fd078b 0x6623bcc0210ef1))) (q (q (w 0x229c3664199838a 0x6d4341488588b6 0x8c03a80329157 0x22ac32a81750206) (w 0x1782019c0410336 0xb6c081883d0122 0x1d3c22c8355057a 0x1a9401984710b56)) (q (w 0x99c21c8885079a 0xec4226815f04c2 0x78436640338d8e 0x8ec230845b11d2) (w 0x10b44654091847e 0x187c36283db0066 0x160c11f87ab04da 0x20c28c40338d92)))) (q (q (q (w 0x14660c38682885b 0x1b1a2c1c4a1114d 0x146401947ab889a 0x11640dc88f28067) (w 0x57c21686c50c72 0x61c0c4861f0bc2 0x10dc1ba844b075a 0x9841338487094e)) (q (w 0x1a0c23680330d92 0x226435c442d86ea 0x227c1f683190c72 0x68c401847108e6) (w 0x8ec04881e10cda 0x7e4298483d847e 0x1ce441e48858632 0x1b1c22683550b2a))) (q (q (w 0x1b341ba83cd0d8a 0x36c25c43558d92 0x226603d84d4907b 0xd54455c1870c3d) (w 0x1b221aac683085a 0x1cd435c442d8b06 0x6243b385e111d6 0x160e1f688b70b56)) (q (w 0xf34352815f0c72 0x4ba465c6c50d8e 0x8c08148d583a2 0x227c29986b900f2) (w 0x160c31c817b11aa 0x1a9421686cd1196 0x187c1e686c50d8e 0x8fc020823b030e))))) (q (q (q (q (w 0x1b043d583ad0066 0x2e41c940418d92 0x4bc09a8431017e 0x6ec31c889f02fa) (w 0x8ec020819b0372 0xcc11f826104ca 0x1b241aa86c10d06 0x5e2020c683076a)) (q (w 0x7240f340b98392 0x60432a857d02ee 0x10c34180410d96 0x57c45540418d92) (w 0x10c29b81dc8087 0x129c0f083b50d06 0x10cc21a855f0d06 0x98401986c90082))) (q (q (w 0x22aa021c3c504ce 0x1ae205fc6830ef2 0x5ec03180791192 0x60432a8537113e) (w 0x187c0af86390372 0x1a0c11f823b0a32 0x1b3405f86a508b6 0x1b1205fc34f0d96)) (q (w 0x60432a86c70b06 0x1b2421a815f0c72 0x1a9413382610066 0x8fc4558682847f) (w 0x1a0c36680bf05de 0x10cc21a80430942 0x98401986c90082 0xce1e286cb04ce)))) (q (q (q (w 0xcc2f081890d05 0x82c07f82b08067 0x10e1f484708083 0xac205fc1d10f4d) (w 0x134435e40ff8416 0x23c045808302de 0x11b403a80791072 0xf040c485e102f6)) (q (w 0xf9423885ab0e9e 0x1b1404883b50066 0x66405b81348123 0x195431c860102fa) (w 0x6d40dc81bb0cda 0x11b41fc819b0346 0x24401984190476 0x2de1f284b28123))) (q (q (w 0x1b12048c0910d05 0xf0447841358782 0x84126416f87ca 0x8ee2c386c68333) (w 0xca11fc20b11c9 0x8ec019424d826a 0x1ecc2f0423b8cda 0x1b0406b80d90c02)) (q (w 0x7b436688a7093e 0x1d440c7819f0476 0x53c2cf85090b26 0x24436587890c72) (w 0x19b211dc0330d06 0x244365823b11a2 0xe9a11dc51f0caa 0x2024362426781ee))))))) (q (q (q (q (q (q (w 0xcc360823b058e 0x93422c42b1869e 0x93615885210476 0x1d72158c23b08b1) (w 0xe3c2f086bd0116 0xac415e82db0592 0xcc13082650796 0x244365824d067a)) (q (w 0x99603c82a884c3 0x6240c085e10caa 0x1a0c13086a505d2 0x244365824d067a) (w 0x1164161834e8123 0x93604886b90476 0x1162130c2d308b1 0x8ec12685e105aa))) (q (q (w 0xcc09a80910d72 0xd1c44f40338f56 0x422048c34b066a 0x1d7a029c05300b2) (w 0x6fc31a4135839e 0xc211dc7950d22 0xcc02240318066 0x93601987ba808b)) (q (w 0x562158c0330e85 0xcc41141598066 0x4460198110869f 0x14b2120c0330481) (w 0xcc2a143558066 0x56e019815a876b 0x1bfa019c03311f1 0xd9a1e2c6e708aa)))) (q (q (q (w 0xd1c12043cb8aaa 0x10ce19a8856885b 0xaea1a3c3470b21 0xce43d744a7841e) (w 0x113422786e08a33 0x1f605d807c8a3f 0x2ee33381a70bf5 0x69e34281b50db1)) (q (w 0x17e2290c19d0cf1 0x2ee05d81b3033a 0x199a0cec5210d21 0x5b40ce8827036a) (w 0x6d616a8818833b 0xf1422884530dc1 0xb3414c43c58106 0x25a229c43f03f2))) (q (q (w 0x74022452181be 0x148600e85208a5b 0x14ce36782c50d4d 0x14cc15f82cd0d51) (w 0x150e1a5887c8a67 0x1e722afc1cd08fd 0x12c00b457d85c2 0x20c2f545838436)) (q (w 0x178628f844d030a 0x144e2f085130cc9 0x116c19081bb0eb5 0x3441c0460181ae) (w 0x192c0cf86308c3f 0x6e431846398f36 0x185232ac7950cc6 0x18ca30ac181030e))))) (q (q (q (q (w 0x19e2336c63d0b12 0x171a341c6e50b12 0x12da352c00f102e 0x40a35cc0cf01aa) (w 0x1f4c2d446bd8222 0x20ba362c35f0d83 0x19d2363c31b00e6 0x19b445b86df0b12)) (q (w 0x16543a887390d06 0xf2422c466d8b26 0x30e19c80c28d07 0x192a0d9c1b30be9) (w 0x60432c45f58176 0x119c0b381608d93 0x1b36412864c8d97 0xc432a47438c2a))) (q (q (w 0x35c451465590aa 0x16e43a784588eb7 0x7e442d83a08ebb 0x1e56047817a8ef3) (w 0x135433d47438e86 0x61c34944d588c2 0x60432f467b8c5e 0xa5404182f08f37)) (q (w 0x124423388788f4f 0x11642c98751091e 0x1ec23d5c3ad079a 0x101c24847bb8042) (w 0x1d442d487bb0dc6 0x197240cc5930fa6 0x11641d888238302 0x20641af86c8904b)))) (q (q (q (w 0x1e9c173879b104a 0x1f5a3d3c2bd0e86 0x1d742c448198376 0x19443258659077a) (w 0x164c3e984de905f 0xef43aec75d08b2 0x194432c88398416 0x1e6c0c0882e90ab)) (q (w 0x1e6c0c08854905f 0x1ec436b4855857a 0x1d4415984430b32 0xd7c41285930fa6) (w 0x215417686cf0daa 0x1d0c15e80830126 0x60432b40938f4e 0x116440d82b68f4f))) (q (q (w 0x116240dc3bd0416 0x16a43e985931062 0x19fa412c687057a 0x209434282ed1036) (w 0x1a3415e80830d0e 0xd7c40f48258126 0x24e04988251063 0x12ea178c73505e1)) (q (w 0x1e5404948258762 0x41c38e853a8127 0x215618d853b8536 0x196a42dc15b0205) (w 0x24c43cc6890302 0x54c37a40938f2a 0x21f61da810282a7 0x1a4a147c28f0569)))))) (q (q (q (q (q (w 0x229e04988a38302 0x11ca455c57b06d1 0x5ec33248c98976 0x235604988a71197) (w 0x18c03a88550c21 0x8436d828711aa 0x229c33282f105da 0x20c37386f1057a)) (q (w 0x1922049c0930e86 0x2e430a42f187ce 0x119c06b88a88e87 0x61c30b85f30c46) (w 0x229e0c3862090ab 0x1ecc041841710aa 0x22a63a188558c2a 0x188c31687550fad))) (q (q (w 0x229c0418615030e 0x18b40d187d691ab 0x229c0c386170c46 0x22a446a48e58106) (w 0x235646886149153 0x188c31688190be5 0x229c30a8075030e 0x206646a88a90106)) (q (w 0x206640c88e510aa 0x16d40cd875b0be5 0xb1c22d861502f2 0x61c311862d06be) (w 0x18520bcc0830e86 0x5e640c817900f2 0x189a3a1c17b0c29 0x16e43a784590762)))) (q (q (q (w 0x185c3118589058e 0x5e60bc8083030e 0x164a2c4c1a10be9 0x24022dcc4590d82) (w 0x17d60bc861902f6 0x1b06143876d08b1 0x1e42fd86850636 0x1b34163806300ea)) (q (w 0xefc2fa80830d0e 0x1a220bcc1790c32 0x5e41dfc625030e 0x17d60c3862882f3) (w 0xcd41a3475b82f2 0x5e43ad868c868f 0x1d6e3a887ca82f3 0x1d4a3b6c3470909))) (q (q (w 0x82c3ae4753857e 0x194432c870f0762 0x208c04181810cbe 0x116436285928e1f) (w 0x195c20b83b10d8b 0x1e740c0865f0cb2 0x1d7641180930106 0x8b43e5c3cd0cc1)) (q (w 0x15741c182690eb6 0x35c22c85930b3a 0x17dc1d8835f058e 0x8440c0865f0cb2) (w 0x1c3c010875d0106 0x1c3e0bc80931046 0xade15b820b0d4d 0x1a3a0bfc40702fd))))) (q (q (q (q (w 0xacc3dd84430b32 0x11642c987d30ea2 0x206c33f868b0762 0x20c343835f058e) (w 0x1c3e38781790d1a 0x195c33186550fad 0x19b232ac6c90302 0x1eec384845910fa)) (q (w 0x37c02281df105e 0x20ba336c077012e 0x6c010804503be 0x5e404986550cda) (w 0x1b2232ac70f0106 0x20c32a866d858e 0x17dc30086628cab 0x19b4364835f0302))) (q (q (w 0x180638780830caa 0x166622c84dd0b31 0x19fc3dd87090d1e 0x1a1c1af82c71036) (w 0x1a3422d81790106 0x180638786010d22 0xfdc24083350481 0x1a2232ac55f039a)) (q (w 0x180443c466d8302 0xade3e282b68c03 0x14dc30287290fb5 0x1aa422c85950e3a) (w 0x1b841d885330d9e 0x1a9c29f86b08e1f 0x1ecc37e46b19072 0xc6c18c875d8c16)))) (q (q (q (w 0xa1c0fc826f0eb2 0x1ac436a86af0df6 0x216c0a9870f06be 0x5e404186010a66) (w 0x14ce45f859282a7 0x105c1de820b08b2 0x1bac36886ab0dba 0x1d720a9c08302a6)) (q (w 0x1d3c2ae855b0ea6 0x834371455b8b3a 0xa6c1c2824303fe 0x1c742ae829f079a) (w 0x35c18d822b0e56 0x18c2c985950b3a 0x14dc0bd84590c0a 0x1b3c36f84170762))) (q (q (w 0x1aec2e386990dc2 0x8aa2e3c2110426 0x1c242dc46b1879a 0x1d6c2c945b986be) (w 0x16e62dc86d70e26 0x1b5437d855b1011 0xd7c16385b90de6 0xf9c31f455b8b8e)) (q (w 0x9340a2815d0846 0x13dc2c386730206 0x11642c9859b0ea2 0x1bac1db8407082e) (w 0x1ac42ad86e90dda 0x5e430080830422 0x180439a81530126 0x156e046817a82a7))))))))) (q (q (q (q (q (q (q (q (w 0x1a3a0a9c1530c02 0x206c33f86b10a7e 0x20c108868706be 0x1a343448685059e) (w 0x24e049817902a6 0x8433f8839103d 0xb3c0bc868d0126 0x1cd40a986890d0a)) (q (w 0x9a43f940938c02 0x5e6049867a82a7 0x199229fc0931145 0x14fc46545b98a6e) (w 0x18c29d45c78126 0x20c37382870b8e 0x16e4308831b059e 0x24c29f81790de2))) (q (q (w 0x14fe10588168a77 0x164c3e980830dce 0x1bfc16783bd08b2 0x5e429d80210d6a) (w 0x83a0bcc0930de2 0x5e436d421f843e 0x60433241798126 0x24c34981790e6a)) (q (w 0x5e60fc82568127 0x20f2051c0a30185 0xcd421640c381a2 0x9642778154885b) (w 0x169a01ec04d007a 0x20342ab85b703d6 0x23dc28c404d88b6 0x75c2b941558902)))) (q (q (q (w 0x191c0d1863283d7 0x13be12b868c84b3 0x28a099c4070265 0x97424840a3839e) (w 0x4e401e451984be 0xd8430f403d870a 0x169e1d883a48a77 0xf0c1f3826f0a8d)) (q (w 0x16e61f3887e8a8f 0x1122cbc3e70b2d 0x1842290c0750a42 0x171e0dd875500ea) (w 0x180616c88370bc5 0x13340a4840b0845 0x110c231832a8293 0x187e1fb8484899b))) (q (q (w 0x55233dc0270159 0xce42c84155839e 0x132429446b1869a 0x14a60c080e88993) (w 0xfdc2c846e98126 0x2cc090841287ef 0x142438a824903da 0xec422c859f0b2a)) (q (w 0x173c03185e90bd6 0x66c0ea85cf01ae 0xc6c3c485d302ee 0x20dc0bd87a10b9e) (w 0x24c37485d50bce 0x118c20741218312 0x149429185170982 0x1c743f8427784ee))))) (q (q (q (q (w 0xd8429d85570ab2 0x13060c485d4881f 0x7b2291c0310ba5 0x14242ae848d007a) (w 0x16942d885af0ea2 0x21442eb81a31076 0x174c2de85db0bbe 0x173a01ec31908b6)) (q (w 0xd8401e80d70fda 0x20dc0c3804d06b6 0x24c2f785d30632 0x1d3c416403d8312) (w 0x6e441b883b0b56 0xf404985ef0632 0x1ba404984c10312 0x148c425403d8242))) (q (q (w 0x1360dd85cf0372 0x116201ec4870079 0x1efc3a7829f05fa 0x5ec41d80630b56) (w 0xa7a090c319009a 0xbf638e819b0e36 0x121c04988370241 0x1ba42608189007a)) (q (w 0x17ba090c4870126 0x6242eb45238312 0x1fa292c52311a2 0xe6422c453b83aa) (w 0x1efc3a785e90ee6 0x18c08d80b309b6 0xe662e7831b01ae 0x12410b841d04ed)))) (q (q (q (w 0x1dcc22c83850056 0x1d3c2ae848d0166 0x141c3a884d90e3a 0x7b427f85010a06) (w 0x103c2ab835b0732 0x15142e780d70636 0x1e2403187a10ba6 0x1494468846702f6)) (q (w 0x17bc2ef85db0b7a 0x24c090803d106e 0x24c2608189090e 0x196a01ec4870dd2) (w 0x6242f3404982ee 0xf424380930243 0x175c0e285d2807b 0xa1c161829a842f))) (q (q (w 0xfb42b3841284ef 0xf9c076435b8f0a 0x604325439981d6 0x13441a84b2881f) (w 0x174c3c285e889b7 0xc9c2e7817703a2 0x11642ca873908e6 0x13fe22d82d3077a)) (q (w 0x141e1e6815b0209 0x13427f85578bba 0x61c2e884db0bda 0x13fe2f581810baa) (w 0xf9c43f84670a49 0x174c1db85e9029e 0x6042ea85ef0f12 0x1f0c03184928ab3)))))) (q (q (q (q (q (w 0x48c08b852502f6 0x1c74124825711d6 0x11642c985950282 0x45e1d882d303f2) (w 0x56c02281430871 0x9fc1e684a3095e 0x1e242e981170bba 0x17b42f781870ba2)) (q (w 0x6042ea84ff0ab2 0x45e2f585e9007a 0x221c1f281e90965 0x7f403487e283d3) (w 0xa1c16080fe8927 0x12ce0dd8744895f 0x190227fc1b91175 0x13fc0f48609017e))) (q (q (w 0x15dc2db87390966 0x61c313455988b6 0x184c05f85f28b5f 0x16de25988b7030e) (w 0x61c22c82c31055 0x116c2db85ab0e9e 0x45c2d783b10b5e 0xfac02583aa8b6f)) (q (w 0x23ac105836306ca 0x18242fe860503f2 0x22dc05f863c8757 0x1a941d5853f0dbe) (w 0x203445c84b30106 0x92439c84fb0a32 0x16542ce87d30ea2 0xef413082d30b26)))) (q (q (q (w 0x16dc07d845b022e 0x14fe1e6876a8757 0x20c2f3c2110dc6 0xaf416187270042) (w 0x1c9e04182108e1f 0x9fc1778021045a 0xeb41d887090d5a 0x16ac3a7870f08b2)) (q (w 0x22dc05f86368e1f 0x5d23a2c6ad0bfe 0x183445b8075103a 0x1c9c29f47538dea) (w 0x1d1417780210ea6 0x116c01e870f0966 0x45c2ac85b70756 0x12c435c81ec8757))) (q (q (w 0x134c079811d1172 0x23ac302863d08ce 0x151433881f904ae 0x1b7c34c87b30f12) (w 0x167c28486e511a2 0x1d4428c85950492 0x164c3e982d30d4a 0x7b22acc3bd04c2)) (q (w 0x19040cd85b7829a 0x172c3c4817701aa 0x18c3ba854b0dee 0x5ec031832b050e) (w 0x22e4206828705a6 0x142401e8375091a 0x1d442ca871d0b3e 0xd8c1de82610b26))))) (q (q (q (q (w 0x12241d2432b86ca 0x156440d820b0656 0x9842c9872b05a6 0xeac08b8083077a) (w 0xa6400284928657 0x9fc1c6830d04ee 0xd5c1b1862b0946 0x12342478577081a)) (q (w 0x164c2ca87510e3a 0x186c14382c308b2 0x161d8861d0b7e 0x1423388d10c2d) (w 0x1ecc2f980830c46 0x186c31685af05de 0x1c02002c03d030e 0x116429f859310f6))) (q (q (w 0xec416182ef0042 0x84437b86e50d66 0x6dc06a85b68913 0xc940fe829881ab) (w 0x103406a846b064b 0x1c7424688b9091e 0x167c2ca87510a12 0xa1c16184590b26)) (q (w 0x1aa42ff86370762 0x124e34a85c30d5a 0x18f420388b30b2d 0x1d8a2acc6df0bce) (w 0x18c2a5860d01aa 0xd9434f864502f6 0x123c2bb840d06c6 0x1a9428c848d1172)))) (q (q (q (w 0x1f4c3a885090e3a 0x11642c9859f0b2a 0x1c242ac82870586 0x124c17780210a7e) (w 0x84424487b30f12 0x1af41114489807a 0x18c3f8822b061a 0x8429f84a5052a)) (q (w 0x394126422385de 0x12441ab8223012e 0x1c043a8871d080e 0x116429f85930b2a) (w 0xec416182ef0042 0x1bdc37286b30cf2 0x119c24380830422 0x936468866a8447))) (q (q (w 0x19d2249c8d10ce1 0x145c0a4455991a2 0x152c06a83e706ca 0x18cc33b87ab0bf2) (w 0x5ec46880630cd2 0x13dc35285190ab2 0x1f4c3a885090e3a 0x164c2cf85950b36)) (q (w 0x1c2424982c308b2 0xbbc010853f0456 0x88c3d98789049a 0x110c231846508ce) (w 0x1404182110912 0x1c4a002c295007a 0x120a4c57709ba 0x1608b83ab0656))))))) (q (q (q (q (q (q (w 0x190a111c7290eed 0x1c74111424d817e 0x7e41e382610b2a 0xcae04186f30dc2) (w 0xbbc158852d012d 0x119600285f48757 0x182a244c7e10b3d 0x116c25984ff049a)) (q (w 0xf9c0a98426849b 0x1e2432188af0446 0x1ce427b824d0dfa 0x11642ca859b0e3a) (w 0x14fc37987070df6 0x1b8417780210586 0xf404186af0422 0x45c002832b08ca))) (q (q (w 0x22fa0a9c615000b 0x20c36442238416 0xef422c85930446 0x1432f811705a6) (w 0x2a426642238302 0x77c1d580630102 0x1d4438e840f0922 0x7a42c9859508ce)) (q (w 0x198422c84070292 0xb0c29f87090cba 0xdd414a86c90422 0xf417781810cbe) (w 0x88c32880830042 0x140c08153022e 0x2060a78864800b 0x82c3ba880f0a5d)))) (q (q (q (w 0x56c4088044822f 0x242c64153879a 0x2601480f30026 0xe62002c1890009) (w 0x7bc1cd40138776 0x88e1b284b683d3 0xfea019c0330c6d 0x138c07b424d8226)) (q (w 0xe6616087748657 0x203a1d5c3c30735 0xa1c08b43bb8416 0xf0e1f9855e822f) (w 0xe52207c8830aed 0x112232c0cd04d2 0x1e242ea415782ae 0x12ce12882048927))) (q (q (w 0x1802136c3f304d9 0x2a42c444cd86ea 0x146622a87e889ff 0x552257c455095d) (w 0xb344424135826a 0xade22a82b682ab 0x8aa076c3af01d9 0x7ec004422b8e6a)) (q (w 0x83621f820c8013 0x1de2166c2bf0d8d 0x52c009453f8766 0x52e010822a8027) (w 0x832004c06b0011 0x1e2427f406b850e 0x17ca106c0a90a8a 0x2ec2fb422b8f66))))) (q (q (q (q (w 0x13fe46680048177 0xf122acc52d044d 0x1627f8005090e 0x341d443c58312) (w 0xf340a5400f801e 0xef438f414b85de 0x157e05b85ea89ff 0x1d4428c88b901ed)) (q (w 0x12cc06045778e56 0x81412781308b13 0xf343c7458d8966 0xfb43fb45978042) (w 0x16de0fa87e68b5f 0x15ca2dfc0f10b5d 0x75439f457383a6 0x179e12784848b87))) (q (q (w 0x2741b084411139 0x2dc36a444188ce 0x103e1d7840e8bff 0x202300c45b09ad) (w 0x80c120461d880e 0x120232fc2a50c6f 0xf42f14669885a 0xf622584870126)) (q (w 0x5e2335c3f10481 0x119233cc8eb023a 0x214c0a78427057a 0x129436b83c10fa2) (w 0x13dc1f6845b090e 0x1d4440683570b5a 0x1b6422587850b4a 0x12961e3857088cb)))) (q (q (q (w 0x1b3c25287bb0d4d 0x11942b8c44b0106 0x11963c285ab0e9e 0x1b5234ac6d90da6) (w 0x139c36786a70aee 0x9fc1e684348d33 0xf6c1f588010d32 0x1f1c44b831707fe)) (q (w 0x16543a88739091a 0x1b5c2b8815f0b26 0x1adc22580830bfe 0x6ec22d86210d2e) (w 0x1b640dd86950c76 0x16e22ffc6210da6 0x88a2dcc3b1029e 0x123c45c80d509c6))) (q (q (w 0x1a9c3a885090aee 0x15c40a585930b3e 0x1b5410885b90dae 0x5dc0e4866f08ce) (w 0x1e24041863b0d9e 0x1adc22581810cae 0x17fc36986210b8a 0x142f1803d030e)) (q (w 0x178c232803c8297 0x1b640c386210da6 0x2fc3d34223800a 0x180c2f182230c76) (w 0x18ea111c0050296 0x69c0dc8657017e 0x180c2f186d90446 0x1e9a0d3c0050296)))))) (q (q (q (q (q (w 0x52c30181a70f42 0x6e43da4005800a 0x141c309414b84b2 0x88e1f68608834f) (w 0x96630783430ddd 0x11f21a1c2890535 0x1fba1a6c3f1069a 0x7c11444658ac6)) (q (w 0x15de2b188ea8ae3 0x17da28ec2830a39 0x18c22dcc1b70362 0x108a0d9c5b90366) (w 0x16e60a7808111b2 0x17fe1f680f111c1 0x55e02881570209 0x19ba1b8c3710ffd))) (q (q (w 0xad234ac46103c2 0xda20f9c1f103e6 0xe6a2bfc25f0afe 0xb544034699848a) (w 0x82c1de83a88d3f 0x13bc34546a5889e 0x1aa60c385d089df 0x62c2ec46af8312)) (q (w 0x22f20c5c6af0c32 0x118442146b9857a 0x1902363c47308ee 0x199a364c89707c6) (w 0x52c3488635035a 0x18d407586188297 0xfb41ce47078d16 0x199c1f687188e1f)))) (q (q (q (w 0x1c7e34586910c6a 0x3b23a2c3211191 0x8f41fe40ed87ce 0x1d6611e83fa8ea7) (w 0x4ee0c9813b0919 0x149a0c9c8990b9d 0xf7c237475b8a22 0x70c23b475d88ba)) (q (w 0x52c38f43e987d2 0x1dae0e385fa8e3f 0x17ea2c7c58f0731 0x22042ca46b18d62) (w 0x1dd60c485f08ee7 0x11623bcc3f70c69 0x1c743a7829b087e 0x53c0f685010a06))) (q (q (w 0x27c086478f8782 0x119c0ca87c3013a 0x4362f086ca813b 0x29a0cac251040d) (w 0x1e8c32642078612 0x80c45242518306 0x3ec0c543098692 0x60c32680bf0d97)) (q (w 0x1eac40a86348f57 0x16d436547ab8d22 0x207a2dac1830c9a 0x199c23088f1089e) (w 0x94434283c90b6a 0x94636587ab0d22 0x1a2a2dac71708ed 0xf941d5425184a2))))) (q (q (q (q (w 0x1c5e398834e8757 0x1cc638b815d069d 0x1eae31481870d19 0x17aa379c78f0de5) (w 0x5ec03c878f8312 0x1cec36347b58d1a 0x21f40f0814503da 0x18a41a7801b0e2e)) (q (w 0x35c0dd8321030e 0x182a314c68d0dfa 0x1a343c786290a6e 0x216c37986fa8c53) (w 0x1e4c06b817b00c6 0x1ecc305831b059e 0x1e24321834f0036 0x1e3c39a86d50bea))) (q (q (w 0x182e34686ff0c52 0x121c22580930f1d 0x182e34683750c16 0x1a343da83c50da9) (w 0x17ac39886298dfe 0x1a342fa868d0312 0x18a40f0817703ba 0x1a340c485eb0a6e)) (q (w 0xeb418686c08beb 0x23c02c8051072e 0x127c0bd871700c6 0x1b84161851f0bea) (w 0x1eac0f282b1069e 0x1b540c485eb0c52 0x182c375868d0f6a 0x147e3c682268563)))) (q (q (q (w 0x6242f580830561 0xfb41cd42b18d1a 0x182e19382768beb 0x11ba021c1ad0085) (w 0x11f2188c45f0622 0xac43cd445f893a 0xb8617082a88563 0xf4a314c0210f2d)) (q (w 0xf4e141803f079a 0xd3a205c40b0921 0xf9444d44918036 0x5c423b46438632) (w 0xc641f28643073a 0x165439c82490e3a 0x1e0a0b8c5e108b2 0xa8c04b46438632))) (q (q (w 0x1c2422c42a18542 0x1b5623080428d83 0x123a26bc56709ad 0xac434645678ea2) (w 0x111422387ea8563 0x16ac3f884748d1b 0x5cc27a84bd097e 0xc9c03981c10d1a)) (q (w 0xf34141857088eb 0x2760d5809c8507 0x93e12782530549 0x115440b851511d5) (w 0x46421144bd8416 0xec415844f58246 0x15c60f086728a2b 0xac2090c1210d11)))))))) (q (q (q (q (q (q (q (w 0x1e8432d468d889a 0x122370c6ef0cda 0x101409f40498cda 0x8e410580f9021e) (w 0x154435584e30a2e 0x804113854f0a9a 0x1ddc2a580cf03ea 0x16a440b81ed060a)) (q (w 0x1d3c3e985090e3a 0x11642c9859f0b2a 0x844376844f050e 0x1641d686dd082e) (w 0x20c047814502b6 0x1c5c023801b00a2 0x1b4401e86f1069e 0x1afc0bd806300f2))) (q (q (w 0x1a2407d85c90d36 0x66c04386e10c0e 0x74c31f81c90ce6 0x196c37781210092) (w 0x122422c403d8cda 0x189207cc14f0093 0x1a2401e813f830e 0x9240fe839a807b)) (q (w 0x8e607583a28403 0x5ca182c3271181 0x6a438c41738e4a 0x101647984a48353) (w 0xac40df83b10b7d 0x152e4448682837f 0x10f423085710125 0x1cd420b454d807a)))) (q (q (q (w 0x10c2d5874f08b2 0x216c02886ed075a 0x153401e863f0036 0x113c1a781e10ce6) (w 0x19b432d80830dba 0x24a01ec689027e 0xf601e86f10896 0x9d2021c43d0fbd)) (q (w 0x4fe12180190eb6 0x482121c2490f0d 0xae4185403d807a 0x146c09e832a8573) (w 0xee440988cf074a 0xf439880928657 0xf61df81210d1a 0x1ba2049c7f902e5))) (q (q (w 0x22c436b41218bc2 0x96c12f83a482e7 0xee616480fe84bf 0x1a021dfc2d70e25) (w 0x62434044178302 0x153e03b82ac8a9b 0x48624e84a30241 0xf2174c2e90079)) (q (w 0x128c01e449f893e 0xcf619e803c8947 0xf2175c2eb0079 0xd1401e4387870e) (w 0x38e071803c868b 0xf2070c0e10079 0x128401e433f867e 0x9ee13d803c8943))))) (q (q (q (q (w 0xf21a0c3410079 0x9f401e433b8676 0xdbe1b7803c84fb 0xf21b6c36d0079) (w 0xe2c01e43898712 0x9fe13f803c8717 0xf2140c2810079 0xbbc01e4285850a)) (q (w 0xb8e171803c85df 0xf2172c2e50079 0xcbc01e42dd85ba 0xcc6198803c865f) (w 0xf21b5c36b0079 0xe5c01e40e581ca 0xe361c6803c872f 0xf21c8c3910079))) (q (q (w 0xe3c01e43938726 0xf61ca803c871f 0x12a21cac3750955 0xdd417944a986ea) (w 0xd3624e834c85e7 0x223207fc45501fd 0x119c09d400d801a 0xdd6228881a8277)) (q (w 0xeea08bc455022d 0xcc412043bb88aa 0x12022a8c3410957 0x23dc2554571867a) (w 0xcf415444ab8902 0x62439a85de8b53 0x172617585a88b7f 0x194a303c27f0875)))) (q (q (q (w 0x172a20bc4170b7e 0xec01c80370762 0xac411a82330462 0x21ac2a084ed04be) (w 0xe620b8680806f 0xee1c880570719 0x15e19d832f0481 0x8c613e833b0719)) (q (w 0x177a119c07b0559 0x9fc11242358a9a 0x97e1b7838c844b 0x40a156c7930f6d) (w 0x20c11a4417803e 0x1aec1618036846b 0x97401c86b7046a 0xde158844d04b6))) (q (q (w 0x1c6a01cc75508ed 0x11dc47682358336 0x9760d788c884b7 0x15362e981890c69) (w 0x89a2dfc01f0bb9 0x7d417785cb8502 0x177e13b87770636 0x12da057c037015d)) (q (w 0xdc28d44b7806e 0x12e601b84b88a37 0x145a312c0371001 0xdc25a4517806e) (w 0x18fe01b87e2896b 0x2132329c0370ec5 0xdc463465b806e 0x1ae01b806a8cdb)))))) (q (q (q (q (q (w 0x30a06ec03701b9 0xdc27840c3806e 0x27601b809c89e3 0x2a01bc0370655) (w 0x144428d400b8a16 0x113c191432b8032 0x19ce16183228a17 0x10d2340c1890009)) (q (w 0x181a21dc43b092a 0x98c3534495879a 0xb2c164802f0bc6 0xdbc1b686cf06a6) (w 0xa1415e803d072e 0x98e13f822c805f 0x195a1a9c44f0949 0x6240c085e3017e))) (q (q (w 0x122e26e848a8c0f 0x1b6a26ec159086d 0x1a6e0f086898d02 0x1a0434246ab8d0a) (w 0x62438b85e28d6f 0x1adc36d88a702be 0xfe235fc6850d77 0x20c2f143f9847a)) (q (w 0x1b4640481890d9e 0x1afc23683f90f5d 0xe5c072834e87f3 0xaf416584d10bc6) (w 0x20c266825e8dbb 0x1b4415e86dd0d9e 0x94c12586d70782 0x16ac3a786d307f2)))) (q (q (q (w 0x68c23086bf08e2 0x97e34486ab0cde 0x1a121fcc87b0561 0x1e2436c425f84be) (w 0x1a1212fc86704be 0x3940174689830e 0x11341de845905ae 0xbe0af82b1069e)) (q (w 0x1a9c01780050db5 0x181c0c485e30b2e 0x16ac3a786890c42 0x118434281a308e2) (w 0x1aac337825f0db2 0x161c39886da805f 0x62431085e30562 0x1b5c355866f030e))) (q (q (w 0x11c42d28751005e 0x1b6423086850346 0xbe355866f04be 0x1aec36b425f8d86) (w 0x1b6212fc68504be 0xbc1ed825f10ce 0x97e0c485e2805f 0x4fc10983cf00a1)) (q (w 0x104c1cd842701e6 0x16542cd824909ee 0x14602383c107ce 0x7741e780590a3d) (w 0x1d40b281030422 0x1c4c15e80970106 0x39400d82b100a2 0x6242f1834f03ca))))) (q (q (q (q (w 0x1a140b986810db6 0x1b5c369802f0c76 0x181e3108177031e 0xde40bd8063015d) (w 0x1c4c04084270812 0x13643a784f70562 0x14042818505008e 0x35c36d81ed069e)) (q (w 0x1a140b986030d02 0x171434b86d903aa 0x1b4c1e0863b07ce 0x1332057c6d70336) (w 0x1b4434241738106 0x1d3c26886cf02e6 0x18ec05786d50b56 0x5dc36983c1005e))) (q (q (w 0xbe34486d70c0e 0x1a14017869b0cdd 0x2be00982b0805f 0x5ce07981fb0741) (w 0xde6164835f06e9 0x178c204c733069d 0xbc0c381890c42 0xbe34286b70db6)) (q (w 0xf4a0d6c1ad0e31 0x38404b43d382c6 0xce619c87a489b3 0x1e9a071c0e30089) (w 0xf341124501805e 0x141619e847c844b 0x22aa2e2c33d10ad 0x7e444046078a2e)))) (q (q (q (w 0x1c4278466f878e 0xa6414f82890516 0x142c130429f8e3a 0x1cd436d86f9078e) (w 0x2fc2fa86488d13 0x171c29883270c22 0x1be41e381f90d26 0x92439a86db05a6)) (q (w 0x128c23e45c78b2a 0xa7c186831b0d37 0xf9c1f783e10e06 0x192430888ef07b6) (w 0x1c140bb81d303aa 0x1a242ca82490b8e 0x1a8c2e681f905a6 0x171e39a86db0df2))) (q (q (w 0x11f40e982f10e81 0xc9c18d870502ee 0x1cd436d86f9061a 0xf8427842f187b6) (w 0xa1c191468987de 0x1cd436d82f10532 0xfb43d087048647 0x2fe37c80bf0c92)) (q (w 0xc8e05f83230c21 0x1be41cd850b0485 0x145437c43238646 0x23c2191c3230d57) (w 0x2fc3d0870509aa 0x142c39a86db00ea 0x19242cb8702817f 0xe601c83ed07ca))))))) (q (q (q (q (q (q (w 0x184418d872904ed 0xb9c37386ab017e 0x1ad439a86db05de 0x1c9c11344d58b8e) (w 0x15741c286b784d2 0x1a4c06b84590b3a 0xc8c0fa80210a16 0x1aac05f86110636)) (q (w 0x1b6c2e386b509aa 0x1ce401c40bf8e6a 0x142c37c84590b2a 0xf3413f822e8073) (w 0x74c07c86488d77 0x1c1405c8177041a 0x25c06686930072 0x7d405f86bb0e06))) (q (q (w 0x135435580210646 0xe628585c70d6a 0x18c14d806b0561 0x11642c9872b0072) (w 0x7f428586a30b9a 0x1cd436d86f903fe 0x2fc35d87030d56 0x8419181f509aa)) (q (w 0x136201cc5c70d6a 0x1adc21340b980ea 0x1a4c0e98649029e 0xc9c178870502ee) (w 0x13dc05c86110072 0x1aec38184590b36 0x7d426a86ab017e 0x142c39a86db0646)))) (q (q (q (w 0xe62e386b50042 0x2e628586ab08b1 0x2e205fc51508b1 0x19cc01c871d0b2a) (w 0x21ba01cc7350db6 0x14ca05cc2690836 0xf941cd420d8416 0x11da178c2490782)) (q (w 0x1c4c158432387da 0x1a4c01c87748837 0xb5c1e388c88073 0x384177839689ab) (w 0x7dc01b44d984fe 0x142e16b8458806f 0x173a1e1c1210785 0xbb404b45338e6a))) (q (q (w 0x72433345c78042 0x19ce3b586668b9b 0x185c2f988990c41 0x94612885fa8c2f) (w 0x64e2f181930bad 0xe5a351c2ef1089 0x1ade17486ab84fe 0x1afe07282810079)) (q (w 0x1b0e1a083310f51 0x112367c11303b1 0xcf424246d181ca 0x1b6e08987588dab) (w 0x13ca36ec44f1051 0x9541cb41a5834a 0x6960b381a489e7 0x12370c285079d))))) (q (q (q (q (w 0xd3c35a86e98e6a 0x216c33f80870036 0x1bac0c086508dd7 0x1cd432846eb8cfe) (w 0x19fc1e286a70e42 0x1bbe1e781068ddb 0x1bb435a84910dd6 0x1bae0c086868d6b)) (q (w 0x21c37586e90cb1 0x151a373c6870dce 0x41a374c3bf100a 0x1bae373834f0036) (w 0x89a376c7310dcd 0x196408180590f2a 0x844343834f0302 0x106437583cf0042))) (q (q (w 0x102437346eb8dce 0xe6a375c6eb0dc6 0xebc1f2846109ae 0x147c1be849e89af) (w 0x7b421387130442 0x16541e7808f00f2 0x41c0bd85090b0a 0x19642b587670492)) (q (w 0x135c0c0839b0dca 0x7d4371814f07ce 0xec410886ed0c7a 0x1bac24881e10ce2) (w 0x1b7c15886870dce 0x886373849110b6 0x1bb4338819f0c79 0x884373868703c2)))) (q (q (q (w 0xf1433242218106 0x11140cb437d8cae 0xd3c33241918322 0x1f12248c087000a) (w 0x3e43e984f706ee 0xf9c0a785930b36 0x113c15f88090782 0x147e204866086ef)) (q (w 0x784318863906ee 0x14332865d10fa 0x6c04386570442 0x1cc431844918922) (w 0x166c27b865d0a8e 0xb1c22783ad08b2 0x147e28f86510442 0x3e202ac0550e2d))) (q (q (w 0x35c0f086310c72 0x171c03b85f710fa 0xf34330834f00aa 0x12441d6851f0042) (w 0x15611082c7089e 0x6c17680530459 0x58c2a3866080a7 0x194429581090c62)) (q (w 0x11642cd84f700a6 0x124415782110762 0x197411082c7089e 0xd3c02a82b10036) (w 0x19441bc82b080ab 0x8b611081070042 0xde420387cb0ca1 0xacc22188490562)))))) (q (q (q (q (q (w 0x11642c987d30ea2 0xb1c227822d075a 0x88402a866506be 0x84177826280ab) (w 0xac405b8660845b 0x2de2028651079a 0x41c05b85a90cc5 0x18c40d985130cca)) (q (w 0x384072887d069e 0x197411082af012e 0x179a05bc05505d6 0xa9c0ef820503b2) (w 0x98e01082eb067a 0x6cc13184050cc5 0x84328865d00aa 0x199411082af0a26))) (q (q (w 0x6ce31880b703ca 0x3040ef823d014d 0xcfc15384b3040a 0x29e01082eb01c2) (w 0x6cc1da858d0555 0x8402a82eb014e 0x2dc00d8045016e 0x3dc2738624814f)) (q (w 0x104420681f7016f 0x13ec46783a50436 0x164c2ce83630e56 0x82c16484a506ea) (w 0xac428986650766 0x8400d8651069e 0x88415780fb0022 0x112060c65d0c9e)))) (q (q (q (w 0x1c4a0d9c0c10f3e 0x194433082c900a2 0x424029814502c6 0x18c414a865d00aa) (w 0x8440d980c110fa 0x14611082af0562 0xdca029c2810dc1 0xd41c7823d092e)) (q (w 0xd602d825509e6 0x125c2c2861d0cc9 0xe6c1c783970ece 0xf9c11381f50542) (w 0xd40b18661079e 0xec4108863105d6 0xac402880530cba 0x304045887d0366))) (q (q (w 0x88415780a700ee 0xa0447d403580aa 0x7d40fc865105de 0xabc1cd80518036) (w 0x9241a783e50442 0xb0c1e084590b2a 0x127c3308663089e 0x197402a82210942)) (q (w 0xd400286650cae 0x1dcc4044053810e 0x1441e083e70586 0x197401a86570366) (w 0x18c411082af00aa 0xf6c276878080a3 0x82c15a84bd0a82 0xa0c32882c10766))))) (q (q (q (q (w 0x84422a805b032a 0x1984158815b050a 0xa1c32e82af00a2 0x14c01a82210cae) (w 0x1540d980e50036 0x205a01ac1b30a56 0x11429685cb0412 0xdb4198839280a3)) (q (w 0x1561e6822c80a7 0x1d1a02dc7d50ea5 0xe42045c2cd00e6 0x29e07082eb067e) (w 0xa92060c7350c61 0xfe42d24109866a 0xb0c041863c832b 0x10241e741b38a9a))) (q (q (w 0x19241a7801b020e 0x86e2a68635078a 0x18d410d81870c25 0x1a0c0d386448437) (w 0x5920d3c44f1012 0x61c1d686130a0e 0xc6431e844f1192 0x118429082ef05ce)) (q (w 0x18cc0d9864703ba 0xf1432481e503c2 0x153431a81770336 0x165438e85de845b) (w 0x5ec0d380630422 0x6cc041863d0c82 0x1c2c0f2852d069e 0xf14324854d045a)))) (w 0x18c410d863502ee 0x34f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,116556755902488),(4,31435797881070761627820037),(5,207996898847158481117142654980),(6,2435177405305369804804),(7,1612353544764841991),(9,4685981958111746170921),(11,9740061028098951421956),(12,11953868503918762827780),(18,995364242830393397),(23,140751716917332),(24,12550774941),(25,9335119974268909715500),(26,810740851927425076),(27,487303957835889038578107003243014545489960),(28,139650124816510),(29,9445732885817342435424),(30,9445732883617782431840),(32,19608202276108986186811395246584791081),(33,4538385488073689071652),(34,1425552),(36,35667148997751397603999776),(37,99135754527523827993837585),(38,684615867199627288),(40,465542171180979666169768878438907164418133),(41,77380661434344975260450912),(42,8892235975916099149920),(43,14832803936),(45,8744743096367864709268),(51,12544200349672429264915),(53,487303126885849981736859885184426168074244),(62,851279296425296021),(64,111225344864159682825560109),(69,240186664894157129163659837469),(72,139103053717532),(73,2535568626940742411780187117355028),(74,109961968525449),(78,52174774864003530460004865782107389956),(80,124826276785104381853261853),(81,9335038892430503157908),(83,9445732881965092380768),(87,572019281861386281),(91,32039854976030799500214311),(92,59155027310614887743848137279115403345),(93,837768497206894620),(95,206716105695320),(96,959361288897986604),(97,15089873537195483340806),(98,779191460716609589),(100,14093884496544901898271),(106,1441187617906597905),(110,158470228893074475671022075910),(112,88521223381088),(113,95668317429856),(114,88520954880096),(116,10201071669),(118,38387564200851424833544228),(119,13134550210373489074181),(122,13134550210372683866117),(123,161631296618535),(124,292188005263072977987328909344),(127,103366958029716727928602697),(132,1139531116745236676),(133,309521885453440587979123294228),(134,1860056470595788853),(136,1450145),(139,31133566493744192247373844),(144,141304224686133),(153,38387564200851425169113133),(154,1153060605378404436),(157,945881095376874730880709836847),(159,29017319088586640263872516),(160,3383611),(164,572024230469492824),(165,138550948757565),(169,132504641454249),(170,113945870639614121487179836),(171,15570673833),(172,16174686381),(173,16174686377),(176,1860053724232826930),(178,1080991465596092585),(183,37783433399998032055640149),(184,309519165813126866225137885237),(185,13134550210372683800581),(188,13134545706773861965860),(191,38387564200851425974460461),(197,1376408),(200,1414163272302936090),(201,6678405948009598910488),(202,209465488916593),(204,7969952799482157629577),(206,138550947848245),(210,34155954888288459867660308),(211,94563704668204),(212,1711436585125765173),(214,1711436585125765165),(218,116561655046169),(223,572025878931218477),(237,1769950938648330244),(244,1603340847951945795),(245,9445872508950931677341),(249,1540295949653041219),(256,15385071003414905397325),(259,14966800539),(262,113945612394199341140189257),(263,1638599),(264,1753287),(267,6973684494961540956184),(271,15637995657),(272,11342651478),(273,702630268661768220),(274,72845750530553640209686624),(277,9334867745198831894556),(280,77380144785897674012991584),(281,990909029164687517),(282,12147204117),(284,107598567364772951415431209),(285,138550008324149),(287,812122821726079750340384202820),(288,1786060),(289,196270745256024),(291,128452353245149422426816524),(292,3416421),(294,131957301805101),(295,130306625151181),(296,1134960436706615324),(299,1603338098971279396),(300,9298154421375527026716),(301,1032556847395154903053548322901),(302,309521886412743341254751248413),(303,116558433779777),(304,1693418338057363529),(306,990910679572979865),(307,886453928530001006608096018472),(310,1085497816955330684),(312,106389051208817216156344337),(313,1139531116745236628),(314,12396644407632368042000),(315,1531274456680013844),(316,12396716473473078755344),(317,114912724066400),(318,132505178579040),(319,132505178546272),(320,114912455172192),(321,8892235975917911220369),(322,132505178087520),(327,12618104419557713690643),(329,14647120165776485146642),(334,102762421305909871135760404),(335,69288159443514293685006177339160371206),(342,1711467372592685164),(344,102),(347,103370979897314603919147095),(348,990912329109135514),(358,12544222867120810532893),(360,12544222866021097381913),(366,119311441764448),(368,990910129816936596),(369,119311441666144),(370,119311441272928),(372,119311307448416),(373,119311307055200),(375,119310501748832),(376,1878069771674361924),(377,977398780306587745),(382,126037194830559324255322173),(386,2535603289261842370909834196656157),(388,959379434061930649),(392,1711436585126076507),(395,1711436583984922653),(401,14020088501504192249901),(402,102762421305909871135793181),(405,262470492258837264976979705860),(407,121510733455456),(408,139103053766752),(409,117657945448533),(412,1153060607526084765),(413,121510330736736),(414,139103053717600),(415,121510330343520),(416,139103053652064),(417,12544200351321898524692),(418,139103053258848),(419,139103053717568),(422,1148557009375305885),(423,2089104),(424,118761685827679),(425,206714964729929),(426,102815948415129),(428,103367511445551387431854150),(429,38388006922709194668089380),(435,12913288357382577635358),(436,13503584177088541573166),(437,122610245099616),(438,140202699612256),(439,140202699579488),(440,9408979008708549451930),(441,139652943790294),(442,4685936917166798069833),(443,279804977834501421714704400429),(444,572013784035156041),(446,1144030865664778292),(451,122610379333728),(452,122610379268192),(453,122610378874976),(454,9445732885817342951520),(455,8191345279406278180960),(456,9445732885817342558304),(457,9445732885816805687392),(458,141304157569121),(459,9445723876418527690848),(460,12544240881519320178708),(465,107598567364772951415431204),(469,13134644792563807625284),(474,11879686313),(476,103367511472574634396368969),(477,15237474524030059561033),(479,1693415589211283529),(481,1139543209426657333),(482,8523522113),(485,15053110669932885622814),(489,9445877012549283946641),(492,15495814521550950719530),(494,13134590746069945851940),(497,1711436585058664493),(500,14020088508101261893661),(507,1139541012483776576),(516,140203907162265),(517,63473212944552258649313757467404009478),(519,38387896287284599861321796),(521,1603340847884836900),(523,110512731136145),(525,25233858648),(527,106389641527148872540430368),(530,500914421643819637894367853433639535886352),(534,16980353237),(537,9445872496856035664072),(541,9408924974860010651824),(544,945881095376780154737839562781),(548,1896082521251790898),(553,102763085447249917576388681),(559,1148557009375559900),(562,13909331477518141268041),(565,2576128491667288936085706539925510),(570,37782916756040582982565917),(580,1697892797673504800),(581,13909417055807807012958),(585,1139505823681511448),(586,77380144848939819975647328),(591,141304359002208),(592,141304358903904),(593,141304224686176),(594,1693418337856053321),(595,122060287959240),(596,141304291786849),(597,140754468438112),(598,25390246441303524050518020),(599,12618036868861838139465),(600,1787965337157812228),(601,13423386765),(602,1806001730732261442),(603,1783450743219552262),(604,1841997538375368710),(605,209464884789336),(607,3514709),(608,98966247579700),(609,3547417),(611,3318025),(612,2760969),(613,14757800630218742456338),(614,116558433886297),(615,124826092376219787238793261),(616,206715166138455),(617,15385134061505196023827),(618,309521886412729833204916756540),(619,37783101291044111588491323),(620,77380144776882224662519904),(621,45943867181362713605971992),(622,9445818464107209818285),(623,115465033918153988414038086),(625,3252519),(627,3350823),(628,3481929),(629,3547437),(631,195717633671204),(632,32039854976030797620887556),(634,111225344864159680141041701),(635,3481969),(637,3514697),(638,117661167190105),(639,13422633063),(640,140751716122689),(642,1153060608667197536),(643,16174882985),(644,3547457),(645,1693418338057461833),(646,106390158035981287140491293),(647,3219805),(648,3252549),(650,860261),(651,1769972933713297474),(652,13208332683068834390054),(653,1783483732595408962),(654,77380144848939819975647377),(657,138548666662977),(658,815235103759802426),(660,1245237),(664,113945870599076777038479420),(665,959366236901441560),(667,12147990681),(669,9335007368334032437397),(671,255046176864330879080394727460),(673,9335025395927688126617),(674,837764099160416317),(677,37783285762988449653432361),(679,990909029164490905),(680,16980353120),(681,13134563722822712401961),(683,1085460429129973784),(684,65289669010057028514988185),(685,12147957897),(686,3514721),(687,45943867181362713471713304),(689,3088741),(690,2576128492272046993798200480104454),(691,1860056473280626782),(694,37783433399998031182954556),(696,1153060607123488864),(697,9445872508950931742893),(699,13909331476968385454153),(700,1860056473280454743),(702,1139528917520195737),(703,311994743918519630106273644550),(705,54503702640835042062978554688285376516),(707,1720444884228038715),(708,66498299663731186489049236),(709,302088502672506680650905305108),(711,257522056758420681496205754388),(712,14631403584),(715,1085478022726099097),(716,314473646569925401349070766168),(720,15237542081323072151637),(721,14093884494344469569567),(723,13208400242012121243718),(727,38388006927212794295459876),(729,1157564200911765568),(730,1697925786243924028),(731,1715979767172104293),(732,111230473072526271699230765),(735,6235684123780976279576),(737,139102516584605),(738,9445872495206566789216),(739,7859218291844841676948),(740,1139527813981962336),(741,65289410742128094764662880),(742,1139514621720789050),(751,56496267075459760903946180644961493012),(752,974901),(762,13134644787616005259309),(767,107599010095646715792498733),(768,14020097521898996146236),(771,311994743918519654298616873006),(773,12544348967910376710164),(778,12080971841),(779,6678478005603636936732),(783,1139531665762648237),(786,1837526928123854914),(788,1085478022927425689),(795,119861063262405),(799,32039854976032446888329220),(801,14020088499304699232315),(809,262470491963644309505084358662),(810,1153060607123480749),(813,3911101602428839051268),(815,990911779286196425),(820,140754468643004),(821,139104396091610),(822,32040260867454665727557638),(823,1878060425020088393),(825,851279839670779932),(828,107598198429891477224431661),(829,703168077861741313346922250257),(832,14228119617),(833,1693418337856061481),(836,269901457261869364898015789060),(838,119),(842,1148534461601636436),(844,13134568226422340165709),(845,1139543212715376736),(846,12544673261168609632338),(847,13872483030314798194713),(849,7416352313939464454240),(850,1612345297286537254),(852,92369177813016),(853,77380144776890473952575584),(855,11275534401),(856,139103052496924),(858,109962505429064),(859,77380144776888824685133920),(860,527407191603070202755018334268),(861,72845750530552538885849184),(862,11342717064),(863,77379443782593024921575520),(864,206724293115992),(865,1139542661952045152),(866,38387748672793565217874005),(867,14020363260116339490876),(868,1711462424790261820),(869,1245225),(870,12080971840),(871,851282596235280429),(872,95668317397088),(874,1139540462392541280),(877,131957301927981),(878,131951663964272),(884,34155954888309351930929197),(887,131954818490504),(899,94569274802213),(900,1966185),(902,117657945514073),(903,13134644787616005070884),(904,106389641527145573267013661),(905,206715770167384),(906,3547421),(907,140199545086105),(909,12617949205),(910,3416405),(911,1711506409349546048),(913,3481957),(916,1482773),(917,3383655),(918,999920078253670556),(919,1044931881915850897),(921,132502493798545),(922,14295670937),(923,109961363914817),(924,3416445),(926,1531274456747122755),(927,117110606307485),(929,11275501633),(930,309521886412743344003530326045),(932,1157564200911634496),(933,1139540462392541341),(934,995412074270556213),(935,3449209),(936,3383679),(939,309519165960714326864380264496),(942,1711436585059000412),(943,1153060607123488925),(944,118761551200325),(946,106389051208818866430148639),(947,3449189),(948,70125556755956282309157000),(950,1139540462392541248),(951,1697916440126726180),(952,797230050293841964),(955,1531271707766587412),(956,1139541012482883628),(957,1139514621720789020),(958,2924885),(959,96218878648456),(961,1711436584052031547),(962,14020097521898190503981),(963,228706338275416),(964,16980025517),(965,140754468577477),(966,140754468634821),(968,14832795845),(969,1482813),(972,1715941285406097502),(974,1139529467276009625),(976,16980025501),(977,14295670941),(978,1153060607593193629),(982,1139541012483276864),(984,132504641413256),(987,1711436585864364092),(988,140754468700269),(989,132504641413273),(990,103364293984280),(991,3449173),(992,14056833363716612964372),(994,12618104422856315822165),(995,1711437685778645052),(996,111225344855152483302244369),(998,85768954241052),(999,1697925787183579196),(1000,37783433399998032055566396),(1001,3383639),(1003,4686035998007800537148),(1004,102766848583040953855057940),(1006,102762421346442267177951261),(1007,4353918047336593555492),(1008,1950094376806252576),(1010,108203546837467422882717769),(1011,1715930838636208196),(1018,32644834507273716128882708),(1021,1711436585125814331),(1022,138553096503420),(1023,1139532766214004890),(1025,1711436584387567645),(1028,1693415589076992087),(1029,14647012064539806056452),(1040,84118612910144),(1042,1715936336127238232),(1043,98964435607611),(1045,92369245093928),(1048,689120568486387776),(1049,132504641470633),(1055,15385052987366054371333),(1056,37783433399995283477856344),(1059,15385147564608570368041),(1063,990910679573168328),(1064,12550840493),(1068,3800484190580992712740),(1069,16174620808),(1070,267426484283608802176017252420),(1071,292182262422707962826025648148),(1072,106390158035981836896362576),(1073,1153060607526346940),(1075,1153060608666935469),(1076,1153060609002479789),(1078,1441240395807162416),(1080,15237542090670196015154),(1081,13208440776058035019846),(1082,12482723893),(1083,1711436584387829820),(1085,1860056473280585831),(1086,11611218056),(1087,38387896287284599928447024),(1088,1878060425221546052),(1093,215507366379559),(1095,76473450488725851323400348),(1096,1153060608666992733),(1097,131953207877785),(1098,106390158035981287140098077),(1099,1711436585059000380),(1103,119860458913820),(1104,138542559174685),(1105,17046683701),(1107,116559507521601),(1110,13134644792563942072356),(1114,15906537669),(1115,14020097521898190544941),(1121,9335038906727107461268),(1122,127556771979416),(1124,37783433399993083649261628),(1127,108203214751036998446268454),(1128,16980074677),(1129,102762421346442267177754649),(1131,1753113),(1133,1860056472676524091),(1134,1474585),(1135,1878069772278399068),(1137,1153060607593242805),(1139,139652943814870),(1144,37783433399995283477897301),(1152,1474601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292840,get4 s2292840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ec06081890ba5 0x129a060c635034e 0x1520d3c2dd06de 0x4f407b41b38422) (w 0xa9210dc3a50752 0x854210422d85ba 0x95620388730736 0x30631a81810181)) (q (w 0x25a09ac1210269 0xfc00e80510d3a 0x1f4200ec28705de 0xfac31240518086) (w 0x171a131c75d08de 0xb7415442a180f2 0xe5c24b838e854f 0xace3ec84828557))) (q (q (w 0xe7a15ac3fb0e95 0xf1c1f382c181e2 0x81c2c48542866b 0xd2c05380e105d6) (w 0x230c3d640a780ee 0xde4349834d08be 0x1dc11080a70562 0x4d448085290c32)) (q (w 0xd2c109868f0242 0x165425240a782da 0x178434583350492 0x7d4060857d0d0e) (w 0x153c29441358a52 0x29e1a580a7026a 0x1a1405385c30c99 0x4d61a58232814f)))) (q (q (q (w 0x4d4103c1850c99 0x1a1418482030bb2 0x8ce39f8684826b 0x1f22160c3c10581) (w 0x4d415a430982a2 0x8cc32681210d0a 0x29c33f86850ebe 0x8ce03b8528826b)) (q (w 0xd2c29482ed0551 0x193411981d50c9a 0x1a1409a867f03aa 0x51409940a7814e) (w 0x19fc01082b10206 0x784349876f094a 0x14a448086190442 0x76434783e70782))) (q (q (w 0x5b42f0812101e2 0x119c20741338182 0xb64152874903ea 0x17641588713057a) (w 0x54410a813e826b 0x21cc25484230842 0xf9c20c8487080e 0x21416f83ce827f)) (q (w 0x4fc34981e502ca 0x3cc1cd81f5054a 0x10640c5839d0562 0x13dc1e080c107ce) (w 0x16542cd872b0492 0x3041f381350b26 0x41c2188102826b 0x460088088827f))))) (q (q (q (q (w 0x167c261818b027e 0x34c22583b108b2 0x128c15885d905b2 0x1e409a868f0b66) (w 0x173423d85fb00c6 0x5ec05381330c9a 0x1a2c05381330c9a 0xa2418a8298814f)) (q (w 0x7e439e829e8267 0x4d61f783e10e3a 0x15fc2bd835d0a2d 0xe9409e856506d2) (w 0x1a2209fc00f119e 0x2c4059830300ba 0x8541d080f3024a 0xf1c226800f027e))) (q (q (w 0x7b202ec3ef07c2 0x1740f783a1023a 0x35c0db83850702 0x167c38a85090dd2) (w 0x164c39585950492 0x11642ce855d04e2 0x17616b844d078e 0x1cf42fe85c30d2d)) (q (w 0xfb4350871d00ba 0x7bc1d080f10c9e 0xb5c22c85950492 0x7b202ec44d078e) (w 0x474091805d06f6 0x7c40f783a10432 0x1654124859f0a12 0xb5c22c859d09f6)))) (q (q (q (w 0x139202ec44d078e 0x2c610d8583098e 0xe84091811d0911 0x11642ca82490736) (w 0x4761e3844d05ae 0x18520a8c1930ba9 0x5960a882210c2e 0xa64145828909e1)) (q (w 0x18b411586148327 0x1e8c2e741d98442 0x7640f8c5e30baa 0x8741bd81930457) (w 0x13142c180170416 0x167427d85950e3a 0x11642c9872b001e 0x36c06b844d05ae))) (q (q (w 0x8840f8401781b2 0x17cc2be862083e3 0x7c431686230ba2 0x8ce187829883e3) (w 0x8cc0f8820b06b1 0x5c28b81db0522 0x17408e80d701b2 0x3cc1f683e107de)) (q (w 0xe841cd80eb01e2 0x1654124871d0fa6 0x11642c9872b001e 0x5e1e3844d05ae) (w 0xe9409e828f0019 0x104a02ec44d0416 0xda208cc11f0232 0x47628b857b09be)))))) (q (q (q (q (q (w 0x7bc28c81fb00b9 0x164c3e9872b002e 0x11341e382d708b2 0x1d44374811d0aa6) (w 0x7dc0f785950492 0x4f43e98359002e 0x1cac28c820b074a 0xf1c16b84590b26)) (q (w 0x1b24303411d889a 0xfb445b81b90622 0x6240b2411f8226 0xe0c10a821a827b) (w 0x67c0d8813c83e3 0x8ce17b83828363 0x8ae0c081890455 0x7dc08f811d03f2))) (q (q (w 0x165439c801703de 0x11341e382d708b2 0xdfa138c1870dd2 0xdfa144c30105f6) (w 0xf2a147c2ff05f2 0xe141bf80d10186 0x145c22e8463065a 0x99a061c50f0512)) (q (w 0x164c3958271030e 0xb5c22683c708b2 0x4f6087813c84cf 0x145c1f083d90302) (w 0x16742ae874f051e 0xf62144c44d08b2 0x11643a783e1027a 0x8cc1c2413d889a)))) (q (q (q (w 0x34406d84b68467 0x5a409e86250466 0x139c144816103b6 0x1574061826709c6) (w 0x7e40f7800f0b3a 0x85408e81fb03ee 0x1cac13883a5030e 0xb5c22c80170b26)) (q (w 0x61c445844d078e 0x164c3958271074e 0xf1c22682d708b2 0x7b40c381b08187) (w 0xfb40d6816481a3 0x165439c82490bfe 0x30c0a380d101b2 0x142400b81f9023a))) (q (q (w 0xf1c16b84590b3e 0x7e408e822b089a 0x122061c187002e 0x35c22683c705ae) (w 0x145a024c0c3036e 0x138402f806110e2 0x46c07b800d015a 0x34629285d480bf)) (q (w 0x86a06cc2211055 0x3206dc51709c2 0xf84209805f0136 0x164c39588cf01b6) (w 0x61c0fd82490e2a 0x167c06181b701ae 0x7bc0fb8049028e 0xb5c22c8595002e))))) (q (q (q (q (w 0x342006c44d078e 0xf5c0cb805f81b2 0x181c0c4818107aa 0x8541c183610196) (w 0x1ba408f800d0416 0x165439c85930282 0x7dc0f7859d0aba 0x6dc06b8187002e)) (q (w 0x11640618049028e 0x3622683c705ae 0x104c08a819100bd 0xc8406580b707c2) (w 0x82c10a83850706 0x50400683a5074e 0x165412485930e56 0x7dc0f7859d0aba))) (q (q (w 0x6dc06b8187002e 0x6240c08049028e 0xf1c16b84590186 0xc4c3b2400d889a) (w 0x11642ce855d001a 0x35c22683c705ae 0x15740f8400d8186 0x3c25b84e30b3a)) (q (w 0xb5c22c85930e56 0xd9a05bc3c7089a 0x3dc28c83a7081a 0x138c25c85550ca6) (w 0xf1c226800f096e 0x8cc10a813e801f 0x3405b800f046e 0x61c0248147029a)))) (q (q (q (w 0x7bc0fb80c301ae 0x1674395855d002e 0x1ba416b84590b26 0x5ca006c44d078e) (w 0x63c02f400f878e 0xdbc01c81e7116e 0x8842f285d50576 0x188c04185d0802f)) (q (w 0x17ba00bc0170093 0xfc25180170f32 0x216c04a8023072e 0x9041e7827d0676) (w 0xdbc1b58039118a 0x17540bd82bb06ae 0x12411085e30bca 0xb742f24017841e))) (q (q (w 0xb9431140498bc6 0x62400b80490442 0xaea00bc44d0302 0xfb40d6405f85ba) (w 0x84c0c38016812b 0x19e40f640b7801a 0x167c2ca85090492 0x11341e380b704c2)) (q (w 0xb240f9805c816f 0x14641e380eb089a 0x9e426485828187 0x12c38983ef0312) (w 0x13ec2c9839b0432 0x15bc2ba872b0492 0x82c164800d078e 0x13a40c480b08197))))))) (q (q (q (q (q (q (w 0x3ac06580c30a82 0x82c164844d078e 0x1cac27d80b08187 0x15842b481870312) (w 0x11341e380c30742 0x3a058c20b0592 0x11341e380b10486 0xc0407f400f8592)) (q (w 0x2c63e9828d02c2 0x1ae0fc81fd00d5 0xd3a061c2bf0531 0x1b4401e40cb8076) (w 0x112c412878481b7 0x1ff41a2889e81ef 0x3fc1a0825881ff 0x4560c485e481ff))) (q (q (w 0x116208ec1890bd1 0xd430a411f8916 0x36a09ec1890baa 0x11342d340db84fe) (w 0x4e4210413f8e56 0x342ee4147884e 0xac20a6c3cd0562 0xe1418f8565081a)) (q (w 0x5961ff843504d2 0xc7c0cb810f0ac9 0x9a43ff83850132 0x11e41f884390482) (w 0x53c2f6814d02ca 0xd5c1ff8139028a 0x123c24681ed01aa 0x5043a885090aba)))) (q (q (q (w 0x176c2c9859f0b3a 0x66c002844b0b7a 0x74c060818b01ae 0x17540e485d708ce) (w 0x17c422580bf0a52 0x17a4026855e8133 0x34205fc5ed0bde 0x346233845b0a52)) (q (w 0x9041cd81f50211 0xcf436a861f07b6 0x53625486688273 0x1b541ed83b710fd) (w 0x5a60c085d482cb 0x53c0b9c0c10f12 0x3442f5800502ca 0x17540bf80c081a3))) (q (q (w 0x3420b2c1c9039a 0x121c2f48165029a 0x34620c85eb000a 0x20406085290925) (w 0x13dc2f483b7080e 0x3442eb85870b76 0x136c2f740d18bd6 0x892068c5eb01a2)) (q (w 0xaf427e82110e1a 0x123c1078350829b 0xe6c0fa814d0a0e 0x16942d587510ece) (w 0xaf4225804d08e2 0xec422d80d10bda 0xcec120414d8bd6 0xaec1b58005054a))))) (q (q (q (q (w 0xaf42ee82d7041e 0x5fc259813082ff 0xfb4060815f07b6 0x20cc06885ed029a) (w 0x5341f680c102be 0x13f2098c0d10bda 0x3040af81311066 0x3442f6814d07da)) (q (w 0x4c635485ef0bd2 0x213a0a6c7890181 0xaf41cb86b704fa 0x1774164801682ff) (w 0x3ec2f58005052a 0xf4c07340178d5e 0x3042f4817f002e 0x121c25185730f4a))) (q (q (w 0x4c406885ed000a 0xb5c2ab40178d5e 0x1abc06885ed002e 0x5a40988005085a) (w 0x177402e86a4802f 0x3ac08482e90092 0x304120800703ea 0xfcc1f884130736)) (q (w 0x176c251850507b6 0x1cac3e98005052a 0x11642ca82490b26 0x17600b844b0762) (w 0xba402487e50bb9 0x175c06081650272 0x17b420385870102 0x1d4412484f700ba)))) (q (q (q (w 0x164c2ca859b0e56 0xa5422583b108b2 0x17a41588017000a 0xac407b85e88093) (w 0x17bc0dc801700bb 0xfc0f340d18092 0x41408183cd0046 0xac40a485ed02be)) (q (w 0x14a40c585d510a2 0x17bc22d80d10182 0x12600b84870092 0x4142e783ad0e89) (w 0x3460bb815f03a2 0x134068805d0181 0x14a40c585d5017e 0x11b402480170896))) (q (q (w 0x2642f4404d88b6 0x12424381d50b9e 0x6042ea804d0bde 0x6043de4017802e) (w 0xc40604017802e 0x142c1b785e48063 0x117a026c3c7094a 0x82c09f405d8aa2)) (q (w 0x33422c80b70b26 0x151401d8393057a 0x7841a783ff0856 0xcc42ea849b0f4a) (w 0x304120818106da 0xef434683f307e2 0x26602e85d90562 0xf441c9804f10b5)))))) (q (q (q (q (q (w 0x56426e843b0932 0x11c418683ed0182 0xa142ca873908e6 0xaec27e40b7869e) (w 0x84c0268459057a 0x11c41ed80b6809b 0x175c2ec84610346 0x1342ca873903c2)) (q (w 0xac41de8213041e 0x26604c85ef0d1a 0x1e8c05bc5290ba9 0x68c2e786430bc6) (w 0x7842eb85d91006 0x83c02685950e72 0x1a3415883bd0426 0x340b9404d8132))) (q (q (w 0x17bc04c82b10bb2 0x2662f4804d809a 0x10a4120836d0935 0x1544251845f07e2) (w 0x128c215849a817f 0x3361f8824106da 0x13c10888b50451 0x17741a782e905c6)) (q (w 0x14c2f480bf009a 0xdb406684a3071a 0x154434d83f10482 0x12602485d8809b) (w 0x13602680538be2 0x982029c49f00a5 0x2fe1e083a30ac6 0x14c05b81d30955)))) (q (q (q (w 0x34602984aa819b 0x212084c55108f9 0x14141fd878b045a 0x14c066804d067a) (w 0x5ec05b80d10a76 0xedc07c404d816e 0x141c04c85dc80a7 0xdc432f4099893a)) (q (w 0xb5c2ee80a5085a 0x17b402982bd099a 0x1e842e780d70132 0x5c2f8868d009a) (w 0x1e24060819f031e 0xac40c585290baa 0x14a42ea8525010a 0x21a4060405388da))) (q (q (w 0x2de43e80c08133 0xedc1af84670b31 0x14e02985d8819b 0x302068c0170bb1) (w 0x4d41cd413183a6 0x9840fc85950492 0xbc32b4135878e 0xe3413983728273)) (q (w 0xbbc251833d00f2 0x136433f413f84fe 0xfda012c0250bf6 0x74c43384810662) (w 0x59603c82a68293 0x47a0b4c2730ef1 0x47e2258407076e 0x17620b9c2210c31))))) (q (q (q (q (w 0x60c06c818105b2 0x4b406040d9858e 0x5fe42880c0825b 0x19820c7c1810d1d) (w 0x646347818102f6 0x1d40cbc18f0cc1 0x62434741918322 0x6460c885ed033f)) (q (w 0x1a3c0c087350cc1 0x6c40c485ec8363 0x1cba0e9c68f0363 0x23241a783b5075a) (w 0x118411086dd0586 0x68438081dd064e 0x17b40c8860d0cee 0xaaa0edc68f0312))) (q (q (w 0x1c5c04780590d86 0x794368834f02f6 0xf142f6870303b6 0x19840e986d70312) (w 0x19840bb868f0302 0x1f820e9c68f0302 0x9dc38b8539028a 0x6242f6822100c6)) (q (w 0xc6c1e2870302f6 0x198433b81a10dae 0x18340e980d70302 0x1a3c0d8868f0322) (w 0x1cd436b419183c2 0x1a3c0c88703078a 0x6460cb819f0bda 0xf1c0fc853104c1)))) (q (q (q (w 0x61c315419785a6 0x3020cfc68f0322 0x72c06041a183a2 0x57e0af80c08363) (w 0x3020aec15d0181 0x73406041c5838a 0x7361f980c08397 0x7720e8c3f50181)) (q (w 0x4bc06041d38226 0x75e0eb80c0825f 0x3020edc11307f9 0x564060402d805a) (w 0x31606280c082b3 0x3020eec1130a89 0x9b406041ef86aa 0x7ce089823a83e3))) (q (q (w 0x3020fdc5970181 0x55c06041eb83d6 0x83e089870682af 0x52a10ac1130e3d) (w 0x44c363414b8226 0x86e1da80c08433 0x302112c6550181 0x1374060422b8786)) (q (w 0x8de3bf80c0845b 0x16a053c113014d 0x524060405b8226 0x44e0fc858e8183) (w 0x1aa08ec11d0d15 0x57438b406b83fe 0x1a414d4149869e 0xa8c3c8415d8516)))))))) (q (q (q (q (q (q (q (w 0x63400084f88477 0x1cc036807100d2 0x6360c8862a8003 0xa0a030c0610995) (w 0x11d2121c51d116a 0x70c182425987da 0x8f41b9823084cf 0x17e2118c2a5040a)) (q (w 0x1ce412d423d83c2 0x61c0a485f284b7 0xf1430881890b9e 0x1842111c2230bf6) (w 0x20c2e7426d83c2 0x8f2138c5fb0312 0x11642ca87390ff6 0x18441618223089a))) (q (q (w 0x18143e685fb078a 0x74022422384e2 0x165438e85930fa6 0x1f4c00e834e847b) (w 0xb0c2ca871d0b26 0x9c60c085fa803b 0x102430683770c11 0x88c307814d03b2)) (q (w 0x9c42fb83c50c22 0x61c2f981890b9e 0x1f4c15b41d98bf6 0xf42c9801d06ae) (w 0x183402c808f0e26 0x1b44204871702f6 0x8840f2834f0586 0x6242e7844d052a)))) (q (q (q (w 0x88c307849f0bf6 0x740c385f2803b 0x184413885f703b2 0x125200ec5fb078a) (w 0x53405d405982be 0x9b205dc5fb03ba 0x183c00e80bb078a 0x7615885fb0446)) (q (w 0x2ee236833101fd 0x7430181890a65 0x3fe01080b6803b 0x12b2097c3db025d) (w 0x7661ce839b01e6 0xf8a00ec01d0bed 0x14442a4832d0372 0x6612280190656))) (q (q (w 0x720eec1b90645 0x6b200ec5fb0302 0x11341f683b10976 0x142a111c2b1035b) (w 0xf242a54245878e 0x9c60d7878284db 0x1a4c01c81870c5d 0x8fe162823e8073)) (q (w 0x70419380730125 0x25c00d80448127 0xcfc00e42738da2 0xc6018801c84f3) (w 0xe601c88a30cc9 0xf203bc0770039 0x180213ec39711ce 0x38400e4195832a))))) (q (q (q (q (w 0xcc43bc847e8507 0x6fc34842898902 0x63c0908039078a 0x24c22b8474831f) (w 0x92049c3ed01e2 0x92146c2cf05a6 0x11640b983c70fae 0x1d3c049828d04da)) (q (w 0x1a440f987850b56 0x120a012c3c50bc2 0x199c0e780a30f5a 0x44c2b08063021a) (w 0x60c0b982870742 0x136433f83c703f2 0x9407880e1068a 0x24e00e83c50d1e))) (q (q (w 0x5cc28a85e10d89 0x63c0498183078a 0xd1426c40938072 0x24c16782d30cfe) (w 0xf143478025003a 0x5ca012c039031e 0x19fc1e381830226 0x11142bc409381e2)) (q (w 0x6cc166808b0a5e 0x3c430c8173055e 0xf1403981bd0126 0xf1434780250306) (w 0x3c412c40258072 0x15c444785048117 0x156c0c540938946 0xb0c08b40a38c2a)))) (q (q (q (w 0x44e38e878681c3 0xec4070861b0bbe 0x7403180a3089a 0xf1401c834f00ea) (w 0x1d0c03c86210586 0xabc10886150316 0xb0c08940a38562 0x20ac0518626822f)) (q (w 0x3c15840a38316 0xc6c00e400f83f2 0x63e031807504ee 0x18620d9c5370039) (w 0x3415841bd8146 0x3cc195839a84b3 0xfb40ee870f0652 0x1ce418b83e30492))) (q (q (w 0xa3639f801c84db 0x186203dc07b0039 0x1d34348428f84a2 0x140434242918c9a) (w 0xcc41a08590853f 0x3942a883928547 0xd3c2518189009a 0x11f439687ac81cb)) (q (w 0x78425182a30832 0x394151839301c6 0x396251834f007e 0x3960728285069d) (w 0x19ac072838708bd 0x32a072c0e506da 0x128c120836d0662 0x17602e83f101ca)))))) (q (q (q (q (q (w 0x32e34583c50da5 0x7aa072c0250a51 0x422153c4a3068a 0x42612083f10946) (w 0x128c14f83c50d99 0x193215ac05d0072 0xe406583c501ca 0x1742518419053e)) (q (w 0x39402c82b481cb 0x3cc34440e58946 0x19f41d884ef0736 0x9434240f38b82) (w 0xad606580050c9a 0x19fc15881f90081 0x11f2020c687050e 0x19343428025039a))) (q (q (w 0x106415bc0cb000a 0xe425181090662 0x171215dc04d00ba 0x13415d82eb0d6e) (w 0x44425181090662 0x21c0ad818a8577 0x140215dc2bb057f 0x14a432642c5878a)) (q (w 0x14020802e85bf 0x13417582ef0196 0xdac0ad81bd057e 0xe5c1c982bd06ae) (w 0x44415d847d085e 0x112c25181090662 0xa72020c05d0072 0x64c27880ab0516)))) (q (q (q (w 0x49c095810f0056 0x12fc10e80150202 0x15ac2b484eb09f6 0x19fc0fc82d3073e) (w 0x170433e826904fe 0x43c27840158792 0x1c403480ab0252 0x12fc3bb83250532)) (q (w 0xe7c2b5856909d6 0x1a614381f905a6 0xd5c1ce85a10ac1 0x19fc177838d00e3) (w 0x20c34380690586 0x7422582f5002a 0x66c23e83db0672 0x83c2e685c10cfa))) (q (q (w 0x12040de83c90132 0xe425181090662 0xdac396401580ba 0xf1c00087f48157) (w 0x2ac34386290cfe 0x19f42e0801501f6 0xe40658005005e 0x74471804100ba)) (q (w 0xcc423e83db0672 0x602681090946 0xbac0b2813f0461 0xcc402e804d0002) (w 0x646b84a30212 0x19fa002c0870315 0x238c05240158a0e 0xce4000836b0616))))) (q (q (q (q (w 0x625181090662 0xb740c2837d0c99 0xe4401d80e6805f 0x402e84a3005e) (w 0x21c084833106d6 0xe4405a84808077 0xcc41b5830b0946 0x17401d802f0212)) (q (w 0x20c026402f8002 0x10cc15b402f805e 0x39201dc0390832 0x10600084a30a0a) (w 0x24a055c2b50071 0x1040e680ab03be 0xec13f827d0da2 0x17425183310832))) (q (q (w 0x424026802f0002 0x7ac3ce80aa8077 0xcc420c804d0076 0x402e84a30212) (w 0x21c1e282de8077 0x128c01d8001053e 0x1ada049c05d0072 0x15c421982a900fa)) (q (w 0x401d80870126 0xee25181090662 0xec17581890091 0x124103805d0072) (w 0x17401c800105d6 0x614024407d8076 0x19343428419004a 0xe403e80cb0002)))) (q (q (q (w 0x162c158402580ba 0x21d40fc846702ce 0x740e5867f00e6 0x73415384830082) (w 0x19343428687004a 0xec15e802f0002 0x424198807d0196 0xb1402e80390946)) (q (w 0x128c02e803900fa 0x5ac00484b08003 0x9627f82b08013 0xbe1c6827b0481) (w 0xe201dc1890cfd 0xc9c12e4041834e 0xcdc00e404988c2 0x1f61f084ce80bb))) (q (q (w 0xe2049c0c70039 0x128401c40ab86de 0x31e02a86a6816b 0x1402072c1e10071) (w 0x52401c40e7893a 0x229c0c485e30d02 0x35c16380f88203 0x426110844f036e)) (q (w 0xe4084849f0a01 0x40436983c10d02 0x42612f81870c42 0x424087c7a10039) (w 0x882084c1810cae 0x1a543e84111889e 0x178c110844f0372 0x188408486d90312))))))) (q (q (q (q (q (q (w 0xe43698101030e 0x8ec2ac41278d02 0x1a9c14082110556 0x49c15e82c9012e) (w 0xabc1a786d10036 0x6242f1822103ca 0x60409c8109072a 0xe420c81870c42)) (q (w 0x31c2f141098d02 0xb2c16382c90422 0x31e12f8221055e 0x1a0401c84a10a01) (w 0x62093c109033e 0x77443b826d000e 0x6e41f685f5073a 0x1b62003c7390492))) (q (q (w 0x49c006800701ce 0x1a5c1d884590b2a 0x1b4c08086810072 0x113c1588109033e) (w 0x1e084819f018e 0x229c003822104bd 0x660e3801c800f 0x4f2063c1b10039)) (q (w 0x78c01c40e78302 0x1b406980b28203 0x42624f80388167 0x72093c36d0071) (w 0x40cf40e381c6 0xb0c10684a48253 0x4e6345867f0257 0x1a1209fc90102e5)))) (q (q (q (w 0x61c0514149800e 0xee16d803a8147 0x4fa0b2c2ef0d7d 0x112c34f413f81ce) (w 0x64e22783b882d7 0xb02001c0030015 0x68c26b400b87ce 0x36e17780da8347)) (q (w 0x2ca03ec46900f9 0xb3c0b840b38636 0x29e14a80a682e3 0x332058c4550161) (w 0xb241ba40cd88a2 0x6c622a820c834f 0x2e20b1c1630485 0xb4c09a40b9883a))) (q (q (w 0x71e368823c826b 0xe20e5c49d0071 0x105401c41dd8932 0x78e0f2803883c3) (w 0xdca01cc49b0071 0x121c0f341e5890e 0x7ae24384a883cf 0x72106c3490039)) (q (w 0x75400e407580ea 0x73e0e7801c83ab 0x7206fc0df0039 0xb400e40bd817a) (w 0x75e0eb801c805b 0x29200ec1a10039 0x2a403f40a58152 0x68605481d280ff))))) (q (q (q (q (w 0x199a054c0a90d9d 0x78c02241d381ca 0x2ac2578686843b 0xa1c061423186ae) (w 0x90e1a3847c8187 0x93c427425d8292 0x83402e8590849f 0x6a60d481d2841b)) (q (w 0xb8202ec05d0551 0x9e4154425f80ee 0x9e6173821084db 0xbc213dc131040d) (w 0x8d43db427d83f2 0x1d9c25f85ab053a 0x17841d5864d0ad2 0x9f42ca8459087e))) (q (q (w 0xf941e382d303f2 0x1ce415642358d16 0xa2e23081d284fb 0x5dc0cd86010fa2) (w 0x1ce41f2827d0d16 0x9f6345841b0b2a 0x74a14ec08d016d 0x1a2c0d280f101da)) (q (w 0x1e432680630562 0x23442d86ee81db 0x3b4347408d8426 0x41c08183cd028a) (w 0x236046867f0042 0x3b634780010d21 0x79a046c08d0539 0x5fc0818023007e)))) (q (q (q (w 0x8e046815f05be 0x15b201fc08d0a51 0x199c348819b08ce 0x19340bf814d02ee) (w 0xec011868f007e 0x8e225808d0bb2 0x91a01fc31b0269 0xfbc18f802b03ee)) (q (w 0x4d603a81748057 0x1a340d2c25b0f0d 0xf2419781491042 0x1864480868b0b22) (w 0xf6c18680010d22 0x74e051818b04a6 0x79e225845b1191 0x91e0f187330089))) (q (q (w 0x1a442ca845b11bd 0x1ad412383c504c2 0x4108805509fe 0x88422782af07b6) (w 0x74c18681490562 0x1cd4073859080ab 0x15602a8253065e 0xd6a123c2d50bb1)) (q (w 0xa76348868b0386 0x116214fc5230d21 0x116c42042a78b6a 0x94c18382408557) (w 0xad615580b4855b 0xad615a82ab0071 0x91a15bc0b50071 0x52415b82b50d02)))))) (q (q (q (q (q (w 0x91c2148104848f 0x9040ed832f02be 0xf6c186811d0762 0x402a829f04a6) (w 0xac40e9844d055a 0x1a8c11d86ba80ab 0x9820edc2ef0042 0xec40d24241877a)) (q (w 0x1772123c2b1089a 0x17a0dac1b505a6 0x2ac01c405f8156 0xab60fc885c84a7) (w 0x10dc18381e503b9 0x9b20eec055007a 0x7340f541e580f6 0x342136c481090a))) (q (q (w 0x1a040c482b58e6a 0x4cc03442b781ce 0x1a61f380eb03f2 0x2182015c26b0055) (w 0x159c2c94133858e 0xfac34c826284d7 0xd941b1846b0972 0xaee09f852884c7)) (q (w 0x26215fc02d0089 0x1d408e40998396 0xb160a686f68583 0x122165c0cb01c9) (w 0x88422782c30e12 0x47400380a30832 0x7416081748093 0xb2c33a82c50092)))) (q (q (q (w 0x1ab422682408093 0x1d3c05181fb0562 0xc9c33a82710b56 0x1bd40bb801d038a) (w 0xb14003811d0092 0x5ec03c811c8093 0x5d2024c049038b 0xb040bd40198032)) (q (w 0x11641d6810682eb 0x884161844f0e9e 0x63c0bd42418036 0x58c012811704e3) (w 0x53c37a81cb0422 0x1240db80d703da 0x140c110844f055e 0x32c0f180450482))) (q (q (w 0x5d40e28007023a 0x8442e583ce804b 0x1e340bd8107011e 0x6c01280010212) (w 0xabc06581e3008a 0x28c0e2811d0442 0x960e282ca8037 0x23e08e82210145)) (q (w 0x23c065c71b0c15 0x68410c85ab0f7e 0x6c37b8327004a 0x5d40db81c5000e) (w 0xb0c08540078092 0x7741cb401b850e 0x1e003868a804b 0x112024c0e50151))))) (q (q (q (q (w 0x9ca047c0df0202 0x39c34540a983c6 0x7409a4007800e 0x40415f809281bf) (w 0x165412485f48127 0x41e0ea84808203 0x42e08481d70511 0x78411681d10b21)) (q (w 0x47602685ee822f 0x1aaa09ac7350291 0x6cc0c5417585de 0x199a0e2c1bd1202) (w 0xf940d241af835e 0x920eac2c3089e 0x961c4838b02b2 0x8b20acc72901c1))) (q (q (w 0x77613f80db03c2 0xac40ee81590cfd 0x1a1c0ea868f004a 0xf244808149064e) (w 0x7760ac82b0804b 0x74c01282ef0cfe 0x1a1c0ea868f0316 0xf244808149064e)) (q (w 0x1f4c11882b0804b 0xa1c0fc82990a5e 0x1b420e9c6870586 0x19fc13f8175022e) (w 0x1b4208bc12703a6 0x1c08b839103c6 0x3f41d441178d1e 0x1cac158820b0a7e)))) (q (q (q (w 0x19fc0fc82990a5e 0x62c012811705de 0x7541618287089e 0x24040a483270d0e) (w 0x9600383c9038a 0x113c07ec3570f89 0xab208bc6870586 0x78c06d41d387da)) (q (w 0x14f40e9867f022e 0x7543478025108e 0xf2434382870586 0xc9c0c580071202) (w 0x1c2012c1c50292 0x20c34382c3089e 0xa8c1c840718292 0x1c401c81430da2))) (q (q (w 0x1c6094814d07ce 0x6ac11c877d00d1 0x234417786670cfe 0x53409480eb00e2) (w 0x52401282c30d22 0x1a1c1e4867d0b82 0x714480818b0106 0x24040c58735000e)) (q (w 0x1a619381d4804b 0x2d4348868f026a 0x20c34380250212 0x1c1e489010316) (w 0x172c0224025838a 0xcc4019407183c6 0x1acc098847f0902 0x7c4093838c8067))))))))) (q (q (q (q (q (q (q (q (w 0x61c012405580aa 0x1d43514025837a 0xeec15840eb8506 0x316062864c822f) (w 0x740bb41298292 0x1762094c129038b 0x1644093818501b6 0x16421c81d103c2)) (q (w 0x36e05a827f079a 0x19fc0e8c0e10561 0x2024347877101b6 0xb0c13b871d0b2a) (w 0xc9c32682bb00e6 0x10fc3e0846e81b7 0x1b416a81a5087a 0x7861e083e5064e))) (q (q (w 0x7540f082210bb1 0x4a406d83270782 0x75600380250292 0x11640cb82fd0b29) (w 0x7c616981f9078e 0x5ca10cc44f02e5 0xac409c822d81f6 0x52407d86290432)) (q (w 0x75434780250ee2 0x4e403f817a8273 0x1c0a4812901b6 0xbac054407f804a) (w 0x9429480a9811a 0x5ea06dc64d00fe 0x87c05b412980f6 0x21402f821b020a)))) (q (q (q (w 0x1fc06d873500bf 0x1cc0e8407f804a 0x424060864d0216 0x82411d822681b7) (w 0xe2c1c4885f0d46 0xd5c01082ef061a 0x1784093877908fa 0x19fc08580730586)) (q (w 0x1c01282bb01b6 0x424060864d0a52 0x872085c07f0d22 0x36c33f810b02ca) (w 0x193429482bb000e 0x1fc34881090182 0x234175816881b7 0x14a406d81490a0a))) (q (q (w 0x1a4408480c10c9a 0x74a03fc02500fe 0x30619382670886 0x1582034c3c100d1) (w 0xf1c0fc839b022e 0xb0c14380070cfe 0xe5c140821c81b7 0xbbc14180eb0522)) (q (w 0x1a4283868e8217 0x36c085808b0c9a 0x52401282210586 0x1c03f83ed08da) (w 0x8540ef81c681b7 0xb0c40485950e72 0x64411a867f02e6 0x1c23680db016a))))) (q (q (q (q (w 0x9407d821900fe 0x4ac15840db8292 0x3ec10c867f0442 0x42e00380250292) (w 0xabc3c6821100e1 0x42c17780210442 0x9406d86910212 0x199a038c0250152)) (q (w 0x1fc00380e50446 0x1a4403885d905aa 0x41c16f40a98292 0x1c405481090176) (w 0x2ee094864c8153 0x2a403885d9030a 0x145406080148153 0x22c32681e10d1e))) (q (q (w 0x212045c5d905aa 0xa8c34840c180e2 0x1c405481490116 0x36e012800700fe) (w 0x92c1c9804f0d79 0x11406d847d049a 0x30405582530286 0x52404586910002)) (q (w 0x1c403f8025000e 0x1c4294404f8152 0x5dc07281a08117 0x1fc045864d0183) (w 0xaec326408b8152 0x93a06dc2af0182 0x21405582dd005e 0x419e85050db6)))) (q (q (q (w 0x1c403f804f0116 0x42406d8084805f 0x1fc03880a9005e 0x13e0d882b0805f) (w 0xbbc13f80550929 0x37c073405582be 0xf041f282a680e3 0x16602c86b480ff)) (q (w 0x1641ed8515054d 0xc9c0cb807f0322 0xb0c22780710376 0x8f411040598442) (w 0x13c01940718da2 0x202407381e300e2 0xce11082c3089e 0x15435981dd01cd))) (q (q (w 0x88402c80330322 0x3942eb40338292 0x165439c87fb00ab 0x62440483e500b3) (w 0x141c39b408b8586 0x145415884590362 0x113c161808b0322 0x624019811d022a)) (q (w 0x1a406f40338292 0x1c2045c22101ce 0x1aca054c021046e 0x22c0f18071009e) (w 0x884161844f1012 0xb0c02c8808809f 0x13c08e811507ca 0x62401980b50322)))))) (q (q (q (q (q (w 0xbc04180338292 0x6d2027c007004a 0x6ec193807f082e 0x1660c4811d0d1a) (w 0x16400e802d0259 0x39c0f1821b008a 0xbc0a48007004a 0x38c1c9401d809e)) (q (w 0xa140f8830d064e 0x78c0a980450e6e 0x740c880b501ce 0x2ac027811d0d1a) (w 0x62401280070066 0x98200ec02f0292 0xb61e381f90202 0xb0c40480710d69))) (q (q (w 0xce0f18221089e 0x2d435a81db02e9 0x78c36880330322 0x1c110844f005a) (w 0x1ec43604033804a 0x3c359802100e2 0x44437282c303c6 0x1c01780250066)) (q (w 0x3540678424801f 0x2e410483a903da 0x13dc1cd85b903fa 0x16b439585090ece) (w 0x1d5c2d285b10b56 0xfb40a783af07d2 0xce19380070372 0x7e401687e70f6d)))) (q (q (q (w 0xb60dc83ed078e 0x740a48083001d 0x1f442308054801f 0x112027c44f0666) (w 0x64405a821102c6 0x6e408a81e3009e 0x474012802d0e6e 0x1c0a4801d0312)) (q (w 0x149a027c02f001e 0xa5c13a84491016 0x1d5c2d581fd03fe 0x25423081ad0346) (w 0x3941c785d7061a 0xfb42de85db01c6 0x1a3408e802d0372 0xcc0a783b10312))) (q (q (w 0xa04158801f0322 0x78c0228507008e 0x13c05582e30d1a 0x3c08e802d0e6e) (w 0x6240128007003a 0xd2007c02f0292 0x1340a6801d8302 0x94007802f0312)) (q (w 0xac40c986b4803f 0xb6143803906ae 0xbbc01e81b710d9 0xd401680fd01d6) (w 0x109c040826907fe 0x166c3e9850909ee 0x113c40485930b3e 0x13408482210586))))) (q (q (q (q (w 0x53c1f381490312 0xf0400f802f0302 0x3c0008191000e 0x15c154400f804a) (w 0x39c00782eb00f2 0x604017401f805e 0x3c0208084805b 0x3040f24033803e)) (q (w 0xb42ea803305d2 0x3c012801f00be 0xd200fc02f0312 0xce0c0802d8e6a) (w 0x7c01981890099 0x3e012802f001e 0x90a00fc08f0125 0x44c0c740258f5a))) (q (q (w 0x1134167868702f6 0x24041e482b10106 0x4d4003800f0bb2 0xbe05185d91202) (w 0xce23f88630f59 0xbe0de8005005d 0x5c42ca825b0c99 0x8641e083e508b2)) (q (w 0xe6167831901f6 0x19fa01ec0c50d21 0xf4020c1fb03e2 0x1a4418c80390322) (w 0x6a201ec0fb0432 0x36420d85950e72 0x11e34883e50c9a 0x8340638077003d)))) (q (q (q (w 0x58407a865a803f 0x1ce444b86290cfe 0x164c2ca831d0492 0x8642e084d11192) (w 0x36428a80fb0bb2 0x6740b384610576 0x524348801f0cce 0x64432685d9007a)) (q (w 0x232200fc0470ee2 0x145407d82190516 0x7c19081c101b2 0x1cd42ec86910c9a) (w 0x7e2ec803d0292 0x11843a2403d840e 0x199c0e2844d0336 0xb640bf82b102ee))) (q (q (w 0x1a4400f803d0a2a 0x7e017800f000e 0x16ac3a784d10441 0x37c19081bb08ee) (w 0xf041f28181027a 0x133418c81a4807b 0x13542df40478292 0xc842308045016e)) (q (w 0x1e4c0bb8129042e 0x39c34681e3008e 0x1c1f283c1007a 0xf600f800f005e) (w 0x11618c868d03e1 0x1772026c1fb0d69 0x57c022804d1066 0x1160c8814901ce))))))) (q (q (q (q (q (q (w 0x13e2ee83cd02ad 0x1a34190846109a9 0x1e4c39a81290bae 0x13a02ac0e702fe) (w 0x1140c88055009a 0xbc0078007007a 0x9c4110403d803e 0xf0422c85950e3a)) (q (w 0x39c1678111000e 0xf42f7802f003e 0x882022c149001e 0x9142ca871d0186) (w 0x6440fd86b303f2 0x39c06f831b008a 0x7c00780070292 0xbc01e85ef0222))) (q (q (w 0x11439a80e6808b 0x62400f803d0bde 0x534326401f803e 0x1764116802e807b) (w 0x8fc1058036808b 0x3ec10c867d0162 0x167427d85930e56 0xde00382c71012)) (q (w 0x59c01b80ff0cfd 0x11415880e50cce 0x3c2ec814d0c9a 0x81a01bc01f005e) (w 0xde00f8037029a 0x7340eb86b10905 0x136314867e808b 0x974158807301c2)))) (q (q (q (w 0x1dc407d8173008a 0x26432681cd0b66 0x26432685290322 0xbc00380370322) (w 0x5340734037803e 0xaa200fc037003e 0xde15082ed017a 0x7cc07880d900a1)) (q (w 0x25a022c3c107ce 0xaf41548199017a 0x66c33984610fa2 0x1dc022864d02ee) (w 0x1a4410c80390292 0xd201cc0fb000e 0xbc01c81810366 0x11201cc00f003e))) (q (q (w 0x9f432640458bc2 0x1a442ec82d9008a 0xe4003800f003e 0xc6434682a6808b) (w 0x4a40dc8149099a 0xf040c084c107ce 0x3c01c80450a46 0x1f3a01cc007003e)) (q (w 0xb1c28a84590086 0x19340f980f102e6 0x1a44003801f07da 0xbc07d8219001e) (w 0xc6428a81a4808b 0x86434883ed059e 0xdc33f404f81f6 0x8542d5874f048a))))) (q (q (q (q (w 0x13c0a4801902ee 0x3ec10c804500ea 0x3c0178007003e 0x116072814a806f) (w 0xc6402384530029 0x16ac3df85150292 0x52418c804508ee 0x1a44294864d07da)) (q (w 0xdc294864d0252 0x64400f800f000e 0x39a00ac02f0072 0x91a01bc0150366) (w 0xe60a484cd0632 0x6240a886b90359 0xa5403d82b10762 0x6e4073816d0072))) (q (q (w 0x5401b829f07da 0x5600f800f000e 0x1dc176805d0c6d 0x740174037840a) (w 0xba00ec015021e 0x216415840398f76 0x3ec0b980390cfe 0x7432680f1005e)) (q (w 0xe60a48007003e 0x1a3c38483e70fbd 0x3c0a482cf0072 0x3c401780fb0432) (w 0x1c00f801d0c9a 0xfc401b805a8073 0x10640e5847d0f5a 0xe4048801f00ee)))) (q (q (q (w 0x202201bc01d002a 0x1a3c38483e70ede 0x97c34382c7006e 0x193407880390122) (w 0x1c00a801f001e 0x7600a810f003a 0xde00a810f01cd 0x193200ec01d01d2)) (q (w 0x5401b801d021e 0x8bc13c8228802b 0xec422687de803b 0xbc2838190806f) (w 0x4441e080f88073 0x4d40db80d7059e 0x5400f800f000e 0x11601780e70072))) (q (q (w 0x62402280530181 0x1160738015003e 0xbc158800d0d69 0x1140078007003e) (w 0x3412c8736801b 0x114007801f000e 0x70c19082a6801b 0x36401b404587da)) (q (w 0x1461f380f1009f 0x220403587290535 0x164c2ca872b0e3a 0xf9c18d82cf0e26) (w 0x19f42e081350782 0xb42028c0510c9a 0x194044405580d6 0xc2402a81d90006)))))) (q (q (q (q (q (w 0x157427b839b0e22 0x1cac261871d0492 0x167c2ca859d0b36 0xb6406987130b26) (w 0x1762001c3c107ce 0x170407d800300a2 0xe15882130cfa 0xbc00780070072)) (q (w 0xe60068015003e 0x193409f807301c1 0x1440ac817280a3 0xe433f8015000e) (w 0x14601780fb001a 0x12202ac3db0485 0x1440a480330e6a 0x3400a801f0396))) (q (q (w 0x1a44158802f0322 0x7c07d8219008a 0xb5c00383c7002a 0x3c00680390cfe) (w 0x48c0594049805e 0x1c8c0bc839b024a 0x7e429c85350e2a 0xae43d6405191a6)) (q (w 0xd1c052847d054a 0x7241e3839b03ea 0xce0c881cb0066 0x5ec03180110205) (w 0xcc2b584c302b6 0x14a432681910bb2 0xbcc21980248023 0x1440a480d30022)))) (q (q (q (w 0xbc0c881cb0bb2 0xb5c22680450d22 0x19fc024800f078e 0x1c00f80150072) (w 0x1440a48055001a 0x113402286910396 0x64400782d7078e 0x19fc02485d9005e)) (q (w 0x1c00f80150072 0x2b2008c2b1001a 0x19b432980650136 0x224c2ec80d30466) (w 0x10040a281190236 0xc242108427028e 0x157427b802b0736 0x16742cd87150492))) (q (q (w 0xefc01b859f0b2a 0xb5c1e3867d0b82 0x9bc00383e70832 0xe400882b10cfe) (w 0xbc00f8015001a 0x614029400d801e 0x460c285ee801f 0x120a00ac515000d)) (q (w 0x4341868667039e 0x9a40b982870266 0x19fc1e68021003a 0x1574277817903ea) (w 0x164c2ca859d0492 0xb3c01b845907b6 0x1c1d880f10896 0x3400081210c32))))) (q (q (q (q (w 0xb1c3dc8036803f 0x524048825f0d0e 0x1a440008121003e 0x3415b800701e2) (w 0x42000c2b1031a 0x6000800f801e 0x200fc1850239 0x6fc00340018306)) (q (w 0x60008025801a 0x1932017c3ef0401 0x4019c00d056e 0x5240fa87688003) (w 0x1c7412482cd04ae 0x19fc2ca83cd0042 0xabc1bc84590422 0x4fc00a86190562))) (q (q (w 0xadc00380f10896 0x5606c8183001a 0x63400a80530021 0x940008183030a) (w 0x46206807c8003 0x184329809f0cf5 0x240b0813b0526 0x504003851b096a)) (q (w 0x6ac00684670ea2 0x261bc802b0022 0xac2000c0010065 0xadc076401181ee) (w 0x940008015801a 0x1a4408780018066 0x23c2012c00d056e 0x1c1f6844b0a2a)))) (q (q (q (w 0xe6006802508b6 0xfb40cd86b901ed 0x5f400383b1001a 0x524158807b008b) (w 0x9601c80250002 0x74134813302e5 0x134c2ae80f303ea 0x16542ce80a10492)) (q (w 0xb3c1d884590b26 0x170401f867f0636 0xa5434080070896 0x84158800d08ce) (w 0xfc33f80fb079a 0x1a04003844b0b82 0xe8200ec00d052a 0x57407785530c7e))) (q (q (w 0x28438e8249005e 0xf2434185930b2a 0x173400e81bd041e 0x170418d82cf0002) (w 0x1a04003844b004a 0x3440bb800d052a 0x27200ec001001a 0xb440148027088e)) (q (w 0x50438a871d0166 0x11642c9859f0b2a 0x19f42e082cf0762 0x3422582950d02) (w 0x66c2e682b1000e 0x1a04012801d0002 0x200ec00d052a 0x4200ec01d02ee)))))))) (q (q (q (q (q (q (w 0x1c00e86910386 0xa543408025059e 0xad40a4401d801a 0x9e0068001003a) (w 0x225428380090cfd 0x1d4438a855d0b46 0x164c2cf859d0b36 0x112c00383b108b2)) (q (w 0x19f406982d9001a 0x5dc2e682b10b82 0x3415b80250d22 0x260138001003a) (w 0x160048005004d 0x70c00682d90021 0x340a482b5000e 0x4012801d000a))) (q (q (w 0x2600a8005833e 0x70c35d85b70f09 0x3407582ef0042 0x1c00483ed000a) (w 0x15dc13040058002 0x112c14a86810cfe 0x4600383b1001a 0x440a480790089)) (q (w 0x241f68001000a 0x62002c0070762 0x16bc14e814b00ea 0xec400280a3041e) (w 0x34003846d0002 0x3406882b10012 0x21c283818a800b 0x70c1464019800a)))) (q (q (q (w 0x4407b81490336 0x3400383ed0002 0x1401d82b10012 0x1f1a000c19f0032) (w 0x16042d288ad09ea 0x3420383e70ac2 0x160038001075e 0x340008013000d)) (q (w 0x21ec00240098562 0x13c158400588b6 0x1c1f3864d01e2 0x4600682b70002) (w 0xf9c01b82c30575 0xac400380f10002 0x14a404682a88027 0x18640a4833d05d2))) (q (q (w 0x19fc00682b70d22 0x4400682b70026 0x3415b864d0306 0x37428686528023) (w 0x17042b2841f0192 0x51c0fb818504de 0x7a400583dd0612 0x1d44124855d09ee)) (q (w 0x164c2ca859d0b36 0xb5c122826f0086 0xadc20c870907ce 0x4006844b01e2) (w 0x2342e4400b800e 0x1a4430c81490027 0x3c405f800d056e 0x1c000800d0896))))) (q (q (q (q (w 0x60c005801f0016 0x6623282608017 0xadc008800b0c99 0xc3bd400b801a) (w 0x1c33f861902ee 0x2c00682b70002 0x2400682b70d22 0x116446d85928007)) (q (w 0x17340a482b10586 0x112c0b981770e6a 0x1a4400084190e12 0x26005800d056e) (w 0x40bb88db0b99 0x2c00682b70d22 0x1c0b585930562 0x1412008c00d0002))) (q (q (w 0xa940538203049a 0x524174833d02ee 0x19fc004811d0022 0xadc00084190d22) (w 0x2bc001800b001a 0xe0038001001a 0x143422085650815 0x2c3bd85cd0056)) (q (w 0xadc2e0867d0d22 0x164c3a8814105ae 0x51c184859d0aba 0x166c27b84210806) (w 0x1c1f3844b048a 0x1064384800304de 0x2c0bb8001001a 0x4600c81348013)))) (q (q (q (w 0x1c2400383e704a9 0x1cac000800d0832 0x13dc2ca82490b26 0xb6c22c82b10b36) (w 0xf9c0048011023a 0x1064384844b000e 0xc005800d0002 0x2601a864c8007)) (q (w 0xa005c0690441 0xac40068001000a 0xe33780068003 0x1dc40c6804d001d) (w 0x16000800d0d02 0x4840eb88910185 0xc1ed869102e6 0x1f740fc818d0002))) (q (q (w 0x112c12285950e3a 0xaca001c007001a 0x9ec0e6812100de 0x34003869101a2) (w 0x165438e80030002 0x1c3408005048a 0x18640c6800d0896 0x1a42001c00d0d02)) (q (w 0xc0008005807a 0xe0a4800d0d02 0x23c4007c19b025d 0x19fc1e3824502aa) (w 0x112c00080070c52 0x2322008c00d08b6 0x1c28a8047001e 0xc64167845b0896)))))) (q (q (q (w 0x3434087710022 0x3440c2864d0002 0x430c87710022 0xc006818d0d02) (w 0x5ec011800c801f 0x14a401981890002 0x141c008c00d01a2 0x1d840254019831a)) (q (w 0x69c1d2840d04c6 0xbac225845b0416 0xb241e385c10cfa 0x1ce412485930e56) (w 0xd4c2ce84fb0b2a 0x4dc158800d000e 0xbac33f808d04e6 0x1cd400a80e70442))) (w 0x40c681fb0032 0x28c30c80158032 0x15802a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,45),(1,954831298240454696),(2,68174016315436),(3,100),(4,98967389151284),(5,448185376982453076233844072477),(6,126),(7,954824700163956776),(8,117111411515544),(9,9335011860936664023104),(10,117105505337384),(11,83571407069208),(13,37783433282890147018801172),(22,959359639630651444),(24,12549718044),(30,139092516306988),(32,328062278923295382952756947682870765813804),(51,12544200349672429264915),(70,959359639631339584),(72,139103053717532),(84,7646966123555233586580799431024684),(93,117102283751452),(98,810716658108203052),(101,102765631458235452511395869),(102,38387564200849228494987323),(104,10201587736),(108,6510288949),(118,68177237901376),(127,110512261242924),(134,1860056470595788853),(143,4686022496006085263448),(152,139100905971756),(159,12080848982),(164,1736788),(166,16980025388),(183,37783433399998032055640149),(185,84118411411496),(191,12550840364),(197,1376408),(198,16107044904),(202,4686036011753440845884),(206,138550947848245),(215,837738254463115293),(222,1376296),(226,12147064860),(230,139104396091436),(235,139100904849436),(240,54708505532542686477918233),(242,972894629647876124),(243,4686036001856426803260),(245,141303351337057),(247,102815679848492),(248,54708505555060685084991561),(253,1085478022457532460),(272,11342651478),(274,1153060607123480620),(277,1139543209425674284),(296,1134960436706615324),(306,990910679572979865),(309,1697926886695288926),(310,9335043396577671258156),(313,7969777159096690180192),(327,1134999471584182300),(341,38388006990267040322519128),(344,102),(347,1040449),(349,12080300085),(367,12080840768),(372,119311307448416),(373,119311307055200),(407,121510733455456),(413,121510330736736),(417,12544200351321898524692),(444,572013784035156041),(460,12544240881519320178708),(632,32039854976030797620887556),(660,1245237),(712,14631403584),(832,14228119617),(833,1693418337856061481),(869,1245225),(910,3416405),(922,14295670937),(930,309521886412743344003530326045),(950,1139540462392541248),(952,797230050293841964),(956,1139541012482883628),(1000,37783433399998032055566396),(1028,1693415589076992087),(1043,98964435607611),(1048,689120568486387776),(1049,132504641470633),(1055,15385052987366054371333),(1073,1153060607526346940),(1104,138542559174685),(1124,37783433399993083649261628),(1134,1474585),(1152,1474601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1a4200bc189002d 0x4e00682b70026 0x9cc3e881df0339 0x19fc110808d0592) (w 0x11b422582eb0302 0x1c009800d08b6 0x5400887350012 0x1a44294803c8013)) (q (w 0x460068001056e 0x40c4817f0c99 0x6ba009c00d01a2 0x209c32540198376) (w 0x4c0ca801903ca 0x1c008845b0a52 0x3400482e9002a 0x4400080fe8023))) (q (q (w 0xadc30c40098012 0x1b2c004c00d0012 0x4e13289008023 0xcbc19d81870b21) (w 0x4600480110026 0x3ec00882eb0315 0xd0c27840098012 0xfac38e883f00ce)) (q (w 0x1a0c155859507be 0x19f422580070792 0x1b416a86810b82 0x240a48327001a) (w 0x1dc4419867e8023 0x18640f081f1031a 0x400383270022 0x34068844b0d02)))) (q (q (q (w 0x1a42008c0090292 0x1a040008011029a 0x1a0416f8009001a 0x19fa008c009001a) (w 0x165438e83990152 0x4fc03982c31012 0x1c34080010c9a 0x4400481490896)) (q (w 0x2c0024013801a 0x1a04000801302da 0x240a48007001a 0x70400d400b8022) (w 0xc9c326813f00e6 0x3b422d83270082 0x1c30c800b031a 0x3422586810002))) (q (q (w 0x2e00880090292 0x16540cd871d0195 0x1a1c16186831192 0x1c1e4844b0106) (w 0x534348832708b6 0x4400589010002 0x240a4800d0d02 0x4600081c50017)) (q (w 0x2024333810d0b25 0xaec01882870586 0x2c003800101da 0x3400486810c9a) (w 0x400880c50022 0x52400680090d02 0x112c0b740098012 0xa540048007001e))))) (q (q (q (q (w 0x9aa005c00d08b6 0x112c16786831062 0x116c14a8681000e 0x62c0058009001a) (w 0xac2005c00b01f6 0x5cc0f78667019a 0x40c1861901a2 0x2416782950d02)) (q (w 0x1a040008005001a 0x16005800d052a 0x14348814d11b9 0x2c14a86810002) (w 0x60c01e4005801a 0x2c00280030d22 0x400682950d02 0xadc34840038012))) (q (q (w 0x2ec0a44005801a 0xb40de400b8006 0x2c00b800c801f 0x2c0018149001e) (w 0x1a3a005c00b030e 0x47c007c67f03f6 0x5cc163835f06f2 0x94414782b10a52)) (q (w 0x1422d80090002 0x2c0c0800b001a 0x75c048826c8017 0x24000800d0016) (w 0x412005c0030292 0x1d143e883ad0ee2 0x116c0c581770336 0x112c0058001000e)))) (q (q (q (w 0x2400680d105b2 0x1a3c0e6876c8023 0x1a4409880010d22 0x1de2009c0010022) (w 0x10640f5847f10c6 0x4434881310026 0x24000800d0c9a 0x892008c0030292)) (q (w 0x42009c22b03d6 0x4c00640118a52 0x79a009c0090002 0x14450832101b2) (w 0x16004800d0016 0xb1c1bc80cd001d 0x60c333861902e6 0xac41d880050026))) (q (w 0x1c00087350c9a 0x5240088009001a 0xadc00640018006 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h28 h58 h60 h64 h81 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u11 := (R u75 Z493 75)
  have u79 := (R u95 (R u75 (R u71 Z748 71) 75) 95)
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1734,Z2807,Z3970⟩,⟨(R (R Z491 u66 66) u73 73),Z2055,(R (R Z3207 u122 122) u125 125),(R Z4068 u96 96)⟩,⟨(R u28 Z987 28),(R u37 Z2290 37),Z3615,Z4163⟩,⟨(R u60 (R u28 Z1407 28) 60),(R Z2458 u64 64),Z3826,(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨Z187,Z1856,(R Z2880 u64 64),Z3990⟩,⟨Z609,Z2154,Z3298,Z4099⟩,⟨Z1092,Z2345,Z3675,Z1092⟩,⟨Z1503,(R (R Z2565 u49 49) u58 58),Z3866,Z1503⟩⟩,⟨⟨(R u71 Z322 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2922 57),(R Z4011 u114 114)⟩,⟨Z700,Z2225,Z3338,Z4119⟩,⟨(R u95 (R u71 Z1163 71) 95),Z2369,Z3721,(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1519,(R u60 Z2658 60),(R Z3909 u96 96),Z1519⟩⟩,⟨⟨(R u1 Z396 1),(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57),Z4030⟩,⟨Z797,Z2253,Z3500,(R Z4142 u115 115)⟩,⟨Z1224,Z2392,Z3775,Z1224⟩,⟨(R u95 (R u91 Z1592 91) 95),Z2760,Z3950,(R u95 (R u91 Z1592 91) 95)⟩⟩⟩,⟨⟨⟨Z61,Z1765,Z2813,(R Z3974 u114 114)⟩,⟨(R Z568 u11 11),(R u57 Z2070 57),Z3225,(R Z4072 u96 96)⟩,⟨(R (R Z1021 u83 83) u92 92),(R u101 Z2317 101),Z3619,(R (R Z1021 u83 83) u92 92)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2463,Z3830,(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨Z264,Z1867,Z2886,(R Z3994 u115 115)⟩,⟨Z652,(R (R Z2166 u105 105) u122 122),(R (R Z3315 u96 96) u124 124),Z4106⟩,⟨Z1101,Z2349,Z3696,Z1101⟩,⟨Z1507,(R Z2618 u49 49),Z3875,Z1507⟩⟩,⟨⟨(R u7 Z338 7),(R u101 Z1932 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4016⟩,⟨(R u7 Z714 7),(R u60 Z2231 60),Z3359,Z4125⟩,⟨Z1191,Z2373,Z3745,Z1191⟩,⟨Z1533,(R u60 Z2662 60),Z3925,Z1533⟩⟩,⟨⟨Z447,Z2011,(R u57 Z3123 57),Z4051⟩,⟨(R (R Z808 u79 79) u96 96),Z2260,Z3525,(R Z4147 u114 114)⟩,⟨(R u57 Z1245 57),Z2408,Z3782,(R u57 Z1245 57)⟩,⟨(R u28 Z1617 28),Z2768,(R Z3954 u114 114),(R u28 Z1617 28)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2824,Z3979⟩,⟨(R u75 Z577 75),(R u57 Z2083 57),(R (R Z3235 u31 31) u64 64),(R Z4077 u96 96)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2332,Z3635,(R (R Z1046 u5 5) u17 17)⟩,⟨(R Z1468 u31 31),Z2484,Z3854,(R Z1468 u31 31)⟩⟩,⟨⟨Z293,(R u37 Z1873 37),Z2903,Z3999⟩,⟨Z676,Z2191,Z3321,Z4110⟩,⟨(R (R Z1125 u82 82) u85 85),Z2358,Z3708,(R (R Z1125 u82 82) u85 85)⟩,⟨Z1511,(R u60 Z2649 60),Z3879,Z1511⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1938 101),(R u57 Z3010 57),Z4022⟩,⟨Z768,Z2236,Z3386,Z4133⟩,⟨Z1198,Z2378,Z3754,Z1198⟩,⟨Z1543,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3940,Z1543⟩⟩,⟨⟨Z458,Z2029,(R (R Z3180 u58 58) u64 64),Z4057⟩,⟨Z882,(R Z2270 u124 124),Z3566,Z4152⟩,⟨Z1305,Z2420,Z3787,Z1305⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2793,Z3959,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨Z164,Z1839,Z2859,(R Z3984 u96 96)⟩,⟨Z599,(R Z2138 u58 58),(R u95 Z3257 95),Z4087⟩,⟨Z1087,Z2341,Z3663,Z1087⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),Z2557,Z3861,(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R Z1888 u5 5) 37),Z2910,Z4007⟩,⟨Z689,(R u75 Z2203 75),Z3328,Z4115⟩,⟨(R u7 Z1139 7),Z2365,Z3715,(R u7 Z1139 7)⟩,⟨Z1515,Z2653,Z3883,Z1515⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u7 Z1962 7) 37),(R (R u60 (R Z3073 u58 58) 60) u64 64),Z4026⟩,⟨Z777,(R u60 Z2242 60),Z3452,Z4138⟩,⟨Z1212,Z2383,Z3759,Z1212⟩,⟨(R Z1547 u96 96),(R Z2722 u49 49),(R Z3945 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z482,Z2035,Z3199,Z4063⟩,⟨(R (R Z941 u17 17) u27 27),(R u37 Z2281 37),Z3586,(R Z4157 u114 114)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2446,Z3805,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1726,(R (R Z2800 u114 114) u117 117),Z3964,Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1749,Z2808,Z3971⟩,⟨(R u91 (R u75 Z529 75) 91),Z2056,(R Z3208 u125 125),(R Z4069 u96 96)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),(R u37 Z2291 37),Z3616,Z4164⟩,⟨(R u60 (R u28 Z1409 28) 60),(R Z2460 u64 64),Z3827,(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1861,(R Z2881 u64 64),Z3991⟩,⟨Z635,Z2161,Z3304,Z4101⟩,⟨Z1094,Z2346,Z3689,Z1094⟩,⟨Z1504,(R Z2567 u58 58),Z3868,Z1504⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z1906 37),(R u57 Z2924 57),(R Z4012 u115 115)⟩,⟨Z701,(R u60 Z2226 60),Z3339,(R Z4120 u114 114)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z2370,Z3722,(R u95 (R u71 Z1175 71) 95)⟩,⟨Z1520,Z2659,Z3915,Z1520⟩⟩,⟨⟨Z440,(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57),Z4032⟩,⟨Z799,Z2254,Z3501,Z4143⟩,⟨Z1227,Z2394,Z3776,Z1227⟩,⟨(R u95 Z1594 95),Z2762,Z3951,(R u95 Z1594 95)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1773,Z2815,(R Z3975 u115 115)⟩,⟨(R u75 Z573 75),(R u57 Z2074 57),(R Z3232 u64 64),(R (R Z4073 u96 96) u114 114)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z2325 u105 105) u125 125),Z3620,(R (R Z1022 u82 82) u92 92)⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2465,Z3833,(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨Z267,Z1868,Z2888,Z3995⟩,⟨Z670,(R (R Z2167 u105 105) u122 122),(R (R Z3316 u96 96) u124 124),Z4107⟩,⟨Z1102,Z2353,Z3701,Z1102⟩,⟨Z1508,(R Z2620 u49 49),Z3876,Z1508⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60),Z4018⟩,⟨(R u7 Z720 7),(R u60 Z2233 60),Z3382,Z4129⟩,⟨Z1195,Z2374,Z3746,Z1195⟩,⟨Z1534,(R u60 Z2664 60),(R Z3927 u114 114),Z1534⟩⟩,⟨⟨Z451,Z2022,(R u57 Z3124 57),Z4053⟩,⟨Z877,Z2262,Z3534,(R Z4148 u115 115)⟩,⟨(R u57 Z1254 57),Z2409,Z3783,(R u57 Z1254 57)⟩,⟨(R u28 Z1618 28),Z2770,(R Z3955 u115 115),(R u28 Z1618 28)⟩⟩⟩,⟨⟨⟨Z156,Z1818,Z2830,Z3980⟩,⟨(R u75 Z581 75),Z2086,(R (R Z3236 u31 31) u64 64),(R Z4078 u96 96)⟩,⟨Z1076,Z2333,Z3644,Z1076⟩,⟨(R Z1469 u31 31),Z2485,Z3858,(R Z1469 u31 31)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u37 Z1879 37),Z2906,Z4001⟩,⟨Z678,(R Z2193 u11 11),Z3322,Z4112⟩,⟨(R Z1126 u85 85),Z2359,Z3710,(R Z1126 u85 85)⟩,⟨Z1512,Z2650,Z3880,Z1512⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1939 101),(R u57 Z3011 57),Z4023⟩,⟨Z771,(R u60 Z2237 60),Z3388,(R Z4134 u114 114)⟩,⟨Z1200,Z2380,Z3756,Z1200⟩,⟨Z1544,(R u37 Z2710 37),Z3941,Z1544⟩⟩,⟨⟨Z459,Z2031,(R (R Z3181 u58 58) u64 64),Z4058⟩,⟨Z883,(R Z2274 u124 124),Z3568,(R (R Z4153 u114 114) u115 115)⟩,⟨(R Z1313 u58 58),(R Z2434 u79 79),Z3789,(R Z1313 u58 58)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2794,Z3960,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨Z184,Z1842,Z2862,Z3987⟩,⟨Z600,(R Z2140 u58 58),(R (R Z3258 u123 123) u125 125),Z4089⟩,⟨Z1088,Z2342,Z3665,Z1088⟩,⟨Z1500,(R (R Z2562 u49 49) u58 58),Z3862,Z1500⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1889 101),Z2911,Z4008⟩,⟨Z690,(R (R Z2217 u105 105) u123 123),Z3331,Z4116⟩,⟨(R u7 Z1145 7),Z2366,Z3716,(R u7 Z1145 7)⟩,⟨Z1516,Z2654,Z3884,Z1516⟩⟩,⟨⟨Z386,(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57),Z4027⟩,⟨Z778,(R u60 Z2243 60),Z3454,Z4139⟩,⟨Z1215,Z2385,Z3760,Z1215⟩,⟨(R Z1549 u96 96),Z2753,Z3946,(R Z1549 u96 96)⟩⟩,⟨⟨Z485,Z2048,Z3200,Z4064⟩,⟨Z970,(R u37 Z2284 37),Z3589,(R Z4158 u115 115)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z2450,Z3820,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1728,(R (R Z2802 u114 114) u117 117),(R Z3965 u96 96),Z1728⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2810,Z3972⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),Z2057,(R (R Z3209 u122 122) u125 125),(R Z4070 u96 96)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z2299,Z3617,Z4167⟩,⟨(R u60 (R u28 Z1410 28) 60),(R Z2461 u64 64),Z3828,(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨Z247,Z1865,(R Z2884 u64 64),Z3992⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z2164 u105 105) u122 122),(R (R Z3312 u96 96) u124 124),Z4104⟩,⟨Z1095,Z2347,Z3690,Z1095⟩,⟨Z1505,(R Z2615 u49 49),Z3873,Z1505⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u37 Z1910 37),(R u57 Z2925 57),Z4013⟩,⟨Z702,Z2228,Z3352,(R Z4121 u114 114)⟩,⟨Z1182,Z2371,Z3733,Z1182⟩,⟨Z1531,Z2660,Z3921,Z1531⟩⟩,⟨⟨Z441,(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57),Z4033⟩,⟨Z802,Z2256,Z3505,Z4145⟩,⟨(R Z1232 u96 96),Z2401,Z3778,(R Z1232 u96 96)⟩,⟨(R u95 (R u91 Z1597 91) 95),Z2764,Z3952,(R u95 (R u91 Z1597 91) 95)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1787,Z2817,Z3976⟩,⟨(R u75 Z574 75),(R u57 Z2076 57),(R (R Z3233 u31 31) u64 64),(R (R Z4074 u96 96) u115 115)⟩,⟨Z1025,Z2329,Z3632,Z1025⟩,⟨(R u28 (R Z1415 u27 27) 28),Z2482,Z3835,(R u28 (R Z1415 u27 27) 28)⟩⟩,⟨⟨Z287,Z1869,Z2896,Z3997⟩,⟨Z673,(R (R Z2168 u105 105) u122 122),Z3317,(R Z4108 u114 114)⟩,⟨(R (R Z1123 u82 82) u85 85),Z2354,Z3703,(R (R Z1123 u82 82) u85 85)⟩,⟨Z1509,Z2647,Z3877,Z1509⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60),(R Z4019 u96 96)⟩,⟨Z758,Z2234,Z3384,Z4131⟩,⟨Z1196,Z2375,Z3752,Z1196⟩,⟨Z1535,Z2692,Z3937,Z1535⟩⟩,⟨⟨Z453,Z2025,Z3158,Z4055⟩,⟨Z879,Z2264,Z3539,Z4149⟩,⟨Z1288,Z2411,Z3784,Z1288⟩,⟨(R (R Z1630 u31 31) u64 64),Z2771,Z3956,(R (R Z1630 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z157,Z1819,Z2841,Z3981⟩,⟨Z583,Z2117,(R u95 Z3246 95),Z4079⟩,⟨Z1077,Z2336,Z3656,Z1077⟩,⟨(R Z1470 u31 31),Z2486,Z3859,(R Z1470 u31 31)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u37 Z1880 37),Z2908,(R Z4002 u96 96)⟩,⟨Z681,(R Z2194 u11 11),Z3324,Z4113⟩,⟨(R (R Z1127 u82 82) u85 85),Z2361,Z3712,(R (R Z1127 u82 82) u85 85)⟩,⟨Z1513,Z2651,Z3881,Z1513⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1940 101),(R u57 Z3013 57),Z4024⟩,⟨Z772,(R u60 Z2239 60),Z3390,(R Z4135 u115 115)⟩,⟨Z1205,Z2381,Z3757,Z1205⟩,⟨Z1545,(R u37 Z2714 37),Z3942,Z1545⟩⟩,⟨⟨Z478,Z2033,(R Z3183 u58 58),(R Z4059 u114 114)⟩,⟨Z884,Z2276,Z3569,(R Z4154 u114 114)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2435,Z3791,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨Z1712,Z2795,Z3961,Z1712⟩⟩⟩,⟨⟨⟨Z185,Z1844,Z2865,Z3988⟩,⟨Z602,(R Z2141 u58 58),Z3292,(R Z4091 u114 114)⟩,⟨Z1089,Z2343,Z3666,Z1089⟩,⟨Z1501,(R (R Z2563 u49 49) u58 58),Z3863,Z1501⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1891 101),(R u57 Z2919 57),Z4009⟩,⟨Z694,Z2223,Z3333,Z4117⟩,⟨(R u7 Z1148 7),Z2367,Z3718,(R u7 Z1148 7)⟩,⟨Z1517,(R u60 Z2655 60),Z3895,Z1517⟩⟩,⟨⟨(R u1 Z392 1),(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57),(R Z4028 u114 114)⟩,⟨Z779,Z2250,Z3458,Z4140⟩,⟨Z1220,Z2386,Z3762,Z1220⟩,⟨(R Z1550 u96 96),Z2754,Z3948,(R Z1550 u96 96)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z2051,(R (R Z3205 u122 122) u125 125),(R Z4065 u96 96)⟩,⟨(R u28 Z972 28),(R u37 Z2285 37),Z3613,(R Z4160 u115 115)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2453,Z3823,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1729,(R (R Z2804 u114 114) u117 117),Z3966,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2811,Z3973⟩,⟨Z546,(R u57 Z2067 57),Z3211,(R Z4071 u96 96)⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),(R u101 Z2304 101),Z3618,(R (R (R Z1020 u82 82) u83 83) u92 92)⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2462,Z3829,(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨Z261,Z1866,(R Z2885 u64 64),(R Z3993 u114 114)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z2165 u105 105),(R (R Z3313 u96 96) u124 124),Z4105⟩,⟨Z1098,Z2348,Z3691,Z1098⟩,⟨Z1506,(R Z2616 u49 49),Z3874,Z1506⟩⟩,⟨⟨Z334,Z1931,(R u57 Z2928 57),Z4015⟩,⟨Z704,(R u60 Z2229 60),Z3357,(R Z4123 u115 115)⟩,⟨Z1184,Z2372,Z3743,Z1184⟩,⟨Z1532,(R u60 Z2661 60),Z3923,Z1532⟩⟩,⟨⟨Z444,(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57),(R Z4050 u96 96)⟩,⟨(R (R Z805 u79 79) u96 96),Z2258,Z3506,Z4146⟩,⟨(R u57 Z1242 57),Z2406,Z3780,(R u57 Z1242 57)⟩,⟨(R (R u95 (R Z1603 u79 79) 95) u96 96),Z2766,Z3953,(R (R u95 (R Z1603 u79 79) 95) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2821,Z3978⟩,⟨(R u75 Z576 75),(R u57 Z2080 57),(R (R Z3234 u31 31) u64 64),(R Z4075 u96 96)⟩,⟨Z1032,Z2330,Z3633,Z1032⟩,⟨Z1447,Z2483,Z3837,Z1447⟩⟩,⟨⟨Z289,Z1870,Z2901,Z3998⟩,⟨Z675,Z2170,Z3319,(R Z4109 u115 115)⟩,⟨(R (R Z1124 u82 82) u85 85),Z2356,Z3707,(R (R Z1124 u82 82) u85 85)⟩,⟨Z1510,Z2648,Z3878,Z1510⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),Z4020⟩,⟨Z761,(R u60 Z2235 60),Z3385,Z4132⟩,⟨Z1197,Z2376,Z3753,Z1197⟩,⟨Z1536,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3939,Z1536⟩⟩,⟨⟨Z456,Z2028,(R (R Z3179 u58 58) u64 64),Z4056⟩,⟨Z880,Z2267,Z3550,Z4151⟩,⟨(R u28 Z1302 28),Z2414,Z3786,(R u28 Z1302 28)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2772,Z3958,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨Z162,Z1830,(R (R Z2858 u115 115) u117 117),Z3983⟩,⟨(R Z598 u92 92),Z2119,(R u95 Z3247 95),Z4085⟩,⟨Z1083,Z2339,Z3658,Z1083⟩,⟨(R Z1471 u31 31),Z2487,Z3860,(R Z1471 u31 31)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 Z1885 37),Z2909,Z4005⟩,⟨Z683,(R Z2195 u11 11),Z3325,Z4114⟩,⟨Z1129,Z2362,Z3713,Z1129⟩,⟨Z1514,(R u60 Z2652 60),Z3882,Z1514⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1941 101),(R u60 (R u28 Z3072 28) 60),Z4025⟩,⟨Z774,(R u60 Z2240 60),Z3439,Z4136⟩,⟨Z1209,Z2382,Z3758,Z1209⟩,⟨Z1546,(R u37 Z2716 37),Z3944,Z1546⟩⟩,⟨⟨Z479,Z2034,(R (R Z3184 u58 58) u64 64),Z4061⟩,⟨(R (R Z938 u17 17) u27 27),(R u37 Z2278 37),Z3570,(R Z4156 u114 114)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z2444,Z3801,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1724,Z2799,Z3962,Z1724⟩⟩⟩,⟨⟨⟨Z186,Z1854,Z2869,Z3989⟩,⟨Z605,(R Z2143 u58 58),Z3293,Z4095⟩,⟨Z1091,Z2344,Z3670,Z1091⟩,⟨Z1502,(R Z2564 u49 49),Z3864,Z1502⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1895 101),(R u57 Z2921 57),Z4010⟩,⟨Z696,Z2224,Z3337,Z4118⟩,⟨(R Z1151 u31 31),Z2368,Z3719,(R Z1151 u31 31)⟩,⟨Z1518,(R u60 Z2656 60),Z3899,Z1518⟩⟩,⟨⟨(R u1 Z395 1),(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57),(R Z4029 u115 115)⟩,⟨Z795,Z2251,Z3469,(R Z4141 u114 114)⟩,⟨Z1221,Z2388,Z3763,Z1221⟩,⟨(R u95 (R u91 Z1590 91) 95),Z2758,Z3949,(R u95 (R u91 Z1590 91) 95)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z2054,(R (R Z3206 u122 122) u125 125),(R Z4067 u96 96)⟩,⟨Z973,(R u37 Z2287 37),Z3614,(R Z4161 u115 115)⟩,⟨(R u28 Z1405 28),(R Z2456 u64 64),Z3824,(R u28 Z1405 28)⟩,⟨Z1732,Z2806,Z3968,Z1732⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
