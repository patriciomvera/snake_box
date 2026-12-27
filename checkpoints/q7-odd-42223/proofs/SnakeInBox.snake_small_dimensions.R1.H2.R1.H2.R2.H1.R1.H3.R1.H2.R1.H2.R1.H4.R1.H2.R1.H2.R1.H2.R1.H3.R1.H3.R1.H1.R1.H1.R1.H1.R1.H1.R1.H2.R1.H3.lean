import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2467433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 1630279) (lf 7986798647)) (node (node (lf 253959) (lf 102266795671606) (lf 253959) (lf 253959)) (lf 8707709976289488437388) (lf 1613973) (lf 3227907)) (node (node (lf 84023517546408279781031942) (lf 15033172054) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437512784544503480342) (lf 105785658228184424664121374) (lf 3522869)) (node (lf 6375596055) (lf 35738356211759) (lf 7449960491) (lf 3539321))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 630851) (lf 8523833435)) (node (node (lf 3288473609) (lf 12482895930) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 53332287234073) (lf 3178765)) (node (node (lf 119309428007063) (lf 138553901154406) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184537) (lf 141302345474257) (lf 3506497)) (node (lf 53330676293663) (lf 140200686117051) (lf 8389500973) (lf 10200743943))) (node (node (node (lf 1237127) (lf 16643981352) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 14832738501) (lf 1153060608667254972)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 8255152219) (lf 3277079)) (node (lf 10604478619) (lf 103366643761306) (lf 129757741613220) (lf 3227993)) (node (lf 123705863954585) (lf 35738356162593) (lf 1957999) (lf 13422362631))) (node (node (node (lf 900799099506311300) (lf 138550008840236) (lf 900799099506311300) (lf 900799099506311300)) (lf 1417261) (lf 6510223437) (lf 141304359002361)) (node (node (lf 10537345173) (lf 126457259802696) (lf 10537345173) (lf 10537345173)) (lf 169328347742228) (lf 139103322218701) (lf 3227943)) (node (lf 121508719763613) (lf 139101174472877) (lf 8121016393) (lf 3457381)) (node (lf 6644080675) (lf 9445602264933595480224) (lf 892977) (lf 17046757502)))) (node (node (node (node (lf 548899) (lf 98966515908636) (lf 548899) (lf 548899)) (lf 125905692565667) (lf 126457663250566) (lf 141303956054201)) (node (node (lf 9961593105864873607174) (lf 12214460470) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 12618104422856315822150) (lf 3293443)) (node (node (lf 1253401) (lf 16912449622) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 139652943691934) (lf 3506487)) (node (lf 12819112095) (lf 69823350956063) (lf 15906726059) (lf 3391869))) (node (node (node (lf 10000375941) (lf 12080021544) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 1925325) (lf 1711436586065690716)) (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 15101272265) (lf 3162383)) (node (node (lf 119309428072601) (lf 139654889193596) (lf 119309428072601) (lf 119309428072601)) (lf 1116994424628740248) (lf 9445746396616225063072) (lf 3227975)) (node (lf 53328528777233) (lf 140200686117039) (lf 139104127639781) (lf 327687))) (node (node (node (lf 22541129293829) (lf 100067101294636) (lf 22541129293829) (lf 22541129293829)) (lf 10994736874783114616866) (lf 15906480269) (lf 69826438225983)) (node (node (lf 1220629) (lf 704579) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 68725987057755) (lf 3490073)) (node (lf 51129505521685) (lf 106115557187741) (lf 131407143297191) (lf 3342685)) (node (lf 123705863938201) (lf 1441187619047604256) (lf 69826438324327) (lf 1106006))) (node (node (node (lf 24740957921293) (lf 105565196386356) (lf 24740957921293) (lf 24740957921293)) (lf 11068532859376786292772) (lf 6510223377) (lf 141304358969537)) (node (node (lf 99516339626117) (lf 704591) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 14832738461) (lf 3195179)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 827465) (lf 3457393)) (node (lf 11476967587) (lf 811075) (lf 1007735) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 44535120437257) (lf 16711876792)) (node (node (lf 1302663) (lf 125356540198966) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 12618104422856248573974) (lf 3449251)) (node (node (lf 10330320810210796666888) (lf 136354475212896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107974297) (lf 53332555800609) (lf 3522875)) (node (lf 14966579355) (lf 69823216705567) (lf 7315742821) (lf 3506557))) (node (node (node (lf 13221798021) (lf 548904) (lf 13221798021) (lf 13221798021)) (lf 819750800901554310) (lf 7315529805) (lf 208915598770268)) (node (node (lf 14026940557) (lf 12885450816) (lf 14026940557) (lf 14026940557)) (lf 3288703017) (lf 14564270233) (lf 3293455)) (node (lf 7969822186296669536392) (lf 34638576050203) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 53330676293657) (lf 140200551866551) (lf 139104127590573) (lf 12080021511))) (node (node (node (lf 40133852274697) (lf 109962706092076) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431523) (lf 778319) (lf 14093884496544365527102)) (node (node (lf 15944596496389) (lf 16643981379) (lf 15944596496389) (lf 15944596496389)) (lf 3691405347) (lf 53332555702301) (lf 3277083)) (node (lf 10478164982626875768844) (lf 139100906021045) (lf 15503769766) (lf 3375457)) (node (lf 106113677861009) (lf 106115691389089) (lf 1076488969238724782) (lf 15301927012))) (node (node (node (lf 86321394720901) (lf 13893009460) (lf 86321394720901) (lf 86321394720901)) (lf 130303739125901) (lf 1008921229322191048) (lf 141304224555201)) (node (node (lf 810733705035423876) (lf 15435874383) (lf 810733705035423876) (lf 810733705035423876)) (lf 101167217803412) (lf 1826911) (lf 3440941)) (node (lf 2214846491) (lf 9298023808194401632412) (lf 991305) (lf 3506547)) (node (lf 29139809902627) (lf 15369576645) (lf 1666398940256026674) (lf 10201096216)))) (node (node (node (node (lf 1409359877) (lf 10469687324) (lf 1409359877) (lf 1409359877)) (lf 1026915284114751620) (lf 972888033719779464) (lf 8389615723)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 53332287348761) (lf 3383707)) (node (node (lf 10330573015638421438472) (lf 136354743648356) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 136901614297241) (lf 12986944728738600452128) (lf 3375425)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 188423) (lf 704552) (lf 188423) (lf 188423)) (lf 2751782949) (lf 7315496973) (lf 139104127525053)) (node (node (lf 11879587985) (lf 12885606464) (lf 11879587985) (lf 11879587985)) (lf 4362477609) (lf 136904298930329) (lf 3178773)) (node (lf 50031738724379) (lf 105015911211163) (lf 15839568068) (lf 3424599)) (node (lf 88521357631641) (lf 140200551833759) (lf 1135037413930598572) (lf 12483354682))) (node (node (node (lf 84122371432581) (lf 123156845821996) (lf 84122371432581) (lf 84122371432581)) (lf 129205167022243) (lf 1827023) (lf 140754603065566)) (node (node (lf 10182728842672787832836) (lf 13893173320) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 169328347856932) (lf 12839492372788972978204) (lf 3522845)) (node (lf 103914386186389) (lf 106115557138605) (lf 6913040425) (lf 3514795)) (node (lf 8265006124671624741008) (lf 141300197695649) (lf 7449976881) (lf 16644104312))) (node (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 6936768500368374268044) (lf 1777861) (lf 1157564758855778496)) (node (node (lf 47832447000599) (lf 16912449615) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 53332690001951) (lf 3391797)) (node (lf 2080595991) (lf 35738356244535) (lf 1925227) (lf 3424633)) (node (lf 55528357437477) (lf 13758931077) (lf 8523800679) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 139648178307096) (lf 286725) (lf 286725)) (lf 55528894275589) (lf 56630687899719) (lf 7986667575)) (node (node (lf 385031) (lf 105565330604086) (lf 385031) (lf 385031)) (lf 3288719403) (lf 14832836805) (lf 3252619)) (node (node (lf 100615985504407) (lf 15301640278) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 6375858207) (lf 35738356211743) (lf 7181459499) (lf 3187075))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 745551) (lf 8523833403)) (node (node (lf 5435957257) (lf 12482953274) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 66526963769369) (lf 3195149)) (node (node (lf 88520954912905) (lf 139653412798566) (lf 88520954912905) (lf 88520954912905)) (lf 864792845495992472) (lf 8302034753247350751392) (lf 3522881)) (node (lf 35736342732825) (lf 106115691372719) (lf 68726792429645) (lf 10201653272))) (node (node (node (lf 1368199) (lf 16912449576) (lf 1368199) (lf 1368199)) (lf 32438747504683) (lf 15906480325) (lf 139104060407996)) (node (node (lf 1812111379) (lf 138551351017536) (lf 1812111379) (lf 1812111379)) (lf 97318457409680) (lf 6241869851) (lf 3375385)) (node (lf 12483543195) (lf 104466155389082) (lf 1892455) (lf 3195229)) (node (lf 123708011454623) (lf 1441187619047604256) (lf 8523735147) (lf 13422878792))) (node (node (node (lf 900803497552822404) (lf 139649520484396) (lf 900803497552822404) (lf 900803497552822404)) (lf 26941055082509) (lf 53331750395921) (lf 141304359002337)) (node (node (lf 99516071190661) (lf 136352864600136) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447589) (lf 123709890863261) (lf 3424553)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 8121016361) (lf 3441003)) (node (lf 2886000675) (lf 9445602264933327044768) (lf 7315529777) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436579) (lf 1646665) (lf 17181909208)) (node (node (lf 1187975) (lf 13893025846) (lf 1187975) (lf 1187975)) (lf 3154468903) (lf 12618104422856315822102) (lf 3326211)) (node (node (lf 18143619768341) (lf 17046683734) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 1843297) (lf 3522871)) (node (lf 14966595743) (lf 34638576148527) (lf 16040943787) (lf 3416479))) (node (node (node (lf 11074117765) (lf 12214255656) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 15705161932) (lf 208915598884972)) (node (node (lf 82209907429036952849055752) (lf 136351925076026) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 16711950553) (lf 3211535)) (node (lf 6789122479188201341064) (lf 1116998273120780440) (lf 7181475939) (lf 3162443)) (node (lf 53330676293661) (lf 140200686117023) (lf 130307900350637) (lf 1105960))) (node (node (node (lf 22541666164741) (lf 102266124582956) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318601250) (lf 8707854109071898083468) (lf 14093884496544902529118)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 3557187619) (lf 53332555816989) (lf 3522841)) (node (lf 10477894764999764770828) (lf 139101174472891) (lf 15973802182) (lf 3211615)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 69826438291503) (lf 15033171975))) (node (node (node (lf 9887797112474236461060) (lf 12080144436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786292748) (lf 123709085556937) (lf 141304358772929)) (node (node (lf 10537312389) (lf 15033172047) (lf 10537312389) (lf 10537312389)) (lf 846777897163456660) (lf 16980353181) (lf 3244331)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 827433) (lf 3482023)) (node (lf 11476983971) (lf 1613893) (lf 974899) (lf 100065759117336)))) (node (node (node (node (lf 10872733828) (lf 109961632350236) (lf 10872733828) (lf 10872733828)) (lf 125906229436549) (lf 110514274869385) (lf 140754200232120)) (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 1777753) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 138553498501216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 136901614297269) (lf 53332555735073) (lf 3244351)) (node (lf 12819095703) (lf 69823216672815) (lf 8389501035) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 13422362664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583015338118) (lf 5436448781) (lf 141304224653533)) (node (node (lf 10805715081) (lf 109964048269376) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 16711884953) (lf 3326223)) (node (lf 7969822190145161576584) (lf 11585104751532957909034) (lf 1876069) (lf 3342667)) (node (lf 53330676293649) (lf 140200551866543) (lf 130307497500845) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 11543371820) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 909391) (lf 14093884494345342271550)) (node (node (lf 29139004497941) (lf 16912449603) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 68725987057693) (lf 3326235)) (node (lf 88521223397525) (lf 103916399599773) (lf 130857387475110) (lf 3408225)) (node (lf 123705863905425) (lf 141300197744825) (lf 1144045712696787118) (lf 15435874311))) (node (node (node (lf 95118293082253) (lf 12080300084) (lf 95118293082253) (lf 95118293082253)) (lf 130304007577765) (lf 941365585509941392) (lf 141303956119745)) (node (node (lf 1237015) (lf 15436734566) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 53332690034775) (lf 3457325)) (node (lf 2214846487) (lf 9298010295745849426076) (lf 991273) (lf 3252619)) (node (lf 29140078338083) (lf 13490495621) (lf 8523817079) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 1026919682161262724) (lf 972891882211819656) (lf 8389615707)) (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 66526426882121) (lf 3178761)) (node (node (lf 119307280507029) (lf 138553766936676) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703129) (lf 12986944728738332016672) (lf 3408193)) (node (lf 35736342749213) (lf 106115691405495) (lf 8389501029) (lf 3441023))) (node (node (node (lf 319495) (lf 15033172008) (lf 319495) (lf 319495)) (lf 3288670247) (lf 14832771277) (lf 140754468831452)) (node (node (lf 14027071633) (lf 123158187999296) (lf 14027071633) (lf 14027071633)) (lf 3288670225) (lf 136903761928345) (lf 3227925)) (node (lf 10404368998033204142098) (lf 104466222637226) (lf 15839568036) (lf 3473751)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 1067481769849749676) (lf 12885426183))) (node (node (node (lf 110510650499205) (lf 125355869110316) (lf 110510650499205) (lf 110510650499205)) (lf 837765199746654370) (lf 1958095) (lf 140754603065534)) (node (node (lf 10182836931262867980292) (lf 13422477384) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 169328347856916) (lf 15101305037) (lf 3178785)) (node (lf 121506572230805) (lf 106115557138589) (lf 991335) (lf 3539297)) (node (lf 1335331) (lf 141300197630113) (lf 909393) (lf 16912449543))) (node (node (node (lf 918828891648401540) (lf 136351522422836) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486564) (lf 1777813) (lf 1157563659344150720)) (node (node (lf 47832446984211) (lf 16913129596) (lf 47832446984211) (lf 47832446984211)) (lf 11437512784544503578662) (lf 69825498701855) (lf 3424565)) (node (lf 4228112411) (lf 35738356244527) (lf 7449976939) (lf 3449251)) (node (lf 29139809902597) (lf 125907840311429) (lf 8523800663) (lf 125354526933016))))) (node (node (node (node (node (lf 548869) (lf 10469310492) (lf 548869) (lf 548869)) (lf 88255274378863047984037892) (lf 98531217785703672605851654) (lf 2039929)) (node (node (lf 647199) (lf 12214362166) (lf 647199) (lf 647199)) (lf 3288719399) (lf 120960776175764) (lf 3260675)) (node (node (lf 86871620378758) (lf 15435874390) (lf 86871620378758) (lf 86871620378758)) (lf 105015777091735) (lf 140202833862815) (lf 3408183)) (node (lf 10805829787) (lf 69823350956087) (lf 109412288176133265261609002) (lf 3219847))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 876623) (lf 8255266875)) (node (node (lf 3288604689) (lf 123157785346106) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 66526426767385) (lf 3244301)) (node (node (lf 101715631349909) (lf 138555109113976) (lf 101715631349909) (lf 101715631349909)) (lf 1116998273120780468) (lf 9445746397716005191840) (lf 3547567)) (node (lf 53328528777241) (lf 106115691372703) (lf 68726792429613) (lf 10469212167))) (node (node (node (lf 1630343) (lf 17046683688) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 13758931085) (lf 2089087)) (node (node (lf 1812127763) (lf 139650862661696) (lf 1812127763) (lf 1812127763)) (lf 105564995960976) (lf 6376087579) (lf 3408153)) (node (lf 1286173) (lf 106115557187765) (lf 61029808365607) (lf 3244381)) (node (lf 88521223381137) (lf 175926223028272) (lf 8523735143) (lf 1105999))) (node (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (lf 59926672416805) (lf 6510223433) (lf 141304359002305)) (node (node (lf 10268876933) (lf 138551887888456) (lf 10268876933) (lf 10268876933)) (lf 103916265447573) (lf 139103322218653) (lf 3457321)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 6912811049) (lf 3285391)) (node (lf 6644129827) (lf 9445602263833815416992) (lf 663601) (lf 10200875032)))) (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 5436416071) (lf 17181909176)) (node (node (lf 1302673) (lf 12214517814) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 12618104419557713690646) (lf 3350935)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (lf 104465886920854) (lf 53332690051153) (lf 3359035)) (node (lf 10671579287) (lf 69823216705591) (lf 130857723322538) (lf 3441021))) (node (node (node (lf 13221601413) (lf 12482723880) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 1679437) (lf 208915598884956)) (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (lf 4362477615) (lf 15101272217) (lf 3244303)) (node (lf 7969714099905612644488) (lf 1116998273120764056) (lf 6778806307) (lf 3195211)) (node (lf 35736342700049) (lf 105015911309487) (lf 139104127639725) (lf 11543085063))) (node (node (node (lf 40133852209157) (lf 105564659515436) (lf 40133852209157) (lf 40133852209157)) (lf 96218878664867) (lf 663631) (lf 14093884496544902529086)) (node (node (lf 29138736029715) (lf 15301640259) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 68725718605853) (lf 3195163)) (node (lf 10478164982626875818004) (lf 103916399665325) (lf 15973802150) (lf 3277151)) (node (lf 123705863938193) (lf 175926222913568) (lf 140203773485287) (lf 15033491552))) (node (node (node (lf 9887797121270329483268) (lf 109963242962996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11068532859376786243596) (lf 123709085556881) (lf 141304224751841)) (node (node (lf 12147990677) (lf 15301640271) (lf 12147990677) (lf 12147990677)) (lf 103366442524836) (lf 139103053652125) (lf 3309867)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 8120999977) (lf 3539313)) (node (lf 93469629776035) (lf 13758963909) (lf 1007667) (lf 102264782405656)))) (node (node (node (node (lf 1089541) (lf 10469629980) (lf 1089541) (lf 1089541)) (lf 810742502000967812) (lf 972891882211819716) (lf 140754200232120)) (node (node (lf 1695903) (lf 136351656640566) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 53332287348809) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 139653010145376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106115288719513) (lf 12986944728738600517712) (lf 3277119)) (node (lf 14966579351) (lf 69823216672799) (lf 68726792478821) (lf 3359103))) (node (node (node (lf 1105927) (lf 647208) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 7315628109) (lf 141304224653501)) (node (node (lf 11879456905) (lf 12885549120) (lf 11879456905) (lf 11879456905)) (lf 4362477613) (lf 136904298930377) (lf 3457297)) (node (lf 7969822190145161560200) (lf 11585104751532957909018) (lf 59930162520101) (lf 3359063)) (node (lf 87045020344130017658339344) (lf 140200551866527) (lf 139104127393965) (lf 12214255623))) (node (node (node (lf 79791760533807327459983364) (lf 13892943916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 1712335) (lf 141304358887647)) (node (node (lf 29138736029701) (lf 17046683715) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 68725718491165) (lf 3391773)) (node (lf 88521223397517) (lf 139100906021037) (lf 843877) (lf 3440993)) (node (lf 123708011454617) (lf 141300197744801) (lf 909421) (lf 15436144742))) (node (node (node (lf 112710479126669) (lf 123157382692916) (lf 112710479126669) (lf 112710479126669)) (lf 130304812884133) (lf 1008921229322190992) (lf 1157564759124410592)) (node (node (lf 47830433718291) (lf 16643981391) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 69825498701915) (lf 3522861)) (node (lf 4228128799) (lf 9298023808193998979228) (lf 598057) (lf 3375481)) (node (lf 55528894275619) (lf 125907571875973) (lf 8121147479) (lf 10201194520)))) (node (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (lf 1026919682631049348) (lf 972891882211803272) (lf 8389615675)) (node (node (lf 3288473613) (lf 12482797626) (lf 3288473613) (lf 3288473613)) (lf 12819226795) (lf 48934106505241) (lf 3211529)) (node (node (lf 119307817394327) (lf 139653278580836) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184565) (lf 12986944727638820388896) (lf 3440961)) (node (lf 35736342749209) (lf 106115691405487) (lf 7315693613) (lf 3506559))) (node (node (node (lf 581639) (lf 15301640232) (lf 581639) (lf 581639)) (lf 2751782921) (lf 15906513101) (lf 140754468831420)) (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (lf 4362477585) (lf 1117015867454455960) (lf 3211543)) (node (lf 10404369013426501148690) (lf 104466222637210) (lf 15369535652) (lf 3490135)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 1135037413930401964) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 126455380754476) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 1712209) (lf 140754602934462)) (node (node (lf 86321931657349) (lf 123158724870216) (lf 86321931657349) (lf 86321931657349)) (lf 1387137825643986964) (lf 16980386013) (lf 3178789)) (node (lf 121508719730843) (lf 139101174472885) (lf 843849) (lf 3342691)) (node (lf 2617548835) (lf 9445602264933595545776) (lf 909361) (lf 16912539772))) (node (node (node (lf 139271) (lf 138550545711156) (lf 139271) (lf 139271)) (lf 8707709976289488486540) (lf 1810629) (lf 3162371)) (node (node (lf 47832447049751) (lf 17046683727) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578646) (lf 69825364451415) (lf 3473717)) (node (lf 6375596059) (lf 35738356244511) (lf 7315742819) (lf 3473785)) (node (lf 55528894308389) (lf 15369543813) (lf 8523800631) (lf 126454038577176))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (lf 99517413499043) (lf 113263121064070) (lf 206716307161176)) (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (lf 4228259887) (lf 65427317907479) (lf 3285391)) (node (node (lf 100066162565254) (lf 16643981398) (lf 100066162565254) (lf 100066162565254)) (lf 104465954168998) (lf 123160269275294) (lf 3424567)) (node (lf 10805829783) (lf 69823350956079) (lf 16040960235) (lf 3375485))) (node (node (node (lf 13221568645) (lf 11543085096) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 2072701)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 12691900407449987498056) (lf 3326221)) (node (node (lf 119309428007061) (lf 139654620758136) (lf 119309428007061) (lf 119309428007061)) (lf 9150449853405433594008) (lf 9445746397715736690848) (lf 3211591)) (node (lf 35736342732817) (lf 140200686117047) (lf 68726792233005) (lf 10470088732))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 15906611405) (lf 69827243663423)) (node (node (lf 3422740499) (lf 13422362691) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 1810525) (lf 3424537)) (node (lf 18143888236565) (lf 106115557187757) (lf 61029808136231) (lf 3277149)) (node (lf 106113677893785) (lf 175926223028256) (lf 8523735087) (lf 704519))) (node (node (node (lf 15944059559941) (lf 102266661453876) (lf 15944059559941) (lf 15944059559941)) (lf 11068262641749675245580) (lf 53331750363153) (lf 141304358969569)) (node (node (lf 12147957909) (lf 139651399532616) (lf 12147957909) (lf 12147957909)) (lf 101716973625493) (lf 16980353229) (lf 3522857)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 991333) (lf 3408241)) (node (lf 11208532131) (lf 581699) (lf 1657385143260282928) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 44535120453641) (lf 140754200232120)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 103367511432038939215052822) (lf 3416479)) (node (node (lf 48930482233365) (lf 126458870415456) (lf 48930482233365) (lf 48930482233365)) (lf 106115288719541) (lf 53332690051105) (lf 3391803)) (node (lf 12819095707) (lf 69823216705583) (lf 1941613) (lf 3473789))) (node (node (node (lf 11074183301) (lf 12885426216) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 6241787981) (lf 1711436586065690716)) (node (node (lf 10805715085) (lf 139650460008506) (lf 10805715085) (lf 10805715085)) (lf 35737416605737) (lf 16711885001) (lf 3260687)) (node (lf 7969822190145161576596) (lf 1531963) (lf 7181492323) (lf 3244363)) (node (lf 53328528744465) (lf 105015911309471) (lf 139104127590605) (lf 11543830572))) (node (node (node (lf 22541666230281) (lf 11543273516) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 647239) (lf 14093884496544902398014)) (node (node (lf 29139004465171) (lf 15435874371) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 68725987057741) (lf 3244315)) (node (lf 10478164982626875817996) (lf 103916399665309) (lf 130857387475110) (lf 3318163)) (node (lf 123708011454621) (lf 106115691389105) (lf 140203773452463) (lf 15301640199))) (node (node (node (lf 9887797121271134789636) (lf 12080242740) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 130303739125925) (lf 123709085524113) (lf 141304224751809)) (node (node (lf 12147925125) (lf 15302516836) (lf 12147925125) (lf 12147925125)) (lf 103366442524820) (lf 1135030266232406172) (lf 3391789)) (node (lf 1302559) (lf 9298023808194401697964) (lf 6778593321) (lf 3359091)) (node (lf 1351717) (lf 125907840344261) (lf 811059) (lf 105563317338136)))) (node (node (node (node (lf 872488965) (lf 13892812828) (lf 872488965) (lf 872488965)) (lf 1026919682631049378) (lf 936859236700815496) (lf 8523849851)) (node (node (lf 927837191354318982) (lf 138550679928886) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 66526963769431) (lf 3547567)) (node (node (lf 10330573015638421454856) (lf 126459138850916) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 136902151184567) (lf 12986944728738600517664) (lf 3350935)) (node (lf 14966841503) (lf 96111964126363120197550110) (lf 59930565189677) (lf 3383707))) (node (node (node (lf 73735) (lf 1695784) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 6241755149) (lf 141304224522429)) (node (node (lf 14026940553) (lf 13893107776) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 123709622395033) (lf 3490065)) (node (lf 1269787) (lf 11585104749883086422042) (lf 13134568224772871192612) (lf 3408215)) (node (lf 87046200935750735069642768) (lf 140200551833775) (lf 1135037413930598604) (lf 12482723847))) (node (node (node (lf 79791760605864921497911300) (lf 11543429164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082649251) (lf 1695943) (lf 141304358887615)) (node (node (lf 29139004465157) (lf 13422420040) (lf 29139004465157) (lf 29139004465157)) (lf 29140480991253) (lf 12839366271999406604316) (lf 3490077)) (node (lf 121506840682651) (lf 139100906021021) (lf 8121016421) (lf 3490145)) (node (lf 123708011454609) (lf 141300197728441) (lf 7449976913) (lf 16643981319))) (node (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 1810649) (lf 1157564759124213952)) (node (node (lf 47830836387863) (lf 16644694136) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 69825498701911) (lf 3375413)) (node (lf 6375612447) (lf 1564735) (lf 8120770601) (lf 3408249)) (node (lf 29140078370853) (lf 15369609413) (lf 8121147447) (lf 10201251864)))) (node (node (node (node (lf 2483134469) (lf 126454307012636) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 647245) (lf 8523833451)) (node (node (lf 2214731785) (lf 109963645616186) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 66526426882073) (lf 3227913)) (node (node (lf 119307280507017) (lf 136354877866086) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280857) (lf 123710025212113) (lf 3473729)) (node (lf 53328528793625) (lf 106115691405471) (lf 8389501005) (lf 3539327))) (node (node (node (lf 1122439) (lf 15435874344) (lf 1122439) (lf 1122439)) (lf 10920688686960707141640) (lf 14027432077) (lf 140754468700348)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 6376104027) (lf 3227927)) (node (lf 102815008792731) (lf 855787295844155546) (lf 129757741613220) (lf 3539287)) (node (lf 106113677910169) (lf 1581121) (lf 1135037413527748780) (lf 1105987))) (node (node (node (lf 684626317392527492) (lf 136350985551916) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053944579064430763) (lf 53331750395977) (lf 140203706269886)) (node (node (lf 99516339658901) (lf 125357748158536) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 15101304989) (lf 3227941)) (node (lf 103914654638221) (lf 106115557073053) (lf 843817) (lf 3391845)) (node (lf 2885984291) (lf 9445602264933595545760) (lf 893009) (lf 17046683655))) (node (node (node (lf 647185) (lf 139650057355316) (lf 647185) (lf 647185)) (lf 8707709974640019669132) (lf 1810581) (lf 3195139)) (node (node (lf 84022336846697872777953286) (lf 17047347326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437512780695877238806) (lf 69825364418591) (lf 3506485)) (node (lf 4228112407) (lf 69823350956091) (lf 7315742763) (lf 3506553)) (node (lf 29140078338053) (lf 1026932878649892996) (lf 7986798679) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245a495c2b50789 0x223a496c5670ab6 0x1fda497c88d092e 0x145a498c4970946) (w 0x1472499c4cb09e6 0x122a49ac46109a2 0x123249bc0fd09f2 0x24e630180f90932)) (q (w 0x25a49dc1e90025 0x9f249ec1cd037a 0x1be219cc3530672 0x25063bb893f8f16) (w 0x1dda4a1c70305f9 0x251e3c489458f16 0x2526005868d0d15 0x1bea4a5c61d0c55))) (q (q (w 0x137431d494d8d22 0x1a043b9872e929f 0xdb24a8c00b084e 0x1c8a4a9c3a70762) (w 0xb1c16d47238d2e 0x255e16482d892ab 0x1a023b0c76b0ec1 0x1a0e00586818d06)) (q (w 0xb1c44f83b1110d 0x1e1435549598592 0x256e00580890cfe 0x1de44aec77b0e39) (w 0x1c0a4b0c3c712bf 0x259638c89638f2e 0x4a4b3c3130c19 0x12cc3074969840e)))) (q (q (q (w 0x1e224b6c31912d7 0x25c638d896f8f16 0xb2416d4973878e 0x25de4a6878c92eb) (w 0xb624bcc1b1078d 0xc7c4b5497b83fa 0x25fe0fb82d892fb 0x1aca4c0c4d30a2d)) (q (w 0xa02346c0890d1a 0x131c31846b380e6 0x26161a782f29307 0x1a6a4c3c0ed05e5) (w 0x22402b86a90f06 0x262e0f7853a9313 0x263634c876f0be1 0x25a4c7c3210c19))) (q (q (w 0x39c17841d383a6 0x1dbc3cb87869323 0x19723b7c5f10c5a 0x1e2c3624993874e) (w 0x127c46d49958df2 0x1c0634b8700932f 0x84c009499985b6 0x1e5c38c499b8416)) (q (w 0x267e0d883ca933b 0x1ce24d0c5af0855 0x268e3cd87398ef6 0x1e6c383c77b0e0d) (w 0x16c42758642934b 0x26862d489a0934f 0x145a4d4c1a30799 0x1cd424549ab89ee))))) (q (q (q (q (w 0x11f429f46998d32 0x26be1fe8012935b 0x1e524d8c77b0ef1 0x266c17849b38f2e) (w 0x1c2e34b870a936b 0x19343cac99d0f29 0x26de10782ec933b 0xf324dcc4810a7d)) (q (w 0x1e2c3a949bb8e36 0x26fe28b89bd8f12 0xc7c4e0c4b30c21 0x1d5e3ac87569387) (w 0x25c41e649c58e42 0x2726275863e938f 0xf324e5c4790a79 0x1e1439649cd8e46))) (q (q (w 0x273e04484270d56 0x1c0e38187970d85 0xe3432749d18226 0x27564cd82f293a7) (w 0xf224ebc9b30ea1 0xc4c30749d98f2a 0x27764ce83c493b7 0x21022a2c5450c99)) (q (w 0x19bc43d49df863e 0x14e24f0c86910fa 0x1ee400949e387e2 0x279e3de801293cb) (w 0x18524f4c66f0c29 0xd6417646158cda 0x27b61f8853c93d7 0x4a374c7850dd1)))) (q (q (q (w 0x24fc38d47af8f5e 0x27c62d8863c93df 0x1bc23d9c7b30025 0x1f6400946f18ef6) (w 0x1bc637886fa93e7 0x1b32377c78b0ddd 0x125c30346cd8f0a 0x27de25d861093eb)) (q (w 0x1d7a4fcc4d302a1 0x1dac379475f8f16 0x1b624fdc78f0de7 0x115c20d46d98d2e) (w 0x62404b49fd88aa 0x25a500c29913ff 0xb1c16e439f873e 0x10641f684749407))) (q (q (w 0x12bc308441b8836 0x9b44fd862a88eb 0x28160f3801293f7 0x18b22a4c5490cbd) (w 0x16943154a078c3a 0x1a3c4dd4a098c2e 0x26ee4af83cc8d1f 0x1be2505c3790785)) (q (w 0x2836170868f8d1e 0xbb2507c4b90c29 0x110431d4a1186ce 0xee41844a138886) (w 0x1b563c586d4942b 0x20e2508c2071421 0x16c429d4a178bea 0x286e10382f29433)))))) (q (q (q (q (q (w 0x16c429c4a1d86ce 0xa7404b4a1f87e2 0x288e1ab833c9443 0xc22512c6610c15) (w 0x26cc3c34a278736 0x22e2515c64f1453 0x130c28c4a2d892e 0xd8c31f4a2f898a)) (q (w 0x9040f64a3189d6 0xbec199821f1467 0x28de1b4863e946b 0x18fa51cc3f10909) (w 0x15fc1254a3b89ca 0x4b251ec26704da 0xcea51fc4b101c2 0xec41844a418766))) (q (q (w 0x29161ab863e9487 0x6245104a4789d6 0x28860c2833d0682 0xe7a524c4f70c9d) (w 0x159c45e439d873a 0xecc1da8096873f 0x293624986069497 0x17dc4ddc9bb0c0d)) (q (w 0x2946330863e949f 0x294e2d685b50855 0x1b5a52ac4eb0c86 0xeb419d46958d2a) (w 0xb3c1bc83348daf 0x1cb6396842694af 0x29661f8858f0a71 0x1b5a52dc32113d1)))) (q (q (q (w 0xebc19e46d7849e 0x1b5c04b8a5d827e 0x297e2f6862c8daf 0x192a530c2c71055) (w 0x1de43034a638b92 0xbf2348c71d0d22 0x24623bcc5fd071a 0x193a532c87b03fa)) (q (w 0xcca533c5eb0bda 0x17a43284a698c46 0xa7c19d46518ca6 0x194e2c385d3054a) (w 0x18aa535c77b0f19 0xb7e16482df12ee 0x19fa536c6170c55 0x13dc3284a6f8f0a))) (q (q (w 0x25dc5364a718b8a 0x29d61c283c494e7 0x201253bc103012d 0x17cc3034a798ae6) (w 0x29f62b8881294f7 0x36433e87830d71 0x2e404b46b98016 0x2a064a3862a94ff)) (q (w 0x2a0e35787650e29 0x872542c0890732 0xcf210bc217001e 0x1e5c39a421d8736) (w 0x137425584848e6b 0x1cac3c186a0950f 0x1184234842700d6 0x2a264a082d88e57))))) (q (q (q (q (w 0x2a2e0d889c70c55 0x2a361a1818d0281 0x27762f685eb13b9 0x18ac547c9710789) (w 0xb6a548c61d06f2 0x28ac31549419282 0x28ae30e838d0bfa 0x2a4e15a85a11521)) (q (w 0x2a56300822505f5 0x25fa0e0c1c103a5 0x95413f41d38592 0x25743634a9786aa) (w 0x1b263ac86c892bb 0xbea54cc18d0285 0xa021c5c2230716 0x1a1c3984a9b80f2))) (q (q (w 0x1cc63a38687884e 0x181a54ec3f70a7d 0x50c0b349419282 0xd843378640953f) (w 0x2a8e25c860e9543 0x2832552c0530231 0x6945524aa78572 0x2aa615c83cc954b)) (q (w 0x109a555c1a3078d 0x119428e472f8e5e 0x2abe3368914955b 0x1b8a558c20f05e5) (w 0x19bc30646e38ef6 0x1a4e34986e49567 0x2a52372c07904fd 0xbba55ac71d0e0e)))) (q (q (q (w 0x39c1774ab781da 0x2aee4ca81189573 0x1b2a355c6ab0111 0x1dec36346978d2e) (w 0x1b2e2cd862a8d8f 0x2ab2552c4a11549 0x69428e4abd8942 0xb0415f8096957f)) (q (w 0x3e430182fc9583 0x2b1616382d89587 0xb3c1e189651585 0x25843034ac786f2) (w 0x1e244a2860692c3 0x251615a89ba8f13 0xc2c18482a113fd 0x137c254848493ff))) (q (q (w 0x245424b890a9593 0x2b3615a8ac69597 0xb6a567c2c705fd 0xd0a568c119132a) (w 0x25741e64ad384ba 0xc4c1844ad5822e 0x2b661a682f295af 0x2b0c56dc965078d)) (q (w 0x109e399842695bb 0x1874399c4d30c59 0x2b8625e848495bf 0x242a571c723078d) (w 0x2b9e44c8ae58c06 0x17a574c4951215 0x48e05980230246 0x45234fc7730d3d))))))) (q (q (q (q (q (q (w 0x19f40054aeb81f2 0x7140b64aed8f06 0x185c3274aef80e6 0x13ce279848895e3) (w 0x972579ca5f1281 0x1e2452f4af58b16 0x29ac3164af78bd6 0xb6c2f48a6b8df6)) (q (w 0x2bee3c4862c95f3 0x2bca57ec6170be6 0x2be2579c607128e 0x18b2579caf30bd6) (w 0x1ddc3c686070bd2 0x1be437d878b0ef6 0x1dd237ccaf712fe 0xee404b46fb8e6a))) (q (q (w 0x15dc3e1477b876e 0x158c4704af78f56 0x158441f4af99066 0x29822b0caf90aee) (w 0x298617082db03ee 0x20f257cc2c712fd 0x25a57fc20103ee 0x122a1d1c3a50746)) (q (w 0x17043264b0181e6 0x185c5354b0386ee 0x2c161bb833a94d7 0x229445784f71145) (w 0x2c260fe885a960f 0x222357c7650d5d 0x185c3164a839506 0x250e3cb89429617)))) (q (q (q (w 0x1b6e35487830db5 0x2220dac089036a 0x7f43fd46db8db6 0x95419d4b0d8fca) (w 0xc32588c353161f 0xb82589c0410086 0x26cc3ba4b1592ee 0x2c34086ce962f)) (q (w 0x94c0f646818276 0x2c66128833a8d9f 0x14c434587170eb9 0x4ec19b45318016) (w 0x15262a4830c8d17 0x81433e87830db9 0x1e24314467d8016 0x28023aec6170be6))) (q (q (w 0x1e5c38640b98172 0x1c4639287108e1b 0x1e623cbc25304f5 0x2a387c70f0f16) (w 0x3e417f467f8cfe 0x2a0c1cb478b843e 0xb2c0fd86829403 0x170432f4a83859a)) (q (w 0x2c53786bc9637 0x1abe357808894df 0x50258ec0f90915 0xfc091415b82b6) (w 0x2bd614f8af48247 0x141a031c03f00c5 0x1164284450788b2 0x142622d85d288b3))))) (q (q (q (q (w 0x1742118c0430461 0x10c11945d188b6 0x41e02081068467 0x11c2082c0410209) (w 0x1154239447188aa 0x17e01f805e88e7 0x402030c03f00c1 0xf420241018072)) (q (w 0x15601b8054880b 0x140202bc03700ad 0x1144281450188a2 0x89e01d82268a07) (w 0x8a207fc03901fd 0xb3c3bc42298076 0x1de62d68a968ba7 0x28824c4c0371311))) (q (q (w 0x116c3294095812a 0x24de30189368ca7 0x1422395c44d0e55 0x2a5e32b8a218b0e) (w 0x2a342c6850015 0x1ab4044400b8d12 0x1aa635480888d13 0x2aa044c6b10111)) (q (w 0x1ad405546ad8d6e 0x16163b185848157 0x1da22f8c7710be1 0x1dac05546b18ed6) (w 0x1ad63ac873c8157 0x1bd2356c7590d59 0x1c9437346b78e4a 0x1aa63c186a88dcf)))) (q (q (q (w 0x1d0a351c7850d45 0x1e1433f46f58f0a 0x1c963c2872c8cff 0x1aea394c7730e51) (w 0x1dcc35f46bb8ee6 0x1b7e3b986de8d7f 0x1d02370c7730dc1 0x1d94342472d8ee6)) (q (w 0x2e3a7800a8d0b 0x1a9a044c74f0111 0x1c5c36946a78e2e 0x113c1f384048da7) (w 0x101e22b8406880b 0x2a5a204c4570811 0x1efc0094717854a 0x1d0602280128e7b))) (q (q (w 0x4a3a1c7c50025 0x1eac009474f8f86 0x1d8e3f080128eb3 0x4a3b2c7d10025) (w 0x1f5400947698f4e 0x1dc63e480128ed7 0x4a3b9c7a30025 0x1f3400947838fba)) (q (w 0x25604880948f0b 0x1b5a16fc61d05bd 0x168c10246d786a6 0x2bb434186dd0e5e) (w 0x1e8e16382fa8dbb 0x20723d3c2c705f9 0x1cba3e1c80503fa 0x18ac26684d50c32)))))) (q (q (q (q (q (w 0x4fc19f47c58c62 0x20f23e4c39d012e 0xb043e447cd8b36 0xcea15fc347057e) (w 0xebc19f4a978762 0xb343414b1f827e 0x9bc0194b218596 0xec41a1427184e2)) (q (w 0x126c25287f69647 0x12944cb87f2894b 0x240424f87f8894b 0x128c48a49979262) (w 0x16dc1404b259006 0x1632140c3fd0062 0xd4c35945b78b9a 0xab42c989ce8d67))) (q (q (w 0xd4c0398278964f 0x2cae0c681069653 0x2cb641a883112b5 0x2cbe486856d1075) (w 0xbea598c5cd0a95 0x2341614b338bfa 0x2cd64ae81188587 0x2cde337866d1175)) (q (w 0xf1259cc4f10cb9 0x1bb41244b3b855e 0x16062c0800b8016 0xbb259ec461139d) (w 0x24fc4bf4b3f840e 0x26943264b418e36 0x17f411185c705f6 0x19bc33088c49687)))) (q (q (q (w 0x2d1e2ba88e2968b 0x2d2627a84fb139d 0x2d2e34487290809 0x2d362fc85c50c99) (w 0x2d22524c5fb1491 0x2d3222fc46708be 0xdfc5a4c3c50f2a 0x268c2444b4f8c46)) (q (w 0x1544151850896a3 0xc4c1764b538a96 0x2d5e3118b4c96ab 0x29225acc3130c21) (w 0x1cd43614b5b8c46 0x222e445842a96bb 0x2d7e0d881a31035 0xc1c18581930209))) (q (q (w 0x21c6438842a96c3 0x2d8e311837f1491 0x2d962d785a910e1 0x2d9e1c383890d11) (w 0x19425b4c1f71419 0x152a5b5c7191366 0x2dbe2008b6d8b82 0x25d25b8c9ef078d)) (q (w 0xdc08a468f8d1e 0x7dc5844b738072 0x25d41bf8b709613 0x22de45b842a96e3) (w 0x2b025bac3170c19 0xc5c1f283df074a 0x2aae1bf8aaa96ef 0x190a5bcc9ef05b1))))) (q (q (q (q (w 0x17ec4834b7b8b52 0x2dfe015821896fb 0x14e25c0c05311c5 0x17e43254b8387de) (w 0x1b841144b858b8a 0xae40d8868e8453 0x2e2625a860a970f 0x1e0e10682070f05)) (q (w 0x12d43084b8b90c2 0x2e3e1bf8b56971b 0x15325c8c5b10c85 0x20dc2154b938b82) (w 0xe3c2e3864c906f 0x11a43564b958c46 0x263215dc04f0576 0x114432546ad87d2))) (q (q (w 0x5dc3274b9788a6 0x29bc0804b9982ea 0xaee0d782ba94df 0x2e6e155837b0789) (w 0x2e760ce837d078d 0x2e7e22684510a35 0x45a5d0c30f05dd 0x2cea5d1c039006e)) (q (w 0x6ac1e34ba586fe 0x2ea61648334974f 0x2eae02781ad0231 0x2eb61ca83930d55) (w 0x2ebe15882b91099 0x2ec62da85ad10e1 0xf125d9c0f30611 0x2ede1bf8bb58572)))) (q (q (q (w 0x1a2247dc8fb0855 0x1cd42464bb9835a 0x2ef615a88269777 0x23b446687cf139d) (w 0x1eb442789ce977f 0x82c3d74bc190a6 0xcd25e1c213041e 0xd64403417982f2)) (q (w 0x1cc426b4bc586b6 0x7860f0898c8e63 0x2f1e40d836510b1 0xadc5e4c1ad0799) (w 0x1f7c46a89ce9797 0x2f3e1678a94979b 0x273a5e8c5cd0cbd 0x7c433f4bd38af6))) (q (q (w 0x27aa5ebc6ab17ab 0x8b42a649eb841e 0x2f6e37486aa97b3 0x2f7615583870789) (w 0x273c0ce8389078d 0x20444e74bdf97ba 0x14b43414be18f4a 0xb3c1c5452d8e5e)) (q (w 0xf1c0b883348717 0x60428b417186fa 0x2c5c3274be382e6 0x2f7e5e58bde97cb) (w 0x181a5f3c2af1515 0x26945ab4a819502 0x2d5e167838d152a 0x2b0a5f4c6690c19)))))))) (q (q (q (q (q (q (q (w 0xe341678b5b134a 0x26a615c89a897d7 0x2e225f6c31305e1 0x1b4c2134bef8cce) (w 0xccc19a857f0276 0x2fce19a80c517e3 0x152c5fac2a30461 0xd6c1774bf78aa2)) (q (w 0x2fee4bb8a0697f3 0x2fb410f81ef047d 0x46407980c90616 0x192a5fec313022e) (w 0x1cd44d9848916de 0x25dc16c4b6f8bf6 0x166c0fe8bff8c56 0x17ec27b864a9803))) (q (q (w 0x301636387549807 0x18c2603c31d13d5 0x39c56c4c09938e 0x1c2435a848a9817) (w 0xb44169867e8e13 0x3dc07a895a85a7 0xc241178a76981b 0x29de18a83a3060e)) (q (w 0xb6a607c5ed0c99 0x34408c4c1181a6 0x1ca43974c138096 0x2f5e0fd8bd6982b) (w 0x305e163838505f9 0x97260cc3170c1d 0x2cd260dc29b03d6 0x35450683cd0036)))) (q (q (q (w 0xa84151865a966b 0x307e4b8862a983b 0xe0c610c1a1078d 0xcec1a481409847) (w 0x187444b4c258686 0x15444544c279102 0x30ae10f82251853 0x30b610482110025)) (q (w 0x18fa617c6610c1d 0x2a8a618c4dd0cda 0x198432d4aa3863e 0x30d60d281129867) (w 0x182a61bc20b13d9 0x12bc44f4c39895e 0x30f6255860e9877 0xae41c28ab514e9))) (q (q (w 0x310615c8a74987f 0x182a621c98d0ded 0x19b43054c458956 0x212a624c4ab188f) (w 0x7bc0fb853b0b62 0x31362ba889e9897 0x20b4627c60b095e 0x452629c66f18a3)) (q (w 0x1542381c2ff0e06 0xb1c3818c55843e 0x296e2598a5a8e07 0x141a62bc1b10799) (w 0xb1c4bd4c598316 0x316e2b588a692f7 0x182a62ec9ef05b5 0x27141e54c5f8976))))) (q (q (q (q (w 0x13c41bb851b138b 0x184a630c6590cb6 0x1a6438c4613895e 0x2a92631c49912f2) (w 0x11e429c4c6581a6 0x31a624c848a98cf 0x11a459e4c6b81f2 0x31b6310864a967b)) (q (w 0x1842637c1ab1419 0x100c5a84c718926 0x22944518b0714e2 0x1c8c1e24a71915e) (w 0x273a5a8c2b90f3e 0x6cc1e64c738c42 0x27364e6875a98eb 0xdac3214c778a36))) (q (q (w 0xe1c15683ca98f3 0x219c0fe88a698f7 0x31ce30f8c7298fb 0x30ec63fc5751059) (w 0xda41774c818c22 0x321663f889e9907 0x1aa61dcc3b0c21 0x319a643c6a90d42)) (q (w 0x32262a58b530b0e 0x31de0d8849918ed 0x29d2645c3190fda 0x3236163897f13de) (w 0x1fb418f882d10ce 0xad4645888118ee 0x32344404c779096 0xc7c18c882d10ce)))) (q (q (q (w 0x22a2646c84b056a 0x287c63b4b6d96da 0x22942ed88a3160e 0x22bc629889b1892) (w 0x229c44f8c810cc2 0x146a50fcc510ad6 0xc643f681b10932 0x187c3108881167a)) (q (w 0x300c1c28389070e 0x22843aa879b0ca2 0x322a3aac7b7113a 0x187c3108881167a) (w 0x19446018385070e 0x2c1c3db889d1142 0x19844578c811146 0x2294629889b18a2))) (q (q (w 0xf3444d4c779892 0xe2463b4c8b98a6 0x22bc629889b0ca2 0x31246288661160e) (w 0x2fdc209812c98ef 0xb7410480f30192 0xb1c29d85390f4e 0x22042d88c4b070a)) (q (w 0xc7c18c8c8d10ce 0x322c0cc81b10fda 0x1c1c63b879f0e46 0x2c1c2fd8755129a) (w 0x22bc62488a51146 0xae464086090cc2 0x287c629889b18a2 0x157c2b588a9114e)))))) (q (q (q (q (q (w 0x1d6a209c82d113e 0x31744bc47558e16 0x27464e887a6943f 0x146a209cc7f0825) (w 0x2b041ee4c4b88ca 0x314e116830c98a3 0x25ca63bc669131d 0x123a640ca6d070a)) (q (w 0x13e45424c8b9346 0x322c5784c8d89ee 0x323e2f686289917 0x2d62648c31f13ed) (w 0xc643084c93895e 0x325e263862c992b 0x326645284991145 0x22b464dc6170d95))) (q (q (w 0x2f2c5b34c9d8826 0x3540878b21078e 0x1c8c38082e105b2 0x22840fe8c9d0f26) (w 0xf1a64ec7b7113a 0x43c5908c9f96ce 0x328617082d901aa 0x3340878683193d)) (q (w 0x2d9c5cc83c6821f 0xb6c2f58b210d12 0x32840fd81f1021e 0x1c8c3808bcb17ba) (w 0x43e3c387931366 0x163c64e898b114d 0xc643f6810f0c56 0x1edc416831310ce)))) (q (q (q (w 0x226c30b88a1113a 0x327e20988ad062e 0x12fc32585fb094d 0x15d42c985d517be) (w 0x185c302889d0a22 0x26cc21a8413115a 0x22845b3872d0dee 0x253438e8bcb0f6e)) (q (w 0x253438e8a0d078a 0x43c316862b05c2 0x185c450889d0f6e 0x227a253c413115a) (w 0x324242857507e2 0x131c64f82b9094e 0x3274453810f0c5a 0x1edc44e88a10c2e))) (q (q (w 0xc4c433882d0926 0xc5c44d83190fda 0x3262087c413115a 0x1fb408788af0cce) (w 0x1932087cc710632 0x1452253cb4d16da 0x3fa396c629137a 0x12cc64a4b6d8182)) (q (w 0x31c625c861097bf 0xb6264cca2914d9 0x1c6c2f68c9d927e 0x7f41e68a8b193f) (w 0x2d64433882d0572 0x6c420988ad0b36 0x212c60388a69943 0x104c45685a10b36))))) (q (q (q (q (w 0x328e0d28980980f 0x45a652c0eb13c9 0x329e0d883c712ba 0x22bc2fd8a711851) (w 0x3cc653889b0cd2 0x43c183830b06ee 0x1fb4029850b1146 0xb62538c82d17be)) (q (w 0x101c5384c298e02 0x1ee430884af113e 0x329e4d98af094e3 0x27b24dfc9bf0c59) (w 0x32ae1708ca983de 0x131c29c858f1811 0xfc465580c9090a 0x1c6c49f8575113e))) (q (q (w 0x328415c88a7079a 0xc4c4338609105a 0x226c0d88413115a 0x2f7c3f68a71062e) (w 0xb8454182da94e3 0x171c2e189ce9507 0x32ae18b84749943 0x329424283f313c9)) (q (w 0x329626384d3101a 0x145c656c2ad1919 0x22840d883c7079a 0x1fb408782f50f6e) (w 0x3292657c8a317be 0x312c652c89f095e 0x32c620988ad0a2e 0xaf415680f71509)))) (q (q (q (w 0xf1c65683cc9967 0x32d630c862a995b 0x32de1568b27139e 0x226a65ac5931969) (w 0x18c44564cb98cd2 0x6c465c4cbb8826 0x1d5c28a851d160e 0x167c2308cbb0f22)) (q (w 0x43c20988ad099e 0x11862858bdf0fda 0x1d5c1e682bd195d 0x6c43c987910e46) (w 0x1472657cbdf0fda 0x1fb40d8810f0bbe 0x22b4657863117be 0x3dc2454cb98826))) (q (q (w 0xf3415e8b27195a 0x1d443ad87350e46 0x18c42f4861b1972 0x22744508caf0c5a) (w 0x228c08782f50f6e 0x6c420988ad08c2 0x3292087cbdf0fda 0x157c454822d0aea)) (q (w 0x29c44168413115a 0xe244e7410f821e 0x32ac6264461870e 0x43e087889b105a) (w 0x163c2cd89e3114d 0x3241704a7194da 0x1214652c1ef189b 0x229c655c3f113da))))))) (q (q (q (q (q (q (w 0x26a440684df0ad6 0x29c43c987230e02 0x1fb4189882d10ce 0x22bc339889b17be) (w 0x12ac20988ad0cce 0x12ac308810f114a 0x1842087c10f114a 0x43c6424cad8956)) (q (w 0x7c4166867e821f 0x2632642c6ab03f6 0x16543974caf9642 0x6ec1d18c509973) (w 0x141c32e4c518396 0x20b40878c4e9977 0x2c8406682da821f 0x1aac344867f197b))) (q (q (w 0xb6406a8b20997f 0x2aec1704cc185c2 0x183a55dc0d30346 0xae44ee4cc38cd2) (w 0x33161c28c3f0b8a 0x29d263ac2b718e9 0x166c15c862b12e2 0x6cc4e74cc78c2e)) (q (w 0xf141e68c230702 0x332e259860a9993 0x14ea666c0c10cfd 0x17a43158ccf8b1e) (w 0x334e2878af099a3 0x8d617d823505b1 0x18ac21a84c90e5d 0x167c3184cd58c5a)))) (q (q (q (w 0x186c3164cd7899e 0x228a66dc4c919b3 0x199c5514cdd8c06 0x31fc4fb889e9547) (w 0x18aa66fc7ed0642 0x13243184ce192de 0x144e289863099c7 0xfc4672c0e10909)) (q (w 0x339e26384d3101a 0x7c417f8ccd0d55 0xb6c11c838103f6 0x1c8c38083c505b2) (w 0x1e4c0d981a112c6 0x339c3188c090f0e 0x22744508bef114a 0x20b415c84bb0f6e))) (q (q (w 0x337c44d8413115a 0x227c6488867058e 0x43c44087ed18fe 0x22b2666c82d18b6) (w 0x33a666684130b36 0x1c743c68cd91991 0x25344c582d899d7 0x167c2c982c719d6)) (q (w 0x22944338ce70572 0x33a44538bef1922 0x22744508ccd0b1e 0x12ec20988ad0f6e) (w 0x226c3f68c7f113e 0x20b4087888119be 0x262e087888119ba 0x1c0438582350789))))) (q (q (q (q (w 0x29d211ac2c70e46 0x1e8c15c89630e32 0x19342e0854d043e 0x324443382350f3e) (w 0x20b43f68c7f113e 0xe1420988ad0c2e 0x22bc2fe8cdf1136 0x22a408788811316)) (q (w 0x30fe1638c3e999b 0x1fb461f8c9110cd 0x22044168c7f113e 0x226c4c588af021e) (w 0x18aa4c5cccd19be 0xb4c17f4c3f8bda 0x33361b2898698ff 0x193266ec6670c15))) (q (q (w 0x26941804cdf9726 0x145a674c64d19cf 0x31a2675c64f13ae 0x2c1c524879d0d6a) (w 0x262c07c8603114a 0x185c322810f1102 0x2d32634c413115a 0x129a673c22519ce)) (q (w 0x220430187070f36 0x43c20988ad0c2e 0x129c62a8300894f 0x22b430b8ce71152) (w 0x262c07c86030826 0xc02253c10f1102 0x262c07c86031856 0x267a383c10f1102)))) (q (q (q (w 0x1c645f788a50572 0x129c457870712c6 0x228c2ba889f1316 0x1c144b78a70894f) (w 0x43c62088808e0f 0x1c644d98cde94e3 0x1c1c180821f14e2 0x17f4451840901f2)) (q (w 0x220420988ad0c2e 0x1ee42538575113e 0x228a383c10f1316 0x262c08788811272) (w 0xae41e587190e6a 0x22bc5f788a50362 0x15d444f898b0e0e 0x3022253c4a70802))) (q (q (w 0x1c1e1f888a70b36 0x163c2cd8539114d 0x104c45687071812 0xae45f788a50362) (w 0x22bc4c58575113e 0x43c44084a7070a 0x12141f88c5a8e0f 0x131c269880d01da)) (q (w 0x12bc30883230e0e 0xe144578bef114a 0x22b42ba889f094e 0x42408788810826) (w 0x330a253c3bf1316 0x2fe44064707863a 0x45408b80c9034a 0x1ee467086c48f73)))))) (q (q (q (q (q (w 0x30e444f8053180e 0x262c20988ad0cd2 0xb1c433831d0bda 0x129c44d810f1102) (w 0x13c1698bac8827 0x1cfc34b87b90096 0x22bc583848b18d2 0x228445284990826)) (q (w 0xc742f587b7113a 0x129c44d82c710ce 0x43c440898b01f2 0x1ee63398c3c8827) (w 0xb1c433831d0826 0x129c44d810f1102 0x19cc62244139146 0x1b0c39a848e94e3))) (q (q (w 0x180c38181150802 0x1264087888101f2 0x157c4548a71114a 0x228c4c584a71136) (w 0xb7411b82fe8e07 0x123c39f87010e16 0x13c3448729080a 0x1edc450870300a6)) (q (w 0x126407c86030826 0xe541c98b07114a 0x228c33488af18d2 0x129c44d855f14e2) (w 0x8de08788811316 0x884658875505fd 0x4345d6867f03b6 0x1edc44e88a1009e)))) (q (q (q (w 0x220407c86030826 0x228c4c58499021e 0xb7624c8708821b 0x6bc28d8c05022d) (w 0x88433f8bad08d2 0x33408682dd05fe 0x2c1c634823701aa 0x22744508669115e)) (q (w 0x3e430184130f6e 0x229424c810f1102 0x262c253889b14e2 0x8844ad410d9146) (w 0x434627410f8446 0x219c18e8c3a821b 0x15d4253889b021a 0x13242678724821b))) (q (q (w 0xb763a58500846f 0xaf4209c59f164d 0x212c2d288a6894f 0x1c0e3338c448a03) (w 0x18b4318861b0825 0x18642cc862a8e53 0x13242678cb68e97 0x20b2394c3830e52)) (q (w 0x170c2f3410d821a 0x14d629a898c8eab 0x28e051809f0a35 0x22860e581bb012d) (w 0x19fc4c5c0cf05b5 0x2c1e0fa82031642 0x2c9e08685671155 0x5460a884c30279))))) (q (q (q (q (w 0x145c05481830d11 0x4c25f7c2870a3a 0x2a125fcc135030e 0xaf41e64c078142) (w 0x181a61dc1a71857 0x24fc4d882db0bd6 0x228a627c71b0e3a 0x30fc16c4c55893e)) (q (w 0x32e262dc2010b4a 0x1a0c31584cd09aa 0x35c2f682cb14be 0x31a617082d9019e) (w 0x1cbc658c4cd19b1 0x330e25186069973 0x134c06984a315e5 0x14b6295852c99bf))) (q (q (w 0x145a673c4650a29 0x18aa676c4cb09ea 0xbb22cac6190b2a 0xa840f64cef8416) (w 0x128408c4cf1853a 0x61453f4cf380a6 0x268647b89a094ff 0x17cc53d838517c9)) (q (w 0x33d6018801297cb 0x8b42c3853b0a72 0x33de2a88b530a96 0xb6240bc8170855) (w 0x323e49f896f191e 0x26fa67cc6170e65 0x8c0994cfb89a6 0x1840994cfd825e)))) (q (q (q (w 0x4ce116830a80c3 0x33fe07084b10909 0x33ca680c18d0209 0xdfc4604d038362) (w 0x34161a8835d1156 0xccc0ef828312b5 0x104a683c1b30782 0xaf40a6862f0272)) (q (w 0x18be1b282ea8827 0x1832684c4fb0c9d 0x2cdc4894d0b8cc2 0x22fc15a885c966f) (w 0x2e861ad8ba09a1b 0x343e430866110c5 0x2762580c7351601 0xd440868b6306fe))) (q (q (w 0x344e1a782ee9a23 0x1f8a68acaf50cbd 0x163c2f34d178356 0xe1c2e5864c9a33) (w 0x168453645cb8bf2 0x34762c583429a37 0x2c8a68fcd010611 0x26f43184d219a02)) (q (w 0x12840d284d30a3a 0x3bc0094d2388ca 0x104021830a9a4b 0x34a624a87f69a4f) (w 0x18f2695c0ef0ee5 0x1ad42f84d2d86ce 0x34be1d8865a8be3 0x34c640e80e90ec9))))))))) (q (q (q (q (q (q (q (q (w 0xc1a699c6170c95 0x12220c9c30b0326 0x165466a4d3589ee 0x34e6233851a9a6f) (w 0x18c269dc4f70fed 0x12bc60c4d3d92de 0xd2c68f821c9a7f 0x350e3ab8c4a9a83)) (q (w 0x32226a2c045080d 0xe6c6a04407880e 0x35062d4863c9913 0x27ca6a3cd010439) (w 0x2942f34d4981d6 0x6346124d4b814e 0x12ac480418d8686 0x23fe47f842a9a9b))) (q (q (w 0x18c269ec5a11a79 0x163c3184d4f92ee 0x2b6e56d87a29aa3 0xb6c16c80d717a9) (w 0x3e424c8c3497ab 0x35562d6863c9aa7 0x8ca083cbf9020d 0x6cc3444bf983d6)) (q (w 0x355e1e283cd06f6 0xd4c0b680770ec5 0x1e5e10487969ab3 0x1022455c10d1155) (w 0x23dc2154409808a 0x215642a842a9ab7 0x1e5a04ac08d0129 0xb2460847978b56)))) (q (q (q (w 0x35762fa89f49823 0x2cb24ffcd2713fd 0xd243e44b2d8f52 0x2f8640a8be08f93) (w 0x106a5e6c8fd1799 0xe4606441b93fa 0x30363018c6a93fb 0x2cf2087c03b021d)) (q (w 0x114c6504b3d889a 0x31461af8c5098d7 0x34d2646c4511919 0x114422f4ca18bf6) (w 0xa06016828088bf 0x2fba631c4f718c5 0xaf465b4bef973e 0x16e421485be996f))) (q (q (w 0xa061fc82808b73 0x104a2dfc5fb18c5 0x16241a144138c3a 0x2e4e10f8b9298c7) (w 0xcf260bc5fd182d 0x299c54a4d5f86a6 0x358e1bb865c9ac3 0x1a0a0dbc6db036d)) (q (w 0x306236dc1fb03e2 0x344a6b2c6730956 0x12546754d6781be 0x35a626981ab09ee) (w 0x18b42d184c9139d 0x35ae30b859514da 0x1c626b6c4cf0c61 0x2242653c979194e))))) (q (q (q (q (w 0x4026b7c91d070a 0x29ea6b8c6af0d82 0x162419d4d738946 0x35de12782789aeb) (w 0x45a6bcc21305e5 0x192a6bdc1af009e 0x27ea14ac64f052a 0xb820fcc5a503f2)) (q (w 0x2c8466a4d7d94e6 0x36061078ccc9aff 0x222a6c1c3a10675 0x36165bd86430b5e) (w 0x2c826c3c99505c1 0x139c4454d8981ae 0x10a621484ee9b17 0x24fc4b78a5f05b5))) (q (q (w 0x363e1c68b329b1b 0x364643f8cdd10e9 0x364e44c8667111d 0x365646286671175) (w 0x18fa6cbc5e90c55 0x19846ccc63d088e 0xf144f7897a9b37 0x367e4fe81129b3b)) (q (w 0x368606981a31419 0x35aa6d1cc3f05b5 0x200c3f287fb17ba 0x1e343f887a10fea) (w 0x6840d981b10e3a 0x36961708a0d129a 0x210c6d3c57511c9 0x21b42ba88289b53)))) (q (q (q (w 0x36966d48da51b57 0x36b62b5857511bd 0x36be41e8555107d 0x36bc2b5855f122d) (w 0x36c63c68a6c9b5f 0x36ce419855d107d 0x33326dac5b30855 0x3e46454db7840e)) (q (w 0x20fc3f284f70806 0x20cc41c88431056 0x10f42384c8b9076 0xe7403980bf04fa) (w 0x11c61a983d5017f 0x8246dcc5511b5d 0x19dc5258b2903ce 0x18c128801108e2))) (q (q (w 0x11c63068d45001e 0x2fa52ac35314a9 0xd4c238832307a2 0x29546db82510022) (w 0x22fa031c00f00c6 0x329a05fc8b30aba 0x35146dc43d189ee 0x25c59481e70412)) (q (w 0xd4c0318b1f075a 0x1632031c2510022 0xef467882a504ee 0x292c1a0818f0dae) (w 0x1e4039842b073a 0x11c6128801106a6 0x161c58fcd450aa5 0x2c7e3298b1e9653)))))) (q (q (q (q (q (w 0x22cc6dcc2b91b39 0x36ee43688df110e 0x20ca6dec2c71585 0x16ac6da4dbb9b76) (w 0x36b42b4883c9b6b 0xddc6db8dbb1b7f 0x36d40318251057e 0x15a44864dbb8022)) (q (w 0x29226e1c8dd1b83 0xc0c0f64dc58c2e 0x36ec54b86770c1a 0xafc52a835304e6) (w 0x9ce031801104a2 0x3240b684770c15 0x369633b8dc31b4a 0x25646ddc5751055))) (q (q (w 0x1c6c49f82d9058e 0x36941d883c51b56 0xa9c1bb8a551b6e 0x18c00880b9057e) (w 0x9cc13f820903de 0x25661a9847104a2 0x22cc6d2c5691179 0x9fc10489591b87)) (q (w 0x11c403182bf04e6 0x18e12883530022 0x2a72139c2b91075 0x2c624acc2090b66) (w 0x2caa031c35300c6 0x2d40968135060a 0x63c05c8299012e 0x18441908676860b)))) (q (q (q (w 0x20a254ec4b30c16 0x2ca46d74dc78572 0x292c57784e90856 0x9e46da81e7153a) (w 0xd04238830504fa 0x18c07084b30676 0x2954128801106a6 0x9e40f38b1e80c7)) (q (w 0x25a182c25104fa 0x2e414c8523017a 0x63c0088459060a 0xc16128833b0682) (w 0x5b407083a10645 0xecc1d8860f127a 0x295626f84ab0cce 0x2a761048db504fd))) (q (q (w 0x137c52a83051b5d 0xcec2388a9d1b6e 0x4412880630956 0x28fc191406386a6) (w 0x5b2182c3031656 0x11d252ac48108fa 0xafc04b80b5060a 0x9e467881ed0172)) (q (w 0xd040c78db70022 0x18c128833b08e2 0x295420e430586a6 0xa6404b80b5017a) (w 0x153205ac4af0172 0x36bc05ccc390e2e 0xc140f380b504fa 0xd04238818f153a))))) (q (q (q (q (w 0x441a980630676 0x166c492406384a2 0x13a422540b59232 0xa662b3883c817b) (w 0x21041a98251153a 0x11c458c430580c6 0x8d43c0447186a6 0x2c7e2b5891a94ab)) (q (w 0x15cc594c56b1231 0xc140318353153a 0x21ca031c25108e2 0x265408943058bf6) (w 0x185c4ce8bb488e3 0xc042f582f8932b 0x245c0fe887885f3 0x2a764f789548603))) (q (q (w 0x2822678c17f0225 0x35126e4c3c512e2 0x199c2834dcb88ea 0x28ee3368a3a9b9b) (w 0x116e22d84570a95 0xbb25d5cbab1b3d 0x25c45364d9f863a 0x9a26e8ca751b9f)) (q (w 0x30226e9c2af03ee 0x2b1a6eac1ab09a6 0xacc3554dd78346 0x25826ecc7250552) (w 0xddc6e24ddb8362 0xb1c1c28b329bbb 0x377e15989ce9667 0xf7a6f0c2330619)))) (q (q (q (w 0x3b45d04de38736 0x37961a5863c9743 0x2bf26c7c2cf1b1d 0x6cc3464de789a6) (w 0x37ae07689849bd3 0x2b626f6c2af18ad 0xd441774def841e 0x37ce1bc8ba69be3)) (q (w 0xb826fac31105dd 0xc441784df783ee 0x37ee1c28ca69bf3 0x27c222dc45b11e5) (w 0x7dc6d048f386aa 0x27745a083c49bfb 0x37fe06686da93bb 0x2d82700c1eb0461))) (q (q (w 0x1cd46064e0383ce 0x23ba702c99f0e32 0xc7c4da48ef8aaa 0x25c450349b581ce) (w 0x312a703c2b918ae 0x6c4704c2b9139a 0x38364b28bb49c17 0x2722620c7231881)) (q (w 0x37c6fa4e0f86d2 0x36266c482e09c23 0xaea709c1450281 0x168431542bb80ca) (w 0x167c26a86309c2b 0x386630e8e149c2f 0xbfa70dc249066d 0x7744ad4e1d83ba))))))) (q (q (q (q (q (q (w 0x2b8e571879e92b7 0x23da70fc4c9094d 0x1c06c48f78ab6 0xfc44774007840a) (w 0x157446c84af082a 0x23dc22d845708aa 0x3544a4420588b6 0x187c59e4455819a)) (q (w 0x116e0d98c2a88af 0xf1246cc1f5197d 0xda470848ef86f2 0x38461aa864291ef) (w 0xf1a384c4f70e11 0x139c40b4e2186fe 0x10bc28d4e2389d6 0xc2444a442f8a2e))) (q (q (w 0x389e2578a389c4b 0x38a62f485eb1801 0x17ac5bccb790799 0x225c275880a9c57) (w 0x6c415c8e2a9c5b 0x16c42d488549c5f 0x14ec29e84431212 0x17ec48181f703de)) (q (w 0x240a718ce2f03fa 0x38c4545858f0a76 0x38bc0f781fd0572 0x182a717c5fb0bd2) (w 0xefc3228e318cee 0x34c62e89a89c67 0x17ec4804c5d8bd6 0x17ec2f989069c6b)))) (q (q (q (w 0x17ec62389009c6f 0x38bc2fd8d4d1c5e 0x35362fd89091c6e 0x163c6d84e379c52) (w 0x36c665589e3129a 0x12d462e881909be 0x38dc48088db1206 0x31766a68e2f0bf6)) (q (w 0x31726a6c40b1b59 0x7340b64c5d8aea 0x17cc62e89069c5f 0x7bc6674c5d8bf6) (w 0x17f42fd888c9c6f 0x38ee02185509c73 0x18446e58475080e 0x38e418b8905080f))) (q (q (w 0x22e42fd85f90c8a 0x17cc5be8c5d0bf6 0x19bc18b88969c7b 0x236c61c84751172) (w 0x38fc71e8d4c9c7f 0x31762fe85fb18ba 0x38f462e8e291205 0x29ac16c4c5d8bf6)) (q (w 0x17cc62e890694d7 0x17ec41c4c5d8bf6 0x139c6ad4c5d98ba 0x8e01184849a9b) (w 0xfae29b83eb0909 0x13ac7118255100d 0x10ae102842a9c7b 0xfee10883fb0a81))))) (q (q (q (q (w 0x3ac2a0c3f90909 0xfee2d983fa9c7f 0x390644b86031211 0x22e2721c14302c5) (w 0x2472722c8830c06 0x38ac0f781fd1432 0x19b448a81b10572 0x15ac48e4e4798ba)) (q (w 0x239a725c9f11c93 0x2b440298e4d9872 0x17ac0698c5d0926 0xdac41281a30c16) (w 0x391e62e8e471c96 0x392e49185ff1215 0x31744628e471089 0x393e2ba88e69c8f))) (q (q (w 0x278c2d985ab11fd 0x38a448e8e4f18ba 0x31747238929108a 0x24f6102893c9c8f) (w 0xe7204bc205012d 0x81436b439d840a 0x70610281c08daf 0x292a4ffc20513fd)) (q (w 0x8143bd4a4b840a 0xe8e10283a28ef7 0xafa3e4c2050f91 0x81456042bf840a) (w 0x29de1028a769583 0x22825bbc20516ed 0x81462848a1840a 0x29fe1028a7e98a3)))) (q (q (q (w 0x36d2031c20500c5 0x8145294db5840a 0x294e2f48732840b 0x2b9a728cc451229) (w 0x395662e8e53862e 0xc5c44c8c5d15c9 0x24a2572cc5d1c8e 0x6c448a866d1c2a)) (q (w 0x2534157878d1c56 0x39540fb897f118a 0x218c2f485eb108a 0x38aa723cc5d15ca) (w 0x21140fb82af0362 0x394c4624e5598ba 0x2b944318c5d1caa 0x391c62e8e5118ba))) (q (q (w 0x391e1fb842a95cb 0x6c44a6871d1551 0x121c0c081009ca3 0x12843608ad51c16) (w 0x239434282b900a6 0x4060d887db11a6 0x164c38d896f19a9 0x60615c8a8b18ae)) (q (w 0x7bc2f48ccf1515 0xae4342c5eb05b2 0x7bc0f889ed0202 0xb6c16c80d5019a) (w 0x2b9433085eb1ca2 0x7f4715410185ea 0x602729c91b0572 0x23b43e788cd0d06)))))) (q (q (q (q (q (w 0x35406681fd03e2 0x17a42f582db05b2 0x6c40808e531ca2 0x42416a83230cc2) (w 0x2372080cae50cd2 0x163c4f181818aea 0x25343c68e518c56 0x334272bc5e91cab)) (q (w 0x33462f582d903de 0x7bc72cc9ed0301 0x243472b82d91cb7 0x17ac08089131c52) (w 0x40657286670cc2 0x20cc0c184a11895 0x167c26489e3196e 0xf1c315862d0b1e))) (q (q (w 0x1d5c38e878d079a 0x20d42f486ff129a 0x395e0d887a91062 0x2a140ef86cd0d15) (w 0x60c25f8cbf0d56 0x12842328c4b0a3a 0x1c8c3ab8833078e 0x1e4c3c889ed0e1a)) (q (w 0x7bc15e82ad0f0e 0x334406a80d3019a 0x395c16d82d90d0a 0xbd462e85e90bd6) (w 0x19a408482d50646 0x210c3d48831106a 0x40441d81b10cc2 0x1212342cae50cce)))) (q (q (q (w 0x1d64140842b09d2 0x22ac0318b1106a6 0x1f0c0fa8cbf02e2 0xddc06480d501a6) (w 0x1c041e382db05b2 0x1e4c413870d0e46 0xaf415a82ad0f0e 0x1f345458d97054e)) (q (w 0x210c0d88685107a 0x20d441887a91076 0x18142f485eb0202 0x2b9433386090cc2) (w 0xa062ba88b28203 0x1e34315858f13c6 0x17ac60088bd129a 0x19a433088c30bd2))) (q (q (w 0x27b4140468595ca 0x22f434282d903de 0x40441788c31802 0x19a433085e90bd6) (w 0x24e4281410195ca 0x221c30188da8d0b 0x33466da853a8d17 0x53409c85791679)) (q (w 0x146441b837d01a6 0x131c27388ab100a 0x18ec1aa836b09e2 0x209c2d889f10cba) (w 0x6c442188310f52 0xae415a82ad06ee 0x1d5c38e83cd078e 0x181437f894d0d2a))))) (q (q (q (q (w 0x272c30541398362 0xb640f781011cbb 0x40457285eb0272 0x20cc59c8c4a8273) (w 0xddc3058493095e 0x1c741e683c70572 0x2b9437f894d0eae 0x209a572c1b10202)) (q (w 0x272259ccaff1612 0x394c4214e5f86d6 0x34c3e18b391cbe 0x4e457282db05b2) (w 0x4e60d881010bd6 0x20ea3e1c1ef1395 0x394e2578ae58302 0x398e3058e618956))) (q (q (w 0x223209cc1390202 0x139c2154e658bfe 0x120e24185389ccf 0x39a644986031209) (w 0x141a300c6011cc9 0x240a732c6590772 0x182a735c8910c06 0x38dc71541018202)) (q (w 0x38ae2f481b11516 0x12ac09c82b90302 0x1f0c16c4181895e 0x60441d87c39cae) (w 0x40425581390bd6 0x6066df88328273 0x12bc09c8e579b5a 0xc5c34541398202)))) (q (q (q (w 0x180c4154e6d9166 0x39be4178839062e 0x39c645d8317111d 0x22da300c6011cd1) (w 0x16bc45b4e6989ce 0x39bc2ba8e6c9ce7 0x40609c8101095e 0x8c209cc2b518ad)) (q (w 0x40423a423183ce 0x39be680833c9cdb 0x39d633086671225 0x2abe73a8aaf1251) (w 0x3174485848715a9 0x12840d882b91c16 0x24a44738b4500a6 0x31745578e6d108a))) (q (q (w 0x121c3308da8890f 0x101c72544879cda 0x17a42f58c01123a 0x31744228c5d0202) (w 0xae47154407890e 0x17ac3e14c5d9b5a 0x36fc0808611090e 0x121c7368c5d1066)) (q (w 0x1f0e2ba882e890f 0x39b42438c5d9166 0x2b92243c4070cd2 0x39b424384070cce) (w 0x20ac3018838880f 0x19cc3348914890f 0x38ae1438cbe9b7f 0x3652736c17f022d)))))))) (q (q (q (q (q (q (q (w 0x101c3064d959b7e 0x16b441b41018202 0x31466288b76880f 0x278a60ecc1d0465) (w 0x15b44814dbf9342 0x39de50b88409ceb 0x2ffa73cc101168d 0x27b44f181ef0b1e)) (q (w 0x246273dc5e90bd6 0x17a42f58e7b1802 0x4044928e790202 0x39f61f984849cf3) (w 0x39fe34b80f3022d 0x3a062d985ab1ab5 0x2d1a741c22d16c1 0x36646ad4e859cf6))) (q (q (w 0x3a266df8b469d0f 0x404745c56b1232 0x38fe2748e3e9d1b 0x18c5888d5b13e6) (w 0x39e67468e789d1f 0x18ea746c6651461 0x39e2748c4e70b5e 0x16d42154e798ae6)) (q (w 0x3a562d4842a9d27 0x240a74bc5cd0855 0x180c4834e998ad6 0x39e473b4e9b912a) (w 0x35142a841018202 0x39e62b489189cef 0x10aa74ece470a79 0x3a862d48e9f8b5e)))) (q (q (q (w 0x16b42154ea393c6 0x3a9e10286429d4b 0x3aa62b8856711bd 0x240a755c3b10619) (w 0x16a429f4ead8ace 0x3ac62e685529d5f 0x10ac2da84ed0c85 0x17ec3fb4eb3961e)) (q (w 0x40418c8eb59006 0x17e42fd89049d6f 0x40475a4e4b9c96 0x242275aceb71382) (w 0x2e9442f4eb78bf6 0x3ae61ab836b1156 0x3ad45becb7d124d 0x200c2fe87ea9d6b))) (q (q (w 0x2b9e71c8ae69d77 0x17e62fc85fd1125 0x1fca71cceb515cd 0x3af62578eb58aea) (w 0xc6475fc7e50c16 0x3b0608086610c1a 0x3b0e0808e7b1001 0x3b0c762c31913ed)) (q (w 0x200471487fa9d87 0x3b0c76281010fca 0x40475a87e49d87 0x3b067608ec317be) (w 0x38e2761c5070cbd 0x71409a4ec19d82 0x3b2602e80969d8f 0x3b1a683c1a11a0d))))) (q (q (q (q (w 0x16409a4ec780ba 0x3b3611685509d97 0x197a58dcb1b0bcd 0x3a0429f4ecf8606) (w 0x14fa769c85f1da3 0x3a144924ed58b62 0x210459488411d12 0x13ac6724e859d82)) (q (w 0x3a2625887fe99cb 0x4043f586030fed 0x39ec7148e6a8203 0x1a2a714ca251c82) (w 0x38a4243468b8aea 0x121c34581010966 0x1a2e20388268203 0x16da714c3550c79))) (q (q (w 0x30c35c4e4184aa 0x3a140808e389cd7 0x38e60e280968203 0x39ee1c082ad0789) (w 0x40674281011d35 0x2452742ceb71251 0x6fc04b4e359c6a 0x84429f41bf83a2)) (q (w 0xc1a74dc3fd03a3 0x14fa75bc9f3045a 0x15cc0804ec18b56 0x31e62758c789daf) (w 0x5b276cc45b139d 0x30c6834edb80ea 0x3b5c50b81009a0f 0x404182887e8203)))) (q (q (q (w 0x3b5e1068012860b 0x3b7641285fb1031 0x3b7e0128031082d 0x2fca770c4e910e1) (w 0x8343b1417982f2 0x7144ff4bf3840e 0xeb418641298252 0x297404b43ad845e)) (q (w 0x27bc5d24ee3875a 0x2da2772c1f712ae 0x4cc4f94b69855e 0x48462940dd81ba) (w 0xabc4ee8377060e 0x18c2a9885f0b82 0x11dc0b64121845a 0x4a4771807113bb))) (q (q (w 0x1944fd40718fb2 0xff429f80330b1e 0x3b9c01589dc9dcf 0xabc0fb856f1232) (w 0x217c03b89dc9dcf 0x1c408e811f1dce 0x1c630b812113e6 0x27761bf8b5116c5)) (q (w 0x238c6a280711156 0x2722038c9070962 0x1c449289c98cf2 0x230442089271222) (w 0x46c06e407190f6 0x33ea038c071024e 0x119c5b340dd8c2e 0x25fc28d8a671642)))))) (q (q (q (q (q (w 0x35c4d9893f0eae 0x283438c871b0e42 0x6ac15781f7079a 0x2d466a18720824f) (w 0x1f5c46888f5024d 0x1e545b1412789ee 0xdfc773cba71a87 0x238a775c8ab1dd3)) (q (w 0x20840d584b11c12 0x2304420849300e2 0x2444493890709ee 0x25343c68d1a80e3) (w 0x1a245908e0985b2 0xf141e683890366 0x3bb60fb82af17ba 0x25fc6bfc74b1afd))) (q (q (w 0x3bb438d893f12de 0x217c4f98617002a 0xd5c1a98121124a 0x4863eb88d111ea) (w 0x30c26484cf17e1 0x24944ba8a0714da 0x25bc75c8171066a 0x1e6439187010e22)) (q (w 0xb241bf8b630f3e 0x351409088ab0c46 0x234447a81450962 0x3baa090c90710f6) (w 0x238c093885f06aa 0x6ac06e84b1124a 0x13dc03881211042 0x23044938841120e)))) (q (q (q (w 0x1c6249887b1222 0x6644b78c9702d9 0x185c6e283c70f32 0x2edc4f789568243) (w 0x1c62598070824f 0x27ca64bc6171ad1 0x2464775c20b0426 0x1e644b78eef9412)) (q (w 0xd94455885f16c6 0x2adc6b382f1120e 0x230448889270622 0x12cc47b892501be) (w 0x38c4f94ef180e2 0xabc4ec8b629de7 0xd9c1a8885f1156 0x2c0418449d99a0a))) (q (q (w 0x35a44c083770ea2 0x13dc4ec89250c2e 0x238c07382ef120e 0x249c42083110926) (w 0x230477888210356 0x12c403884b31222 0x260633c89f080e3 0x27c643181d3115d)) (q (w 0x1c4580c6051391 0x20b45b188389a0b 0x215c5b1884a9ad3 0x74c2bb889e9de3) (w 0x21124f8c9f11de2 0x26cc38089f11ad2 0x124c30387750f02 0x3bd62bb886c93e3))))) (q (q (q (q (w 0xd5c4f88ef79052 0x34160388d0506d6 0xc3277cc57710a1 0x10c3ee87711bba) (w 0x2bbc36b8041001a 0x362577c0e100c6 0x1bb435d80890002 0x5b40328a3d0dd6)) (q (w 0x6640d081b3172e 0xb842f682cb059a 0xabc0fb897f079a 0x38423b8aef1df2) (w 0xcbc0a2810917ba 0x1c0439187751366 0x124c30387810d6e 0x3662bb88e68003))) (q (q (w 0x209a000c0710002 0x11dc5368aef0b42 0x25bc00088451086 0x181c3ba87771366) (w 0x668280710926 0x1324267857b1db1 0xe2457e8a6d1bbb 0x13dc6e28c03052a)) (q (w 0x21cc4d9872312de 0x185c3ba87810eee 0x21bc43f887d0c0e 0x124c00087b110d6) (w 0x22b2000cd0500e2 0x3882456c90916c6 0x20b2669c37f19a6 0x334c44fc89f0aee)))) (q (q (q (w 0x1dd44d988ad15fa 0x124c30387810e46 0x3b6606c884499a7 0x15dc4724cd399a6) (w 0xd4c77c8d1b1df7 0x3be6303877712de 0x3be44218d1b104d 0x181c3bb896f06a6)) (q (w 0x334c0008ed90926 0x18fa000c0711a0a 0x181423b8cd38cf2 0x2d8c4064d0580e2) (w 0x362416c4ef99032 0x20140d589449b13 0x124c1aa8573104e 0x26ec15c882c9dfb))) (q (q (w 0x26cc77c81ab1c42 0x181c3c087230eea 0x1c477e8ed90926 0x2012682cd050002) (w 0x124c2b988431bce 0x1c40008d051db2 0xf9c65088c88003 0x113c5a54d058e6a)) (q (w 0x3fc06389409697 0xe2461040c796da 0x6258800081ff 0x20ec76cc57711b9) (w 0xb3406789409dfb 0x3bfe36d8d88819f 0x3c060cd81a70d11 0x3bf2781c2b716cd))))))) (q (q (q (q (q (q (w 0x1c40008f058962 0x47608e81288003 0xa5430b862109b1 0x1af436086f50d5e) (w 0x181c3ba89b3018e 0x13662bb88b28253 0x437ac82f0962 0x1af45b6400180e2)) (q (w 0x17b44a08bd50916 0x1e0438087750e6a 0x34e235ec0cf0c0e 0x5fc2454bd58352) (w 0x2f6e5ed82489a73 0xd944568d1b1de1 0x26cc4b78ab71ace 0xc4447b87750eee))) (q (q (w 0x1c42498a7b0002 0x2f1c5d288a49e0f 0x1c8c0a28ab71ace 0x12c406c4f098f02) (w 0x1c478380d9908a 0x20ec7848a7a9e0f 0x1c42498f07122a 0x1c437a80010622)) (q (w 0x37d407180129e0f 0x3c261888d2706a2 0xf1c15781ab100d 0x3c361a68f0b878a) (w 0xddc7848ba71df1 0x26cc18883090266 0x3c263c087230eea 0x35a4787c2af0799)))) (q (q (q (w 0xd447788ef90356 0x3c2408d8df506ce 0x1e0439187751366 0x3c3476b83709ad3) (w 0x349c0738df505e2 0xddc09987810e46 0x3b5e00083110612 0x3b5c4218dc51071)) (q (w 0x26cc188830906ee 0x47838d690eea 0x201c3a58be09daf 0x2bf426984cf0992) (w 0x25c04c84b11df6 0x2f741bb8307045e 0x124c786834d01fe 0x22b25f0c3111a4e))) (q (q (w 0x37d45f08ef91bce 0x33e440248ad8926 0x40c08d88ad1086 0x1c8c4b78d691dae) (w 0x1dd43c087771366 0x60388f070002 0x13dc08dc1ab19f5 0x452648ad8c2e)) (q (w 0x603880d900e2 0x3c1206cc2af10b1 0x279a000c0710002 0x1bd25f0c20b0426) (w 0x1532000c0710002 0xa6c1194071854a 0xcea152c30d0676 0x3b220f5c30d03d6))))) (q (q (q (q (w 0xacc1e646f5807e 0x1bee37d848a99f7 0x334a58bcb1714f5 0x3b262758d6986ae) (w 0x13ac76bc36b19a5 0x3bee25885609de3 0x6ac7874f058002 0xe401e848e9e0f)) (q (w 0xdfc58b8b5a9e13 0xa9258bc839105a 0x2941e241eb83d6 0x2e6c0b881b706fe) (w 0xa9631182c91c42 0x2322786cec9162d 0x2e1269ac3e71a6a 0xd4c5774f118c2e))) (q (q (w 0x2e6405381b495df 0x3c4e14a85170a2a 0xcec183829b17f1 0x24fc533897e97f3) (w 0xf1438c871b1366 0x12cc4834f15855e 0x3c6625988209e2f 0x12c4471855d123d)) (q (w 0x678280010966 0x1e12782c273169d 0x22f278dc2130416 0x39c178856d17c2) (w 0x6e471c4f1d8622 0x31e063848a9c73 0xcd47108d070789 0x1dd43c0870d0e46)))) (q (q (q (w 0x84164837f0c46 0x31cc53189ce9a0f 0x3772531c3870152 0x238a6eec0ff052a) (w 0x38c1784f1f8aba 0x3c8e15b86889e43 0x2aa2792c4f71e21 0x2a428d4f278356)) (q (w 0x17244e781b3079a 0x1d5c2e58d3301fe 0x133c26489b30e46 0x2bf43ba87810efe) (w 0x185c27b84971aba 0x20d476488431072 0x3ca62b187a91062 0x146c217893314c5))) (q (q (w 0x1c8c3ab80ff078e 0x1dd43c0877f1366 0x13dc24b8d5d1376 0x201441c8a638356) (w 0x1ea441888351e52 0x25bc67c4f298ac6 0x20e424b8b169e57 0x3cbe7948f2d8ac6)) (q (w 0x7bc16c85ed1709 0xfc424289a1135a 0x15942ac88e31232 0x24fc48384f710f6) (w 0x2aa438c871b1366 0x3cc676488210356 0x3cbc18888410002 0x24641f88f1e9e67)))))) (q (q (q (q (q (w 0x2c2c26384850ab2 0x2104788879912de 0x7451e4f1189ee 0x3c7e4d98b84803b) (w 0x249279accf90f0e 0x44838f331e22 0x100c2484f119e5e 0x2462799c3f111c6)) (q (w 0x12147998f378ab2 0x25bc35a8b0b098e 0x3cce27b87990f3a 0xd041d7815b19a5) (w 0x217c12883551632 0x56e43d80c916d2 0xb8416d82b71909 0x172c07f83cd075f))) (q (q (w 0x1e4c4d987230e02 0x249430b8cf90f0e 0x20844f981ab02b6 0x3c4406480e101ca) (w 0x21043eb88d111ea 0x3216797831110f6 0x241a788c9dd120d 0x3ce638c89b316c6)) (q (w 0x3214788cf111155 0x2f8a642cf2f1082 0x1af4245872f09a2 0x125c27b861f0c42) (w 0x20bc2b188c08d7b 0x2012642cc8517c7 0x37c47984a6394c6 0x46428f291082)))) (q (q (q (w 0x3cc7998f249e5f 0x1b5a792c841025e 0x3c7c38c4f318fb2 0x714798885f1e1e) (w 0x241c27b8f250332 0x208278fc8410c2e 0x241c27b8f1f1e6a 0x16843184f1f8c2e)) (q (w 0x3cbc78f89249e4b 0x321664280011e52 0x298a78fc5631071 0x158c41a88310f52) (w 0x298e64280e11e3e 0xf345ee80ff075d 0x36343c9871b0e02 0x56c49284d319f2))) (q (q (w 0x21ec41089f30356 0x23d446887d71082 0x39c07080e514c6 0x3cb40adcc850192) (w 0x298e6ae8838875f 0x23dc4ec81ab1041 0xebc7888840990b 0x24cc4e7415b82b6)) (q (w 0x134c6c643af885e 0x56e0ad8be29e23 0x3c041e38f030799 0xb344c54be397ba) (w 0x3bfe5f1898b9dfe 0x56c48885631075 0x158e751890282b7 0x23a43e388c91dfd))))) (q (q (q (q (w 0x2182781c7010e46 0x341c4ab4f1f869a 0x6cc4dd4d0792ea 0x2d8c4394f29856e) (w 0x82c0094f2d90ce 0x236c2b685629e5f 0x341a2b1c5771aba 0x31a683c7810e02)) (q (w 0x2a41c386af0d82 0x146c07f83c7079a 0x42476488050356 0x13dc3d4883505ea) (w 0x1dd439a8497162e 0x1dfc3ab87810e46 0x15cc41488391aba 0x2c2c6ee8d32818f))) (q (q (w 0x31c421861714da 0x1ddc4d9872312de 0x13dc6ae87750f02 0x1ea441888351072) (w 0x3cc09940c78ae6 0x121401880130916 0x1e7467586b5098e 0x188c1bf8b630356)) (q (w 0x23dc41682f1100a 0x20e427b8d271be2 0xff479741338622 0x131c41e84850d83) (w 0x1e644b78b0b1412 0xd94416882716c6 0xbbc08d8805069e 0x4cc421861705e2)))) (q (q (q (w 0x349c41c84f7092e 0x15cc41f80c70622 0x194208dc15b0002 0x3c0c40c41338b82) (w 0x2c5e27b890491ef 0x31e08d80e7018d 0x2cec08dc9ef05c1 0x35fc16c4ddd83ee)) (q (w 0x3bb438d893f12de 0xb826bfc1f70c2e 0xc38086b7003a 0x743c98d1a803b) (w 0x3c3c0d986ab0dd2 0x2f6200ec1f7055e 0x1c644d9864b0b82 0x35fc00a89f3003a))) (q (q (w 0x23d478a8389070e 0x185c48f87d711a2 0xd4c5878d5a803b 0x37143ca81209aff) (w 0x27cc03b8e8f06ee 0x7442f806306a6 0x3b24492890709ee 0x760708001065e)) (q (w 0xcd40f881fb1cd5 0x1c0438882d912ea 0xb244838b5b0f3e 0x74455862306fe) (w 0x1f5c4688109028a 0x1a451e401d90f6 0x25fc1c38b670596 0x1bbc15781f71e2a)))))))))) (q (q (q (q (w 0x238a034c6eb127e 0x29942178dbf092a 0x187c31082d90e5e 0x234447a8a4914ce) (w 0x3a1a090c4f710f6 0x4841bb8b0f0cf2 0x262c034885f06aa 0xcbc3eb88d111ea)) (q (w 0x1c6c49f87191366 0x6ac55487210eae 0x48648384f710f6 0x1e5639187011dfd) (w 0x3a1e67c8e6b8f26 0x4844558f391c41 0x20840d58e87124a 0x234447a887b003a))) (q (q (w 0x56c06388410fae 0x48669e871a803b 0x1214214825d1519 0x8bc11689f30062) (w 0xf241bb8309060e 0x6ac26982af0242 0x359c1a6882110be 0xbbc642892505e2)) (q (w 0x10a6483831101ce 0x217c1b28cf91041 0x2d6c3cc896f1dde 0x249421488ab06fe) (w 0x39c17882ef190a 0x210400e8311120e 0x56c00080c7123e 0x230c68d884c803b)))) (q (q (q (w 0x1d5c78984c715de 0x1ddc3bf89b312de 0x13dc24b86070eea 0x3b2446186171172) (w 0x1eec45a8109028a 0x34e41cb40c79182 0x1af43898a67052a 0x1cd427b898b12fe)) (q (w 0x1e0438087751366 0x125c303877f0eae 0x10a61aa8980872f 0x2134214856d1179) (w 0xbd408488b9072e 0x23043dd88b1116a 0x379c4614397865e 0x28b4063880f072e))) (q (q (w 0x286445e40c79182 0xb2416c81ef03fa 0x1c0444d81d3109a 0xe5e46086070f02) (w 0x279c19b822d1465 0x1ae445e83fd0186 0x7bc0f881fd090a 0xb640648021098e)) (q (w 0x230c6f38975140e 0x226c31182c9072e 0x1c34380896f018e 0x181c3ba87810eee) (w 0x40848869145a 0x22fc41787bb1162 0x600e88c102b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,42208019458407957370471941469199319137),(3,48522420038801344739023957520084541444),(5,2150098839976533167854894152990724),(14,42208019458407957370350329985005002817),(17,990910678431768709),(42,9740205143287027277828),(43,9740205152083120300036),(47,83572548509828),(48,534850550051387489403358281860),(49,102815948365981),(52,4650244402266238864262899297742232099089522694),(56,127006412234918),(68,14942214005766452543494),(74,103366643687583),(75,95668115996806),(81,12986944728738331500553),(85,128451320029296518781566984),(90,1135043460841013357),(92,9187546028826126966950),(94,8707800064226497896588),(95,126457260539968),(103,4464643538975809839123),(108,8264916016938707460137),(110,38388006895683750492110877),(127,1441221706257014815),(128,974901),(130,10604445847),(131,65288783480748355504734344),(134,16711630906),(135,1582191373794258791636246970105860),(141,176475173322772),(142,977381735259152537),(144,176480005619757),(145,10805747849),(147,4685765761137155317796),(148,6378277179301317026472201341123101497084939845609449811214342),(153,1720506457818644542),(156,1441205211434950681),(168,47193313633483460329740996343027089420),(184,96725650673923516201844767),(188,3501383072076922303766703468608220092350824471),(192,15302459432),(198,869299194237894807),(201,101167352037535),(218,1582186419313723367543556622385158),(219,1947304454500553425822304321011718),(223,869290396399902854),(224,1013405584475758726),(232,1062975419295572101),(233,1387141124380270633),(240,15237560108913170620451),(245,8486358061202238005398),(252,37783433323401100503883788),(258,16980484269),(267,125356406571173),(270,869298094726373530),(275,10847144907794660253730),(276,14647174191377277050914),(280,100067236438181),(281,126455515504802),(282,130870573697653067947089961),(283,118781573940590636859768898),(312,71636086715060426458071173),(313,123151745294385),(320,109964048203817),(330,14093884496544902397999),(332,15301812264),(338,3568546647521194138901608314881882788102078470),(349,15827941476119320141841),(351,58337570675921678262050950),(353,97318457409695),(361,14499438109751106387972),(366,14462814860124271362078),(367,4612172439626294001684),(380,1396149973036613654),(384,8486529193584326156325),(386,17047126135),(412,584365431650461100515561529484),(453,11437512782895236112425),(462,869299743993495686),(463,125357211459648),(465,869299743725060230),(470,1040434330542137494),(471,263407354616386067684144206338408100441627688632975366),(488,314474553264218045378514632729),(501,881479806860929592300569116708),(509,125907840114821),(514,179227241021511),(515,1139541011544252456),(516,1884359),(521,284375701607084907073009647046406994147816392953593862),(525,8265114233055598477448),(531,15053020595190753755202),(533,1917132),(535,12986944728738331992096),(554,123615100264523036400721926),(555,2576170582233198251804808091779078),(556,17047478430),(557,175928370536465),(559,2576128492272047016320048250077190),(560,21103644591356310488466182758950109190),(568,11400484171913575448596),(569,114912656949392),(570,16711753912),(577,129757741818073),(579,12214788136),(594,109961364316249),(595,2535571098588731946571302363709446),(620,900825486711062569),(633,103367511445551387431854150),(640,8412553061708635938874),(641,12913288357382577635358),(643,15034212510),(644,139654017663150),(649,14020088505352818663457),(662,2048768509300306193827614299308036),(664,2150187987981889525463080228667396),(666,124826092412249133610844197),(672,990910679035838597),(674,945824577910340329871881256999),(676,77077544396103195135762582),(688,15436677241),(689,1693492556233187369),(704,2251510887994791519974630409420804),(706,126941712560545388294848554),(714,208915598762085),(731,1148547663124029610),(732,138554371768492),(735,38386973832963681820024854),(741,14093884496543895527471),(744,131407344877742),(745,1396185707433091094),(760,1544801750317023282),(764,126456052047991),(768,15436529783),(777,140754200109240),(778,1139547610023657656),(791,6789217065776431997076),(808,1720444884026638398),(809,1144045712897966267),(830,2028404381750012634529708617285636),(831,14499438098204019703812),(832,1825580282690812405835944039596036),(833,14647012050793696116740),(834,58160661711664728167154769337147179033),(835,14794766178158820032578),(836,14610172612439680614406),(837,1139541011543195688),(838,15089787958356128956422),(839,2398342471100536193044),(840,176479737397336),(841,3481897),(842,3514653),(843,3547417),(844,15237542081323072151574),(847,3252489),(849,3219725),(851,3350797),(852,14351918195407746891782),(853,14462598659850004201478),(854,1860053724232704050),(855,14794640053176776130566),(856,3481969),(857,71333523232275341860118673),(858,3514711),(859,3547437),(861,3252501),(863,3252503),(864,1031432628711235718),(867,3449113),(868,3514649),(869,208915598884965),(870,3219739),(871,1058441031329284259),(873,3350811),(874,3416349),(875,6899906537417474179206),(876,3547421),(877,119988322805682997972582406),(878,11419197076555677939049360733958707010131013451780),(879,3252517),(880,3252519),(881,3449129),(882,71334187369105191335133341),(883,3547433),(884,3219755),(887,3416365),(888,2531629),(889,3481901),(890,905319193217540233),(892,37783396389402547207905321),(893,13909376508015984435222),(896,3547445),(897,17114800353),(899,1148554808674230453),(900,93998668479510228809474070),(901,3547447),(902,3383611),(903,3137851),(904,3547451),(907,141303285129407),(913,3547457),(914,14499618272979467206722),(916,517249968874847473924858459855352206852102),(917,262472608100405034159400132612),(918,309521886043776935682948923472),(919,14610298737421724516418),(920,262472305979671133941301526556),(921,1711436586065600541),(922,3383639),(924,3449175),(926,10872717379),(928,13355991172),(929,10872717391),(933,208915598762029),(935,109962035494984),(938,13577375654783715246128),(939,3514721),(940,10872717352),(942,4686036011203349413976),(943,3416421),(944,3481957),(945,139648849444990),(946,125355198283876),(948,89070911914012),(949,126454709911654),(951,4612235522459690565682),(952,10872717398),(953,89070643478552),(956,9335110950025413558412),(957,1148522920622030982),(961,1135006623510863996),(962,123156175028320),(964,209465086230616),(965,93697912764126968506892313),(970,8782597818727640525625098340900870),(971,8671001142324062691491),(977,11437512784544503603238),(979,11437512784544503603222),(983,94568872706092),(985,98966919217204),(988,136904298733752),(993,12885499968),(994,119697676230353639839383581),(996,58337570662409229239976070),(998,125352715067432),(1035,128656551936028),(1051,15705145384),(1066,128656552067116),(1080,128656552132660),(1093,128656552149046),(1103,109963646017594),(1104,869290396399935622),(1109,12483231802),(1110,38388006895680451890389021),(1115,128656552230976),(1132,3434452247611263752108058764759410025710010372),(1143,1441187618846335024),(1145,1153060608197222573),(1147,130871975929439041580605481),(1149,138554170245244),(1151,139653681873022),(1173,175926223028269),(1174,15436906617),(1175,1008906380210020406),(1176,83571004678233),(1177,106389051204313617468227613),(1178,12986944725439058542621),(1179,12618009843965538787359),(1180,12618009843414642122777),(1181,94019318235268),(1182,1013405584475791494),(1183,3416373),(1184,4464643538975810011156),(1185,15237542063728671211542),(1186,4464643538976615276576),(1187,3121529),(1188,15089733908562725355524),(1189,208915598770235),(1190,3449141),(1191,140754468831457),(1192,2150158270771006118228631549427716),(1193,77076068507949713904205980),(1194,169328482099220),(1195,169328750534692),(1196,125907840114851),(1197,12961311711839042777250506621497425924),(1198,2629913),(1199,3088705),(1200,4464643538976615415840),(1201,3383607),(1202,2629943),(1203,140754199961781),(1204,815246651383922820),(1205,140754199969945),(1206,140754199961753),(1207,3416445),(1208,3121473),(1209,209461327675424),(1210,169328750534676),(1211,3121461),(1212,1441205211435089945),(1213,1387164214258737193),(1214,140754199945369),(1215,1387137825644060713),(1217,208922041360492),(1218,842272647127736468),(1219,103366241058973),(1220,193140408490553001469529890820),(1221,119997251088368065889673222),(1222,1860053724232958002),(1223,140754200043673),(1224,101167217803417),(1225,1153061707239137463),(1226,38388006990268137216655401),(1227,123155503849561),(1228,238047824592916),(1229,125906229436550),(1230,11843381719552337231934),(1231,11806353092076257017881),(1232,1139547061073256568),(1233,3137879),(1234,3137847),(1235,1139536612423999645),(1236,1441187617638162457),(1237,106390158035981836896362528),(1238,129757741818020),(1239,125907303153798),(1240,3449209),(1241,3383679),(1242,1121522213444591750),(1243,1031427681110368429),(1244,129757741351061),(1245,4464643538976615301152),(1246,3121505),(1247,37783433305411993916342304),(1248,16711614617),(1249,16711590041),(1250,1589806406750830624),(1251,209461327560736),(1252,76776124715046115403595933),(1253,15369707684),(1254,194068164771872),(1255,2150158270771006118235229424582662),(1256,2393542229418190921537392270819348),(1257,115457101795695840444506167),(1258,1031427680908771462),(1259,3137889),(1260,344406965225682645189204566764525659168800),(1261,1153058408301519029),(1262,4685909891719199416361),(1263,833265447134494760),(1264,9482437169997410730036),(1265,15839568073),(1266,102265454100538),(1267,105563988983872),(1268,1139547609419489464),(1269,1031430429889437869),(1270,15369576612),(1271,2629941),(1272,42207390644287308488167022722397249589),(1273,136350314561656),(1274,1693419988264427607),(1275,136902688047257),(1276,85838345315523856779345932),(1277,37783433354926297895436300),(1278,1764762774112797123438590556241924),(1279,828762947555868816),(1280,1582186424452580546205703156662278),(1281,1387138925356941332),(1282,91820294979716),(1283,208915598639163),(1284,1711437685778587693),(1285,11806208973589176516640),(1286,2398315446753187594260),(1287,1139547610023395481),(1288,1139511872942612643),(1289,140754468577477),(1290,1148519072331456662),(1291,8121147432),(1292,139103590260900),(1293,846776247359135892),(1294,1139510223138218132),(1295,29318849481636657039089684),(1296,139654017687726),(1297,1139515171880018074),(1298,140204713124056),(1299,869297544769233046),(1300,3137917),(1301,4686036004055584038967),(1303,12986944727088527310875),(1304,140754468479133),(1306,52178486787628681143596889899664859186),(1307,1153060607593193629),(1308,1031445275444060308),(1309,1139547610023428253),(1310,6085460710890110692861538700902412),(1311,7416311779893550694536),(1312,1148521271623278762),(1313,1148520721666203798),(1314,1153060607593242781),(1315,140754468429981),(1316,14093884496543493054526),(1317,1148522920890466438),(1318,206722749636726),(1319,4464508418342739378208),(1320,1148557009912299708),(1321,1711436585864273949),(1322,113945612223048259501203497),(1323,11585104753182225391642),(1324,15369576557),(1325,139104932602009),(1326,846779546565075101),(1327,208915598639155),(1328,1387208744345378836),(1329,206716306989096),(1330,9150611980239077974053),(1331,1720444882952634419),(1332,11585127269531094761514),(1333,4686035995256739479588),(1334,208915733127276),(1335,1744450650320982405170890815881220),(1336,16711950529),(1337,169883070341228),(1338,1441221704109449264),(1339,8523265057397478129798),(1340,10469974044),(1341,206716709838936),(1342,109961632751644),(1343,797232802361991302),(1344,4612235524110300315736),(1345,119997251088368065889599494),(1346,2555776747748960717202868393869318),(1347,1139547610023493780),(1348,207261499015204),(1349,37783433354953237272592409),(1350,855786744947376279),(1351,209461327675440),(1352,4612172442925231693872),(1353,562985691509088301),(1354,11437445230550093021225),(1355,1148521271623344298),(1356,12483518615),(1357,71334187369106840803901597),(1358,176475307679764),(1359,66497856892333821625868436),(1360,9335174027361385980077),(1361,1148554809278111897),(1362,84628386370159656615223316),(1363,2398315442904896897044),(1364,175926222856224),(1365,11806488200064876650521),(1366,12986944727638820331552),(1367,1157562001888608352),(1368,1031427680908976276),(1369,139104932602040),(1370,11843273600171703156777),(1371,103366442524829),(1372,103366442524825),(1373,26598766346961997491544072),(1374,12986944727637813362713),(1375,106389051208817216625811481),(1376,869292046472691846),(1377,11437373172956055093273),(1378,169328482099236),(1379,26296534919090384597680153),(1380,1013420430231576724),(1381,1144037459111125081),(1382,26296534919090384396353561),(1383,11437512780696078565398),(1384,26598323611591230288461832),(1385,70729171052472615723876506),(1386,26598766324441800062976008),(1387,1121500773102297238),(1388,842272647731773588),(1389,35665710034614559919357984),(1390,26296534932601183614009369),(1391,1711436584387567645),(1392,74961665948353913049776276),(1393,210560839303200),(1394,15034024032),(1395,17047142519),(1396,1143983581094944841),(1397,84628054391824420939399176),(1398,14351864145614343290884),(1400,14093884498194169839678),(1401,4612231004565740625940),(1402,131403183644834),(1403,13422878841),(1404,1387138925357015081),(1405,4612235524110300184664),(1406,572025880273715288),(1407,125347882704933),(1408,76776124606942131891970169),(1409,14094388937636923261046),(1410,103366643761215),(1411,8053089726611606117099180201844742),(1412,1026915276597567525),(1413,208915733127260),(1414,1026904281481256984),(1415,1058450378654703789),(1416,1058450378587480221),(1417,12752183431),(1418,209460522156052),(1419,1035897740129476703),(1420,855787295844180131),(1421,111230584243927054073593904),(1422,103367511432038939214929945),(1423,138553766936617),(1424,14647012061241271173124),(1425,1148520721598988442),(1426,9371954879332323631193),(1427,12483076154),(1428,136354743648297),(1429,12215083159),(1430,13904122818233013486354436),(1431,125359358943328),(1432,140203505017030),(1433,11437553318590417379366),(1434,26598766346968594762637317),(1435,9482747973347549380672),(1436,125355868725285),(1437,1441187619047579689),(1438,262472608100405034160608231430),(1439,846777897163530403),(1440,1445684620799877161),(1441,38387896057571878250078249),(1442,1157564209166270528),(1443,136352864600105),(1444,4686022490505976725552),(1445,30830265051100522454581254),(1446,1720444884832018494),(1447,572013781887442992),(1448,11843246596168339759136),(1449,139653682094278),(1450,1121499673590669476),(1451,572013781484757033),(1452,136903694672053),(1454,2810137),(1455,1008892082800304153),(1456,101167352037528),(1457,14093884482798926438459),(1458,1139541013222031412),(1459,119688341966159519812812806),(1460,2398315445104255696916),(1461,1445725306757038142),(1462,10256632915856673923093),(1463,124830113842996745295560791),(1464,4685765761137155244052),(1465,1261056275853246471),(1466,140754200043703),(1467,633900562867675701213234724998),(1468,2398315447853504561184),(1469,1139539913710731452),(1470,139654620708983),(1471,1026915284114751629),(1472,9150485846458861035529),(1473,129757741686985),(1474,1720444884832018526),(1475,29318849468125857552998420),(1476,140754200305865),(1477,1135006622973657132),(1478,136904298799288),(1479,1720444883556638779),(1480,1139536614571606189),(1481,15503056935),(1482,1720444884563222575),(1483,1720444884832141391),(1484,14093884496544901898271),(1485,1441187618846269481),(1486,1441187618846138393),(1487,1585320401054588960),(1488,106115154485405),(1489,1261056276323049479),(1490,11806488200064876781609),(1491,1441205211435089949),(1492,11585104751532957933594),(1493,25577260004510761416228180309431184015494511493124),(1494,118479416146543790589607942),(1495,105564659392553),(1496,1139541009933639732),(1497,104465954168855),(1498,175926223028265),(1499,1441221704109482025),(1500,980472087565787576298069237766),(1501,15237542078024470020118),(1502,94562362466344),(1503,564532698138107373520033136656),(1504,425883413369146834369548369936),(1505,125906229436460),(1506,869298644078395420),(1507,8264992624863697272860),(1508,1441187618107891729),(1509,1441187617638129681),(1510,628911625031406149845175746576),(1511,11437445230550361497641),(1512,1148547113099706558),(1513,18445249447015289697669830032568221702),(1514,106389051217824415410790417),(1515,12961311729172319095035640455412973574),(1516,130857387352227),(1517,2150128550537476016981492537360390),(1518,1441221704109383721),(1519,16711606425),(1520,1031429879932166208),(1521,980545229865414659284123492358),(1522,38387896323305699291963447),(1523,309521886043776919736875819033),(1524,140204444229816),(1525,4685909891718796730393),(1526,1121496924677243028),(1527,8032705742153564118512365650313222),(1528,28683330126454147512456834814838538996538088325138),(1529,1144013822765604990),(1530,131403854700706),(1531,127006882054306),(1532,8486358061202238013623),(1533,169882935853115),(1534,402940850465016744866971733904069310488584),(1535,4612235516959112183844),(1536,4612235513110821486633),(1537,14093884496544365551703),(1538,2892057),(1539,20936923117559486195339417478492135430),(1540,4612172457769041264672),(1541,842272647731773593),(1542,12618009847264073670681),(1543,14093884494345342009395),(1544,1387141124380139545),(1545,84628054184646193965113349),(1546,12064648055249806393410),(1547,11437553318590417379350),(1548,1153058408301600951),(1549,128654404575399),(1550,1153061707775795362),(1551,176480005865580),(1552,1441205211435089951),(1553,1441205211435032607),(1554,869299194237894814),(1555,1135009372893569078),(1556,238047824592932),(1557,175926222782481),(1558,125905692565638),(1559,1148557009912266936),(1560,139104932864188),(1561,1148557009912447166),(1562,84628386437707053687554068),(1563,125907571744931),(1564,17181909193),(1565,175926222757905),(1566,140754200305848),(1567,208915598770227),(1568,1950128462002315305),(1569,1391679362986426418),(1570,17181909217),(1571,139104932864216),(1572,16980582625),(1573,12986944728738331959328),(1574,169334790332452),(1575,1445722006745423892),(1576,5192913411011999348847916925296774),(1577,1040435979809480854),(1578,837736057117556761),(1579,1441205211434975257),(1580,15034212513),(1581,14020912673430744506413),(1582,13423345728),(1583,140754200109209),(1584,5192928279889528504252182466789408),(1585,1067482317055287450),(1586,84628386370166254490329113),(1587,15839568089),(1588,63144577091456966753701091441725644806),(1589,314470320990737138909272211462),(1590,14093884494345342271579),(1591,29318849441101510674194452),(1592,136904298659993),(1593,2576170576490284032236265043787782),(1594,1441205211434917905),(1595,140204444229785),(1596,139104060022941),(1597,1441221704109383712),(1598,8412553066102185599013),(1599,7971754532725210308949869229817860),(1600,4686036004053637849120),(1601,1139511872942481556),(1603,1582216129874555527191914881269764),(1604,9334921798841802350744),(1605,343042845704939769747849090504414275813416),(1606,1967628966458137380985054450286598),(1607,15385147566806989709348),(1608,136902688022681),(1609,136902688039093),(1610,136903694672025),(1611,2576175540340474227745190119456797),(1612,210565000568940),(1613,208915733127269),(1614,229251731570724),(1615,176479871082532),(1616,12618144956902229598278),(1617,106390084249006641569308697),(1618,169335864860725),(1619,314474553264218049226805329945),(1620,15369576485),(1621,11364225794680527855669),(1622,16711950520),(1623,8377618127575923848265120891322372),(1624,208915598630941),(1625,171516769864796046878317748015293614186502),(1626,25502392427),(1627,63140865323836744350787136037151031302),(1628,980563363679048010365646946333),(1629,1153061707373330590),(1630,983017480915911186971438923780),(1631,419240837358325359305714266051415610802180),(1632,119997251088368065554096134),(1633,1693419988264427545),(1634,572013781887410217),(1635,4686036000205347151913),(1636,435579043897361967706576557386363226685446),(1637,17181909145),(1638,99517413490845),(1639,15369273453),(1640,15369347236),(1641,76776124715046117282676924),(1642,980563363679120083354257047618),(1643,208915598680141),(1644,208915598639195),(1645,208915598680155),(1646,140204444491992),(1647,4612231007312170688537),(1648,229256563998828),(1649,1711436585126076507),(1650,1139529466135158937),(1651,12986944728738600517705),(1652,314473646569911867457222787094),(1653,2576168112700238546999185020272672),(1654,106390158035981287140098077),(1655,1031427681110368419),(1656,84628054283725385901482004),(1657,84628386370159656816549908),(1658,108312969625734),(1659,9371986446865745240198),(1660,1711437685778554909),(1661,1441187617906622481),(1662,7969822190145161576581),(1663,990902432094724249),(1664,10403119255),(1665,84628386370172851560062996),(1666,1860056471602659395),(1667,7646782886665987351421507783270406),(1668,115457101795695840645857311),(1669,140204713124024),(1670,1035933478955040817),(1671,9482747944760381505580),(1672,42041886154685317175639658748159852576),(1673,842274297536028820),(1674,9408839381174296338594),(1675,5756068751471416713240),(1676,1657454962382864432),(1677,208915733127213),(1678,1076489516310028442),(1679,855785096552341656),(1680,9408681751338913300631),(1681,4612172460518357049369),(1682,99516675170438),(1683,12349530247),(1684,684600475647549464),(1685,815240603197677592),(1686,1153060608666935469),(1687,1153061708312830135),(1688,8412530538214551486492),(1689,14093884498194169970782),(1690,12618144968447705677891),(1691,980563363679120080605477978178),(1692,103367511432038939214995487),(1693,684616968859017240),(1695,1153058407294967991),(1696,1153060608600219836),(1697,11843381705806361141307),(1698,1638599),(1699,7121289991998451941527),(1700,1116981778567045240),(1701,1657385143259897873),(1702,1139547060871864440),(1703,169882935984220),(1704,208923115102300),(1705,84628386433217747979804692),(1706,1153060608599883949),(1707,8032626513990533241755717719015430),(1708,5152276789468475225108085965226110),(1709,136355146989688),(1710,206716306989143),(1711,855786745148711066),(1712,945879886450987580949023612969),(1713,140754602934335),(1714,136904298733751),(1716,628950013665657792779689353373),(1717,517250301749810843667535316035428029693958),(1718,1711436585126076493),(1719,9371972910221762240575),(1720,1744480360882367976155257424183302),(1721,1693423287000637465),(1722,1067482317055295675),(1723,56826413396900891879309452),(1724,1031427680908771461),(1725,84628386437713650757320721),(1726,4686036004052832387092),(1727,74960927943475827477553272),(1728,125906229502109),(1729,1148524020469555370),(1730,9335083946570597974070),(1731,154484940767252),(1732,119997251088368065554128902),(1733,1139539363417735222),(1734,1878069770264682516),(1735,1396185707433091110),(1736,9187451425191371735092),(1737,9482747950257939415094),(1738,1157562001888378944),(1739,208915598860396),(1740,140754468577468),(1741,1148557009912176828),(1742,30527775301252385926938665),(1743,1121502422705283236),(1744,2398315446753187569689),(1745,14020912673431214268436),(1746,125357211066432),(1747,138551887888425),(1748,16913072252),(1749,13423247412),(1750,15302459433),(1751,1884388),(1752,69219120713217981409108021),(1753,15436677160),(1754,15906676909),(1755,99517413482653),(1756,3726535070953660391465),(1757,12214411318),(1758,11437373172956055117849),(1759,1139547060536156280),(1760,125359358738505),(1761,125357748912192),(1762,14093884498192760496190),(1763,98960409002033),(1764,38388006913682204338290733),(1765,16711737528),(1766,1157565308678693022),(1767,176480140107884),(1768,4686036004053637849136),(1769,90673421260580225223573545),(1770,4612172460517820334109),(1771,26296534919090384597655577),(1772,17614096554156082120668578286408024070),(1773,36574359911841474718187545),(1774,2398355981899217051668),(1775,144294678971646624732516993322805295824902),(1776,8486358058452586348694),(1777,77378373745328265700499616),(1778,1153060608667033787),(1780,1012664271464551554390421651462),(1781,102816485245085),(1782,11806353092075116109849),(1783,1031427131153162388),(1784,1139513522411446420),(1785,11806353092076055748637),(1786,846777347407552660),(1787,1387137825308483604),(1788,824258248618221716),(1789,314474553264218049226805272601),(1790,19647000139807061178556441),(1791,982944340424155119391864954886),(1792,100067236470951),(1793,828762947824410776),(1794,240188780588150954005828599833),(1795,37782510945674365168328729),(1796,4686035973816061370404),(1797,29319919509897518627758105),(1798,170978420703273),(1799,140754468380829),(1800,1139540462862295213),(1801,10604470301),(1802,208915598884909),(1803,208915598516253),(1804,208915598368813),(1805,52178243294709244506054344116218904602),(1806,93696104699460626273296406),(1807,20771398456974586570857357837525565446),(1808,1441221704109482016),(1809,139103926198300),(1810,9150440845654275063862),(1811,1121522216062230676),(1812,1153060608666984621),(1813,3434420939639604184864141953612790400483901444),(1814,995395581528948764),(1815,68010194767478374821666956),(1816,9372081033454781399232),(1817,9298280532616628133953),(1818,139653010088032),(1819,15368822821),(1820,783714856385847430),(1821,15503769735),(1822,9335047899630495170588),(1823,118761014403205),(1824,9408902456312050704557),(1825,56826376431345803499569292),(1826,105565331054656),(1827,15705350341),(1828,139653278580777),(1829,17047535735),(1830,1153061159294713928),(1831,139651399532585),(1832,114856402481050574767521833),(1833,136904231821408),(1834,93397969182890906916487209),(1835,1867976),(1836,1031447470976794665),(1837,1031447466412941349),(1838,140754200338596),(1839,140754468315293),(1840,16711884896),(1841,17181909088),(1842,9445881514501187559607),(1843,16980459741),(1844,1139539363417817152),(1845,7727912519337753663579841274028038),(1846,84628054283725385901481992),(1847,855787295844008087),(1848,9187487456735156240438),(1849,9335119983066949877824),(1850,125352446443561),(1851,15503786150),(1852,136354743648329),(1853,175926222970927),(1854,990910678767403141),(1855,15975560459756863954952),(1856,1117023015085121656),(1857,1040432681274597528),(1858,139654889177207),(1859,21104029974469940051260169932947824646),(1860,1117012018089361432),(1861,139104864895017),(1862,140204712665245),(1863,74961370665333596506792056),(1864,140754468774093),(1865,139104127631533),(1866,139104127590604),(1867,140203773452492),(1868,15301525545),(1869,129757741424773),(1870,15705350308),(1871,139104127631589),(1872,16980484325),(1873,16980418761),(1874,139104127385773),(1875,139102986404013),(1876,15302459513),(1877,1148520721598955670),(1878,15301812310),(1879,1139539913710534820),(1880,1148547113099509926),(1881,9334908288592877297821),(1882,109961363660824),(1883,74961924067654159196782712),(1884,6490997545788787330584058949804073),(1885,1144014371111755800),(1886,1121515614427750424),(1887,140754199707672),(1888,1058471819668201636),(1889,1148548761897123998),(1890,136902688039065),(1891,65289410679056260041703569),(1892,76776124715046115403587741),(1893,65288783381669163501232261),(1894,127006882062499),(1895,9408911456361392824487),(1896,9150616492638356144248),(1897,9150616492637751803948),(1898,1139536612960870564),(1899,628950013665657792779689238685),(1900,1008916275814727721),(1901,66498484090639526938181777),(1902,139648446685212),(1903,936859236700561541),(1904,1053963820920447028),(1905,571985124563274103195517976710),(1906,4685765761137155350569),(1907,38386973832963681820303389),(1908,4685909891719199416349),(1909,1117018613817319544),(1912,76776124715046115403473053),(1913,9150400301163202388088),(1914,900818889641197609),(1915,109963243364404),(1916,115459278664623873505894428),(1917,126458401071225),(1918,123158725075040),(1920,119686534126683053747314694),(1922,8264713358805846990907),(1923,11806353092075116109853),(1924,12618104422856315822087),(1925,96720411951746562608578601),(1926,2832539047179324733200101299945929279397175336),(1927,1441187617906696224),(1928,15385147560757058314260),(1930,38386863053418397889306665),(1931,119307280253014),(1932,977366891315003420),(1933,1031447472118210656),(1934,58035191665068831396069417),(1935,9298010296295671955500),(1936,828761848245592197),(1937,980472087565801094244515168262),(1938,208915598639149),(1939,1441205211434917917),(1940,36574359911841474718015505),(1941,1878070871991263261),(1942,115459278772710264562786356),(1943,1031423831544217732),(1947,1117018059967356969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467433,get4 s2467433 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467433 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31e3bb896f1a35 0x20bc4608f1d0001 0x15cc41d4001803a 0x40adc911003b) (w 0xe5e10987848003 0xb62214cf1b165d 0x1c6c4d9893f14ce 0x49a35cc3c70e32)) (q (w 0x2f7c00046bd83fa 0x1c4e5e18b548003 0x100e20184950911 0xf344c0c09b036d) (w 0x1e4c1c483870e46 0x28242d289fb1b92 0xa924fdc617055e 0x1bdc4a6870d0e3a))) (q (q (w 0x3944f942a592ae 0x28ce34c8750945b 0x218a577cb9b17ad 0x25d445780631bee) (w 0x2f5e2b9892696b7 0x600088450002 0x2642c56d1239 0x8dc355400197be)) (q (w 0x2f865f082f2846f 0x34f61c2837f1101 0x359e109820b0eb1 0x35864b189b31ac1) (w 0x2fd26f3c2350f3d 0x2fd62a8854b03ce 0x158448f856511c5 0x2d065a08b3a9ddb)))) (q (q (q (w 0xffa777c61717c9 0xda44e4402d805a 0xc9625983251393 0x12cc48389f110e5) (w 0x350c75c4eff8962 0x3bd26a1c3571156 0xdac77f8d4313e2 0x12c42758cd306ae)) (q (w 0xda455b49f18966 0x124c78688409a87 0x41928d4313e2 0x3fc09443258966) (w 0x1cd439184cf0916 0x1e047948afd0253 0x225c52684f70eea 0x1ed4444888d10ca))) (q (q (w 0x27c62498109112a 0x241c4398a551499 0x371275cc3850966 0x12cc2b989251bce) (w 0x21f26f3ceb9070a 0x13dc6f3887b1dde 0x12cc24989f11d72 0x22542bb888693e3)) (q (w 0x3ae625884b31bcf 0x228c77ac2b911dd 0x8343b84eff9bde 0x3c3656c80631e07) (w 0x13ec1c58f291ad5 0x228a1c5c61717ca 0x3bfc481838b1e1a 0x1c8c4b78b3b10ae))))) (q (q (q (q (w 0x1dd43c0877712c6 0x1f1c4648909149a 0x12cc249890711d2 0x1e7a1c5c38501c2) (w 0x2494451cdc51882 0x3ae41c2838b0ae6 0xe2e259814513e2 0x20e442184f71ddd)) (q (w 0xe2c4f8c82b1082 0x12cc2498001064a 0x20bc26c88c0864b 0x12c425983250717) (w 0x20ec76c8910864b 0x12cc258832509b3 0xe401d82f8864b 0x31064b98b0a949b))) (q (q (w 0x37c26f4c1a11bd1 0x29f478c4eb9863e 0x3b662b988e294fb 0x312a777c577120d) (w 0x13dc4e2c2b9138a 0x3bbc24981ab070a 0xc9453e8de71db2 0x379e00084b30962)) (q (w 0x2f54217828518e5 0x1d5c17d89370796 0x1dfc4b187350e46 0x181c2f687750f02) (w 0x13dc1c281ab17ca 0x20ac42088391066 0x379c41a88310f52 0xc94249800114fa)))) (q (q (q (w 0x12cc1c584b30962 0x12cc25884d90962 0xe2e10682f2864b 0x287426cc20d13e5) (w 0x2f56046807a94fb 0x2aa54eca9d078d 0x8946c740498092 0x37c18f8d129bcf)) (q (w 0xccc062800a9a27 0x1ab452685d3066a 0x7c40fd89630e1a 0x49c5a185c30e32) (w 0xe141638b41176e 0x267459d40c58c46 0x37c18f8c82933b 0x8d43cf8af09687))) (q (q (w 0x2dac1e54c83870a 0x5022e2c2b90b8a 0x16a429d4b6b831e 0x35a276ccbf516a6) (w 0x1e54440880b1c5a 0x22346ae87811a0e 0x22543da88851112 0x29542b14eef8c4e)) (q (w 0x158e0008eef070a 0x158c4108ef110bd 0x3bbc16383851682 0x8e456245638002) (w 0xf1c56d871b127e 0x3bbc1c285630356 0x153c41f45638002 0x87c20085470b82)))))) (q (q (q (q (q (w 0x26cc59984890ca2 0x35743ba89630e6a 0x20e41c284f7092e 0x42b1882b1082) (w 0x1dd409487808ac7 0x3a1c27b8d5d15fa 0x225c446892f1e52 0x22543da88851112)) (q (w 0x13dc64141298212 0x4a42b98925120e 0x20e424b89f08253 0x158c094892f9082) (w 0x29f460541298002 0x134c620456381ce 0x15cc44a49f18356 0x2956000882b0002))) (q (q (w 0x158e59d856310bd 0xbec07e82231679 0x14642bc862105fa 0x131c6a68a4914ce) (w 0x258c3ab8cd31366 0xe142b187190e42 0x276427b87d711a2 0x22ac4e488210356)) (q (w 0x21ec4e488211dce 0xe140948573120e 0xa4c59e456394aa 0xbec49b86510a36) (w 0x258c39a89b30eae 0x1dfc2f6861f0c42 0xe146ae8be50eea 0x20140d5849709ee)))) (q (q (q (w 0x210441c88291392 0x29542b188310f52 0x36dc26c45638252 0x272642f84d9999a) (w 0x20824ecc3851676 0x1e7c39189d9174e 0x241c43d83851b8a 0x24bc2b98895124a)) (q (w 0x4a600081290ac6 0x7bc0fe8a191121 0x158e78a86b91092 0x31e2497cba71011) (w 0x6ac2b14205840a 0x202a2b1c88d09ee 0x3c544248563040a 0x16ea2b1c88d09ee))) (q (q (w 0x190c6c28d750886 0x3394275820506ae 0x1cbc2c7875493b3 0x131c26584d10c86) (w 0x11a4424851906aa 0x1ed44c58b6700d2 0x34f41bf8889110a 0x1a615c893f0356)) (q (w 0x132e24280c91419 0x1c84358875700d1 0x6ac554871b0e3e 0xddc69e89d91016) (w 0x444684f70ac6 0x15ac42d4069864a 0x2d0442a8b7b0ac7 0x21545bd885a8eab))))) (q (q (q (q (w 0x110c102875490ab 0x339427583570c86 0x3b623aac2c7070a 0x7bc59c89ed1a8a) (w 0x13dc6b086b910ba 0x3c2c42b81ab0e32 0xb1c1c28b41100e 0xcec5b583408d73)) (q (w 0x190c2da881693b3 0xd544ec8e3d04aa 0x399c7498642902f 0x1ae41aa89d904aa) (w 0x31432646b98eaa 0x188c1c282350f3e 0x403486b9021a 0x3ae2034c129064a))) (q (q (w 0xa842a640c581ce 0x16241a0818f077a 0x157c2dd88791aea 0x190c5b286530886) (w 0x33942758357040a 0x19c024418f818a 0x1344635872f0d06 0x3ec07e8b3d0a32)) (q (w 0x18842e382b90442 0x194417d82fd0c3e 0x26cc3ab8a671492 0x1c7c39081ab12c6) (w 0x63c49788090e32 0x21ac43784f7070a 0x31443988650f62 0x211c5d88c788093)))) (q (q (q (w 0x3cb43cf8723174a 0x21ca033c10d1686 0x1c8c5d2418f9386 0x2d8c773879f100e) (w 0x3c0c175418f831e 0x39c18f8367143a 0x8343b4422190e6 0xc7c1b38a1d05d6)) (q (w 0x884773880901ce 0x43469e8067031e 0xc9400080690092 0x2ce464e40498252) (w 0x20dc4958b7b0e36 0x81432188270886 0x339441582c706ae 0x111403d406789d6))) (q (q (w 0x59401380ad06d6 0x3cc09b812d02ce 0x388460b83350332 0x1e7c391870b0e22) (w 0x19c086862316c6 0xe140708ce509d6 0x1462033c82b058e 0x2cb439784d108c6)) (q (w 0x25540ee80210d06 0x187c3108293158a 0x292432880fb01fa 0x26cc49f8757182e) (w 0x1c6438d872112c6 0x20140d58ba715b6 0x1ea4418883500ce 0x19e27b882b070a))))))) (q (q (q (q (q (q (w 0x4347738b431009 0x20e40338829018a 0x20ac1c28129064a 0x10aa024c0010092) (w 0x4c19d8e3f04aa 0x3852033c06306a6 0x1ee38d806992de 0x4a4056c3251c61)) (q (w 0x359c17840498092 0x3f612889d8818b 0x20bc094c5731181 0x18cc242418f8092) (w 0x3514110c3f113c6 0x157c45f860b1db2 0x15ac45e43bd905e 0x39ca1dec3bd08c7))) (q (q (w 0x1d5629c86b98b52 0x339a110c2210c15 0x20ba497c4f7092a 0x1d5423143bd877a) (w 0x419283bd0902 0x126024818f105e 0x63a1dec97712a9 0x56c024c049015a)) (q (w 0xb1c1c28b40815b 0x3b644f18d44831f 0x367448647558b62 0x63c42c83850eaa) (w 0x223c41d88bb04e6 0x20ec000855f121e 0x1c745da418f8092 0x1cc43aac98b129a)))) (q (q (q (w 0x15ec21a84bf0e5e 0x1e7c5368b0b0c9a 0x185c64182350f26 0x232c475818f1226) (w 0x444783850f96 0x63e02488bb1076 0xc94056831f0c21 0x126024818f10ea)) (q (w 0xb62056c5a11ba1 0x19420c7cb2103e6 0xbba192c45308a2 0x7cc33f4a199de6) (w 0x10cc131806c94ab 0x4f40a6814f01ae 0x1abc35486d10d42 0x14745f780a91b12))) (q (q (w 0x1a245838d88829f 0x157444342638d56 0x29e441044339126 0x29e61aa8cd28d53) (w 0x150c2044a7d898e 0x2c1e0cd82629553 0x26cc4c685451665 0x1516163838512c6)) (q (w 0x1512599cb930c99 0x178453645458c2e 0xf344c58f228bc3 0x256a5a0c7230e02) (w 0xf1c3d180a5050a 0xacc527495b878a 0x7cc33f86ab0366 0x3ec010895a8cff))))) (q (q (q (q (w 0x1c043d38937158a 0x1e044b187350e46 0x2b2c6ae89410eea 0x23f446a87df1216) (w 0x22ba07dc915058e 0x231407d83791d92 0x12449380011132 0x6ac565896081f7)) (q (w 0x29f44314b43922a 0x2b14499867f029e 0x35c38086d90eae 0x33c52787810efe) (w 0x242c5658d5d1282 0xe0c1c08379115e 0x3ec41281ab1686 0x23f446a87df124e))) (q (q (w 0x226446282c7122a 0x218a06bc0010092 0xfc472740fb840a 0x19fe2598ce5108a) (w 0x3242ba822111cd 0x19fc41281ab141a 0x12cc0fb856b123a 0x239a33fc8450572)) (q (w 0x29f62ba8a4f93c6 0x24fc4bd891d0b62 0x20940d583cd0e36 0xae433f886301f6) (w 0x35c4228899118a 0x35e0008049122a 0x27b207dc0e30ec5 0x239c642867f9336)))) (q (q (q (w 0x21fc3f088450aee 0x270c024892701ae 0x35e02480d710fe 0x1c92155c2ab1799) (w 0x1aac30c861b0b3e 0x308c1c0862d0c62 0x1ddc391823512de 0x1f7c3038f290f02)) (q (w 0x245456588fd11aa 0x26342be862a8fc3 0x308c1c08bcd0c32 0x1ddc391823512de) (w 0x181c79487750f02 0x2b2c26484cf058e 0x256a2bec7e1122a 0x1f8601087a70182))) (q (q (w 0x308c3a58ddf1991 0x24a42be884492b7 0x2314000889901ae 0xaa44ad457d8092) (w 0x218c2d38cc91687 0x186430d88af1bde 0x25bc31686310c3a 0x1f7c3c087770e46)) (q (w 0x181a5b5c8fd11aa 0x2dae48a8b6b1596 0x33244228f290555 0x18c430d85a31763) (w 0x25bc61185950c5a 0x181c3c087770e46 0x2b2c47e88d50fbe 0x226448a8b6b123a)))))) (q (q (q (q (q (w 0x15f443f80e70002 0x12446280d71252 0x1d2c1578cc896d7 0x1ddc4b787810e46) (w 0x2f345588862979b 0x23f446a87df108a 0x2d0c4774ab181ce 0xd3c1b288af10c6)) (q (w 0x1ddc391896f1562 0x23f446a87df0f02 0x308c2ca8bb091df 0x23bc391896f123a) (w 0x2b2c30387810eee 0x134c26784c9104a 0x1f7c2be887f16d6 0x444c88fd11aa))) (q (q (w 0x245446280d71252 0x376466440018092 0xaae15b82aa8afb 0x37e5f980df0c5d) (w 0x449384b31c61 0x15f2000c04901ae 0x6c65f40d79846 0x16d4321457d8142)) (q (w 0x192468c86428c5f 0x11a4051851d098e 0x7dc08d83c28c93 0x32f436d43c3855e) (w 0x164c49f896f19aa 0x7ec62b8a8b0e36 0x143405548ef8572 0x1d2c2bd806f0c96)))) (q (q (q (w 0x25bc5858cd5099e 0x1c6c38f8a8b1366 0x2f2c15b804f0e32 0xb843528b6701aa) (w 0x1a9630b81b11982 0x190a558c74b1bbd 0x29144074acb8b5e 0x2dae18982ee9687)) (q (w 0x209c03180e90eb1 0xbc49d4bb1900a 0x2dac1898b551a4e 0x13b62768aca9277) (w 0x4341a8893b0675 0xe141bf888f1277 0x268c5334acb86ee 0xa141448ce89347))) (q (q (w 0x2f3601c8d708513 0x25a24dbc34d136d 0xd9417682ef005e 0x2f963ab8b9e92d3) (w 0x363a5f7c20b0a75 0x2fce4b189b31666 0x1d62605c1ad0d55 0x3106413820d040e)) (q (w 0x286263cc3511e3d 0x27ca508c3671422 0x4d250cc20d040e 0x70410c8c85804a) (w 0x2d2264ec22f045a 0x34c45b54b498572 0x207442d834f00c6 0x201c1a78712997b))))) (q (q (q (q (w 0xbb2389ccbd136e 0x5cc3f04cbd9882 0x339e12782c48fc3 0x3022674c56b1199) (w 0x17545364d318b3e 0x1c6c4d9896f0c9a 0xae430b83c50e32 0x5dc15e81b69a9b)) (q (w 0x2bc41e283c70b8e 0x1e4c4d987230c9a 0x22226b0c6170f0e 0x2ec456c4d719906) (w 0x78c1134bb1904e 0x80c65f41e38666 0x2ee60ce8bb89b0b 0x2b626cec177036d))) (q (q (w 0x31045d84dd9841a 0xbe416882269763 0x1a244b186e11586 0x282414482b30f0e) (w 0x3e41c286171b92 0xa2618c860e844f 0x2912168c4511ae1 0x157c3fe44e589ca)) (q (w 0x36642c4888a9ae3 0xddc69e833b0c7a 0x13842da86409bbf 0x185618986148c83) (w 0xd547148641080d 0x38562d488368c83 0x38c64908dd11125 0xf1c15e82ad160d)))) (q (q (q (w 0x2c1e3918701078a 0x2c8465f8bb91855 0x302e0ce8c0a9857 0x32026b0cb071ac1) (w 0x89e2d28227033a 0x21c271ec3691475 0x20e2438c5b30b56 0x2a3c68d4e738abe)) (q (w 0x17741e24e87856a 0x1e4c4d987230c9a 0x6b44dd45dd8f0e 0x6b415e83ca9d73) (w 0x30ae1658c2a9dcf 0xf1c4aa87e11589 0x258c3918701182e 0xbf23f0c7750f02))) (q (q (w 0x68c4b042d385a6 0x52c00f8b2092c3 0x1c0436c8d8905b6 0x3bbe0d383cc982f) (w 0x305c1aa81370679 0xae415a8831104e 0x3472778c723079a 0xb3416d41418282)) (q (w 0x3bfe5b286429a3b 0x1ffc781c5730fc9 0xa6e14d8e009e17 0x1e8a016c4450059) (w 0x4043d344458202 0x1e9e01e8b4a8f47 0x8825a5c4470d15 0xd5c7594221895e)))))))) (q (q (q (q (q (q (q (w 0x250608089409c03 0x35624e8c10113a1 0xfa42964d5980c6 0x33e08080ce8a5b) (w 0x8d22a2c5fb0a89 0x17ec64b42358202 0x2b6e0808ada992f 0x100a565cacb1229)) (q (w 0x4044b044038bfe 0x17e62fc8c8a8bff 0x53a1d7cb9f075d 0x82476a414f850e) (w 0x322e2508e0a92c3 0x320a4cac1011329 0xaa45584c838bfa 0xf140528d9c9563))) (q (q (w 0x1c3c0b84d9d878e 0x367431182c90c9e 0x20d43d4882d036e 0xf1c5da82bd055a) (w 0xd54403470f878a 0x78c6c74e0b86ae 0x1b845c782cf0c46 0x26cc52683251e02)) (q (w 0xbf20f1c9630e1a 0x5cc5cc86e18bda 0x32446d64b8f836e 0xddc1bf893a9733) (w 0x26cc6078ac29277 0xf32607c5fd12c6 0x2ef60d189a9177a 0x2e961678ab51749)))) (q (q (q (w 0x3ace071821305e1 0x183276acb8d1d69 0x19141df8ed50cee 0x10d45f84ed58c4e) (w 0x3b5676a87fe97e3 0x2d62786c5b90b19 0x3c4e76a8b290972 0xbc278acd271369)) (q (w 0x3c4c78a80e71dd6 0x3c5c3074f139daa 0x12433b85fb16fa 0x189c32283bf1e26) (w 0x2df40244ed59daa 0x185625586149e27 0x12bc78ac55d0fe5 0x345c6884f1796b2))) (q (q (w 0x3a0c69582ef06d2 0xae430a87f90fee 0x1ffc4008f170ffa 0x34464e186159daa) (w 0x3c4a68bceeb1e6d 0xeea789c645095a 0x327475b819300e2 0x13742428eeb0062)) (q (w 0x247c7898b7d0002 0x28441788df11a2e 0x34443ec892501ce 0x19141df8ed50c2a) (w 0x21044e187e500e3 0x228c3fb407180e2 0x1fac1c28cad0ff2 0x6ac6a187e28327))))) (q (q (q (q (w 0x1fdc3f984f7138a 0x124c25584af0ff2 0x64c40087eb070a 0x1c43ff87e50c22) (w 0xeee2b488868327 0x12230ac2af1b91 0x19141df8c7115ce 0x20aa038c19300e2)) (q (w 0x3bac59448a3870a 0x1c407382f11082 0x3aec6a640718326 0x1f943f583850c8a) (w 0x1f920c9c313063e 0x1532508c31f0ad6 0x32762c38b7d83ce 0x284618f8a110ff5))) (q (q (w 0x3512656c4810a79 0x3b64688c0450cfe 0x1f9418986451ae2 0x284418f81931002) (w 0x246433f8b468327 0x1ffc4ef87d90ad6 0x1fea038c0710326 0x61c08241938ad6)) (q (w 0x345e07587729423 0x33da6a1cb110855 0x39ac3f14cf79c76 0x1e8426384df0c5a) (w 0x353630b87f50fe2 0x64c2ba8db10fe5 0x189c7194d4d9a9a 0x353675e87e91a9a)))) (q (q (q (w 0x10aa6b8cea10c75 0xd5c6e4cb7b09da 0xfc40f784ca9be3 0xae42ba87f313da) (w 0x2edc6f887ec8997 0x27b465282209d43 0x1c6c49f85750fe6 0x132c0d587e31d42)) (q (w 0x8860c98c470ff2 0x16a4265c9e31d69 0x64c11084e70856 0x8861c28db88327) (w 0x3af46a681931001 0x38dc53641938fd2 0x329637b8787158a 0x64e03881930fc9))) (q (q (w 0x353625c83050001 0xc126dcc9ef1315 0x15ac4144ea18c8a 0x36ba75ec8771d77) (w 0x39ac4054ed58a86 0x185c26384df0c5a 0x1ed4442810105a2 0x3b2e0728eca9cd7)) (q (w 0x35820e0c1c1012e 0x29b43c98bdf1146 0x20d43d488310f9a 0xefc000850b0ad6) (w 0x64c75e81010c8a 0x7043b248a380e2 0xc1c081822d045e 0x7063e883770612)))))) (q (q (q (q (q (w 0x3586397898b0e61 0x29b458584fd0b3e 0x26cc49f896f15e2 0x2ed42e187190e36) (w 0xc6448181c1132a 0x19141df80010a16 0x23b446687cf0202 0x13f449f8d608383)) (q (w 0x1c6c2bd859f1616 0x37444ca87931206 0x35bc641823514ea 0x142c15c81c11122) (w 0x40432283bf0002 0x245c47688cd0f9e 0x3534451883d1daa 0x64c75e8645077e))) (q (q (w 0xadc5ed41c180e2 0x27bc56248a3855e 0x209c59c89959256 0x284c203894e97b7) (w 0xa52509c66d150e 0x78c2788a879366 0x2dc440285250dee 0x324070812512aa)) (q (w 0x190445586231426 0x13741c28a0f17b6 0x15ac421882b0cda 0xefc0008d4d17be) (w 0x3af40e081010c8a 0x36b2092c0710326 0x246c33681e39872 0x19141df80010382)))) (q (q (q (w 0x1c40c98ebd0202 0x496092883d024a 0x37420e0c55f1051 0x1c644d9864d0baa) (w 0x175630b838514ea 0x19b46e3886510fa 0x4638860b0632 0xefc3228d4d1d42)) (q (w 0xff40318012941f 0x14fc41388050e1e 0x7bc13281490b1e 0x29d41e38a6d1616) (w 0x1c643c38ac512aa 0xe1441c85450dee 0x157c3d58bdf1056 0x19141df80010a16))) (q (q (w 0x64c0928a0f0202 0x331444b414980e2 0x64c0a4884317be 0x9963808c4c8293) (w 0x253c2d785a91115 0x19b45c44545998a 0x15142ae88328e1f 0x524336896d0e1e)) (q (w 0x40432283bf0002 0x1c40c98125141e 0x23842ba883e8293 0x418c8c708a8b) (w 0x283c0808645077e 0xae42ea888c9117 0x262c26b4a138202 0x1e4c49f87470c5a))))) (q (q (q (q (w 0x13f438d872f0d0e 0x29d42c9859f046a 0x224c71883851906 0x185c15c87d3119e) (w 0x14ea168c10105a2 0x152c5fa84fd8b0e 0x3514168874796a6 0xefc000850b1426)) (q (w 0x1d1a168c1010c8a 0x191416889211a8a 0x29d44b88b0a85a3 0xae46d884c71cd6) (w 0x32408d8a748e8f 0x2df410a4a13890a 0x10742d58587004a 0x284c26d852111f6))) (q (q (w 0x182c4f6853903de 0xfc43a38921112e 0x46a682b905a2 0xefc50781010c8a) (w 0x1d1e52c8a6c85a3 0x46a68c4705a1 0xefc50781010c8a 0x26cc599844485a3)) (q (w 0x210c30b8ca512c6 0x20fc1c2860b0cda 0x52444582d11056 0x353450781010002) (w 0xefc32280710326 0x27c11f4125824a 0x526031885e813f 0x11140528285171d)))) (q (q (q (w 0x1c143cc8a75078e 0x21020c9c1010e36 0x238c09282d18aea 0x15ac420488b824a) (w 0x15ec3aa872e91f7 0x18b4658864d086a 0x1e543c9879f14da 0x12123aac6170202)) (q (w 0xadc7774a0f81ca 0x2bc40bb83c69427 0x2f745098461139e 0x1654634894d0e3a) (w 0x2a3418641778202 0x27cc509c1e703d2 0x121445580e50a7e 0x1d541f8837706fe))) (q (q (w 0x10d426381771232 0x29b43168cb10b1e 0x5143ca87930f3e 0x12b447a87d711a2) (w 0x40432283bf0002 0x249430b887b0ffe 0x1c409288411116 0x27cc4fd814882ef)) (q (w 0x2b241f883f31232 0x208415280e11156 0x23d43eb884102ee 0xefc3ff80010a16) (w 0x21ec49281010c8a 0x5264458071024a 0x32c426a829317a5 0xf1c53681a70336))))))) (q (q (q (q (q (q (w 0x1e340c984450c9a 0x24fc4b189b30e3a 0x2b1453586f7129a 0x52444a8385058e) (w 0x1f5c46889250c2e 0x1ffc000850b11ea 0x21ec0808645077e 0x283a0a4c071024a)) (q (w 0xb44471417787fa 0x69e0728e7c8327 0x494149c8fb1231 0xddc509836c854b) (w 0x26846ee86430a7e 0x2584242885f0192 0x27cc15283f119ca 0x12b4420888b034e))) (q (q (w 0xefc000814909ba 0x1c443d81010c8a 0x238a0d3c1250ffe 0x88443d42a59cf2) (w 0x69c44a8071024a 0x24620d3c1251082 0x222c0d382219b7e 0x3b4a0a4c1250292)) (q (w 0x21ec53281f707e2 0x5240f7812500e2 0x1c609288411116 0x24020a4c5a517cd) (w 0x2ada0d3c4a1093a 0x21d440d8bc70626 0x166c6e789a885a3 0x232445688ca8eab)))) (q (q (q (w 0x25861a78ab69117 0x16fe1c280f90b7d 0x27ee439886510ea 0x2014507cc411999) (w 0x1f344138c810346 0x1ea441c882b044e 0x19145738829106a 0x20ac27b8dfa844f)) (q (w 0x1914573883b1072 0x2a362558b589427 0x68c069811b078d 0x1e4c65884608237) (w 0xade6d08795056e 0x1e565d18b5d1e11 0x1b1c590871d17c5 0x2d7627b8c8a9667))) (q (q (w 0x1b725c7c10107a1 0x29b42ca8cb1059a 0x1c6c49f896f05b6 0x8040d180d3078e) (w 0x2f925e3c1f50406 0x2e5c475879d0362 0x1ab437b4bd38c2e 0x1a243808cc097b7)) (q (w 0x2f8e50482b30f26 0x45c5e580cd1799 0x2534364871d1a06 0x12840d880530dfe) (w 0xdfc03388aa979b 0x3ac0b64be586ee 0x68c0698a9c97cf 0x31a638c83c6953b))))) (q (q (q (q (w 0x2b4408c81fb1665 0x2cce0d180d31576 0x330436d80cd1505 0x1c045e58b6718e3) (w 0xc4c3894c818e46 0x2d5467783968e27 0x21d440d8313069e 0x320e2ba886c872f)) (q (w 0x31a2546ca8d1b55 0x15d44434c698346 0x37ba652ce87070a 0x1752656c20f195a) (w 0x329442485d58bfa 0x2b2652ccad0572 0x3294413882b056a 0xc8c30840ad995a))) (q (q (w 0x4241df80ad194b 0x395c0388a8d0956 0x15d42ea8886815b 0x17f45f94cad8572) (w 0x83c666880497e7 0xad439188271556 0xdfc5a68b4f0f3e 0x20146c08826969b)) (q (w 0x1c6453a8aab056a 0x20ac5a6883f17e6 0x32941bf8617195a 0xefc05688ab151a) (w 0x12ac72b80710212 0x2a3607c8bba815b 0x2d362ae855f1065 0x351467b45458a8a)))) (q (q (q (w 0x32945a7c6450a8a 0x1c408480ad05aa 0x2b62558e57077e 0x5f426280cd17e1) (w 0x2bc44ba8a6d140e 0x26cc49f896f066a 0x185c38c871b0e1a 0x1316164837f0202)) (q (w 0x2dc60d180d316e1 0x25bc46e8cf91025 0xf3456a871b00a6 0x2fc61578bbb96be) (w 0x2b5c4db80f310b2 0x32b643a883b0626 0x1e4c0298e7f15ad 0x33e441c88db10e6))) (q (q (w 0x13dc2014ce5915a 0x1cd4436887310f2 0xf34079871915ae 0x32b2201cb5f1776) (w 0x2eee5af837719ca 0x201438982af0805 0x14cc5dd83971012 0x2582201c3770926)) (q (w 0x159443c47138626 0x100c389886d1052 0x26dc06c8bfc8807 0x237443a80530626) (w 0x15ec2e5845e81b3 0x18c428e890511b6 0x2bc42698d051b8a 0x191472589b30c9a)))))) (q (q (q (q (q (w 0x36441d445f8c2e 0x1b8c3ab8ba308be 0x1c74390896f0d8e 0x3661e387190e36) (w 0xe5c22fc3d11031 0x392c2498b5f01b2 0x21ca06cc4030c8a 0x1c4c1cb857b87a2)) (q (w 0x392c20180d9028a 0x275c65140d98c8a 0x100e30b84f71806 0x215c2e5c0f317e1) (w 0x21cc18989b715ae 0x51465684031072 0x2b5c2e588068807 0x20244028313136e))) (q (q (w 0x543d945cb8926 0x119c5b386bb01b6 0x340c08b851b0182 0x1e7c3ce86970eae) (w 0x21cc02984f71806 0x1ec4437886d1052 0xe5c0d885cb0e26 0x124c30b83770806)) (q (w 0x19345298e3481b7 0x1c6438d89b312de 0x185c32281a3078e 0x191476e845e8807) (w 0x1c4c182857a88bf 0x36c201839708be 0x364766854b0b82 0x2cca06ccd450c8a)))) (q (q (q (w 0x1f2c46e883b00a6 0x20e447b879281b7 0x222c06d88ad19f2 0x36e0808bd3028a) (w 0xe5e46e8565121d 0x1f1c5e688ef0d49 0xbd430b88db1192 0x117e1c383890202)) (q (w 0x2e12233c9ef0d49 0x231c4708c810f3e 0x117c27b879516ba 0x2f4c30b83970362) (w 0x33dc6d9810101b6 0x36e2498d450c8a 0x117e30b8b49121d 0x193463885c919a9))) (q (q (w 0x1c6c4d9893f12de 0x241446487c70e32 0x185c22f8b8f12f2 0x20e222fc10117a6) (w 0x2ee22bdc83b171e 0xf1c3e588cb18e2 0x1c8c380897917ba 0x152c2e0864d0f3e)) (q (w 0x2f4c06d857b08be 0x124c30b80d90202 0x2fd44e540d99a8a 0x221c2b2889301b7) (w 0x117e6a283851056 0xe5c1e88e731209 0x36422f864515ce 0x124c084845f0bf2))))) (q (q (q (q (w 0x3666a280d901b6 0x236a1e8cf05121d 0x329c27b89050aca 0xdfc3228e4b07a2) (w 0x38d44ce82d087a3 0x228a168c37f0c8a 0x2ff41218247048a 0x25a40298a6910ae)) (q (w 0x236c18985eb09f6 0x19343288ef91746 0x1b8c5b183251e5a 0x1c7438689b30d8e) (w 0xb440d889790e32 0x37fc5dc424386fe 0x25d44ab87cb1196 0x1c044bc8bdd078e))) (q (q (w 0x2f4c326879f0e46 0x10c20182430202 0xf442a585510b82 0x90e1bf8d450c2e) (w 0x31618980ed0189 0x15ec64b8829100a 0x90c419883b1072 0x2f3c482424386fe)) (q (w 0x1c6427b8963111a 0xdfc1cb8979194e 0x3262122c64515ce 0x170429d864d0b1e) (w 0x284c122854b17ea 0x22ac1bf824315ce 0x19142498d4501b2 0x2b430b8e5700e2)))) (q (q (q (w 0x69c24c88da81b3 0x13120d3c1a711ba 0x40430b87190d5a 0x38ca121cb710592) (w 0x369c056c0ad01b2 0x2082056c0ad1086 0x24fc63840d989b2 0xf346608bb8848b)) (q (w 0x1e4c5f187230e02 0xe1c1c48a090402 0x46e5e3811a848f 0x27fa056c0ad0325) (w 0x16642134193839a 0xf4626482d18b4e 0x13dc15c8b5118ad 0x12743368acb0362))) (q (q (w 0x20ac443888d1bbe 0xe14322893b06a2 0x240c2b788388807 0x20a42b7887688bf) (w 0x35d460d830c898b 0x288c321833b1a02 0x370226cc4eb06ae 0x15bc40e44fb9892)) (q (w 0x14da2bdc0531576 0x3d429684110b2e 0x10bc28d8ced075e 0x1b243ab87610226) (w 0xacc02686ff0dfa 0x34c6d08abb05c2 0x20f441a8831100a 0x1e542628aff0af6))))))))) (q (q (q (q (q (q (q (q (w 0xe2427d81b109ee 0x117c24e84d9070e 0x9842018645060a 0x204a026c10906ee) (w 0xabc58484d91b42 0x424026883310da 0x136130840306ee 0xe1402683bb1121)) (q (w 0x24041aa8c30809b 0x23b459943af90ae 0x2aec0fe87cf119a 0x117e40b88068823) (w 0x1902208c0530821 0x13ee41d88270cda 0x117a26cce0109b1 0xebc24e84fb0822))) (q (q (w 0x20e42088818875f 0x1c0422d82628823 0x2014625875b0e46 0x322c41e88351062) (w 0x6c420884f70f2a 0x22321d7c3af0942 0x1364447882b16ba 0x13141d783571476)) (q (w 0xebe32283050212 0x136440982b91b41 0x21b446f888703fa 0x100c02683af1066) (w 0xe241c283770212 0x8046d0404d870e 0x34c5b443af856a 0x1365a7804c8807)))) (q (q (q (w 0x223a208cc490159 0x221c446841116ba 0x22ac1c2804d1056 0x13603880ad06fe) (w 0x349c5b081e71a49 0x10461898b5516d6 0x33140d88b171389 0xe5e0d38db3072e)) (q (w 0xf0a22fc4f71c09 0x174a1e1c1a301a6 0x2aac07c871912c6 0x131641c88051056) (w 0xbca27dc565103d 0x2d8a29bc0ed06d2 0x21ca2bdc1b115c6 0x255a2cbc9030d7a))) (q (q (w 0xe5c219459983fa 0x42432284111db2 0x221a1cbcc311a8a 0x13dc20882b91c0a) (w 0x30c41cb88db11ba 0x21421cbc10906a2 0x15d443688130786 0xf0e33684e511e6)) (q (w 0x4ca208c4eb1be1 0x1c642a581339366 0xae42e2899f11c2 0x236c46e84f70362) (w 0x35141cb83c30aea 0x152c0998750872f 0x20cc6a28db31896 0x6c441c883b09ee))))) (q (q (q (q (w 0x20e424e8c491076 0xe5e1cb81339066 0x216444782af1bad 0x23721e1c9011036) (w 0x10ce2ba88db13ba 0x10ca272c4830c75 0xe5c45581331892 0x13405680711cae)) (q (w 0x2b0c4d18c0c809b 0xe1407c80ad8e12 0x21040268b468267 0xdfc2bd404d809a) (w 0xd3c1a68806872f 0x246c2b588428867 0x1c6c4b78d1b0af7 0x172615a83cd0b8b))) (q (q (w 0x31e442d8755104d 0xd3403881a30b92 0x37445ac880a8b93 0x207441185a5056a) (w 0x12d41a785c90866 0x17141e24433809a 0x10cc455837f056a 0x22446eb89028b8b)) (q (w 0x1b2c41e82b916b2 0x1c4555871b12de 0xd9441345c98c46 0xd9440e45cb900a) (w 0x1c6c4b786cb10b6 0x17242e582b9078a 0x13425a862306fe 0xae46eb89088b93)))) (q (q (q (w 0x208c5ac8843112e 0x12d42e4886106ca 0x10cc4558071009a 0xb8c5c644338b8a) (w 0x10ce026843313da 0xddc05c8b4910f1 0x27b40f481e70686 0x278c07581590f66)) (q (w 0x14e22e2c3f11592 0x17261f889ed04ea 0x1342f5c3bf06ea 0xdbc13a89ec8bf3) (w 0x20a42fc85c513c6 0x3af443e8617077e 0x2412219c04d0866 0x10ca2e2c81f1bae))) (q (q (w 0x2ed2219c04d0e1e 0x1cba2fcc7231902 0x26a4658871b048a 0x168c15b4245996a) (w 0x9141a9881c856f 0x29b468d859f10b6 0x1f3c47685f90f26 0x98a2d1cce90ad6)) (q (w 0xf3463d8389057a 0x1c0439181a30236 0x46e30b86cb0f26 0x209c320c2471d0d) (w 0x20f408d880506a6 0x168c41a87a91062 0x2edc47682428b47 0x177436542438ad6)))))) (q (q (q (q (q (w 0xdfc121883d0bbb 0x40430b85a31156 0x90e219857b00e2 0xade5368595056d) (w 0xdd43c982651591 0xefc1308d1b03ee 0x19c427426585aa 0x1e922bdc7bf1022)) (q (w 0x320401a87ad00ce 0x26a41bb88ab0af6 0x1341328bb5176e 0x330201ac72300e2) (w 0xad41e68bb91952 0x305c366815084cb 0x30ac5b386ab003e 0xb8416d82bd059a))) (q (q (w 0x20140d180d3079a 0xe1c132882706a6 0x1b6438087230712 0x2e5c01a88310f52) (w 0x40430b87871366 0x90c1f887470f26 0x13425a843300e2 0x17244134151865e)) (q (w 0x54445542659d0e 0x2e5c01a826506fe 0x1d1c3c387931366 0x10cc08084b50c2e) (w 0xd6026824307e2 0xd0c00981e913d9 0xfc456480eb02b2 0x13416a85ea82a3)))) (q (q (q (w 0x37741bb815084cb 0x3243ee835310c2 0xdba0a8c3f11592 0x278c4f6815104ea) (w 0xefc01a884304ca 0x134121843305aa 0x5464b786ca806b 0x185c5cb88ed0f32)) (q (w 0x185c08085dc8487 0x20742aa881e84cb 0x10ce59c82b91b42 0x13425a8c470069) (w 0x19dc61c804c806b 0x15ee3228035077e 0x2c522d1c9ef1e1d 0x20522e4ccf901a6))) (q (q (w 0x27e22eec85306a6 0x17b45b7409d813a 0x1c6438d893f05b2 0x98a2f5c4f71e1e) (w 0x1c0436c83cd013a 0x33e46c687930e36 0x13204ec0d309a6 0xd5c40d46a59926)) (q (w 0x9cc0938da11156 0x20ec486887503fa 0x1af62bd803500e2 0x3af2366c56b10ed) (w 0x100c40c46e38d4a 0xd5c219470990ae 0xe5c2cb443386aa 0x1c421985979156))))) (q (q (q (q (w 0x36842f58e0a8867 0x2ce438484990572 0x165c0d8835506ae 0x2012219c0710866) (w 0xd541ab8827075e 0x20e441e83971156 0x1a9435e86e30866 0x20ea1d7c57b00e2)) (q (w 0x2fcc48243c38786 0x215c4468719174a 0xf0c1cb8979098a 0xda44558d3d0c46) (w 0xd4038835106ce 0x100c40543c38af6 0xd5c38485bf1092 0x1662201c1b106aa))) (q (q (w 0xe5c38d8903127e 0x6c420188ab1c42 0x16fc415440380e2 0x27ec35e84031072) (w 0xd403883af0786 0x18d44f140358af6 0x12bc01a860b075f 0x52a01ac57b009a)) (q (w 0xc4c5c6413d827a 0x2754077805e8787 0x106420a803f016e 0x12bc2048daf07e2) (w 0x1c4084804d006a 0x10ce2b588908807 0x258c6078b9305f1 0x240c262c71901f2)))) (q (q (q (w 0x10cc1c28cc714ea 0x10ce58f82b900e2 0x10cc42182271079 0x1c402683c305aa) (w 0x19fa113c4030a86 0x27b45fa8433808a 0x1341e18403044e 0xf0e33b8c38844f)) (q (w 0x13432283bf044e 0x17c2908022844f 0x8e20c8415016e 0x10246d783f11712) (w 0x13425a80710212 0x12fc5f28af08807 0x216c1228731103a 0x32d45858d1b0b3e))) (q (q (w 0x17e43c9879f14da 0x15ac12187cf0fa2 0x90e285807119d2 0x1c41238be5104d) (w 0x1eac41887a9106a 0x33040fa8d84848f 0x3b9c27f85c71772 0x91c578864d078e)) (q (w 0x20144d987230e02 0x29b408d87870f26 0x20c441c87cd107a 0x3af412188350f52) (w 0x12d43228227060a 0x90e30b804d00e2 0x7a413783ad04b9 0x35d419e833b1a02))))))) (q (q (q (q (q (q (w 0xddc1bf88ab048f 0x1344f680710212 0x1214017874084df 0x17042638bd90a96) (w 0x26cc4b7864d0c62 0x27b430b87190e36 0xeb61f885390b1e 0x201438084df1955)) (q (w 0x68c3a387930572 0xeb41e283c71b8e 0x90c1f8853904de 0x89c18280350806) (w 0x13403884b50c8a 0x2b2449f8c4c8487 0x36841e288230e36 0x27b429c81ef04de))) (q (q (w 0xfc45c480230812 0x12d401a856b1236 0x42415c822710fa 0x90c421804d00e2) (w 0x8c1918b8c8047 0x89c0268109077e 0x2974082402380e2 0xefc1e141eb83d6)) (q (w 0x8e011804d0c8a 0x2dc02f802513d9 0x89e1f88419082a 0x2174121c0630ed5) (w 0x8c01a8c3084df 0x100e2578226875b 0x42402684091b5e 0x13dc099441580e2)))) (q (q (q (w 0x20ec41c882b0932 0x1532099c64515ce 0x153220cc6430ca6 0xa6c20c8d8b0b16) (w 0xddc1c28d3d0676 0x106601180350c8a 0x190c3c28c9d0855 0x5b4242802b07da)) (q (w 0x2d7c27580ed0a6e 0x223c26283cb0332 0x1064011890104e6 0x12bc5ac83ad082a) (w 0xf2e038804d006a 0x10142e186211829 0x32843288a49085e 0x1cd44d98757098b))) (q (q (w 0xae44cf87190e42 0x2224442849909ee 0x6c4026840b111a 0x117c74c44ff80e2) (w 0xf2c27f8ea30572 0x4cc20a85430832 0xeb4011807116b2 0x2432099c04d095e)) (q (w 0x36840f781fd13da 0xf2e13988751036 0x20640fe80d31419 0x2eaa20cc8731206) (w 0x2cd40f8871d0d8e 0x20740698da11352 0x15ac46688ed10ee 0xe1c15c84190932))))) (q (q (q (q (w 0x22ac26c83cb16be 0x8c084837706fe 0x1c402683ad0266 0x27b412385388833) (w 0x22ac20c824787e2 0x1c4084837706fe 0x10660268415006a 0x190c38b83030a99)) (q (w 0x13ac09388ab09b2 0x21d41e5890d03fa 0x4cc01a80710212 0x11d461c83ad0046) (w 0x1312093c04d082a 0x2334481849909ee 0x26cc3ab83250ad6 0x267c38c87210e6a))) (q (q (w 0x150c026840b0572 0x49c0d88419082a 0x377442a412780e2 0x16c424280c91dfe) (w 0xfc429c86330b5e 0xd420c81270a66 0x30e40118133095e 0x192408c4127809a)) (q (w 0x1b1c358875704c6 0x1c7438f8721127e 0xe240d88c570e36 0x1222192c0d3070e) (w 0x2d9c3d38ef10e7e 0x20140698325057a 0xe241c388ab09b2 0x102c084837706fe)))) (q (q (q (w 0x20d43228305006a 0x10542a188310f52 0x12640d88023009a 0x20ec41c84f700e2) (w 0x4cc0938829075a 0x287c3cf8a66860b 0x2e2192c0d3160e 0x11d426c86430606)) (q (w 0xe5c45543cb89d6 0x91c41e441980e2 0x1c40848377060a 0x10640268415006a) (w 0x49c1d6883b1072 0xc941e58804848f 0x1ea441a80350212 0x13420a88291062))) (q (q (w 0x106427b80710046 0x49c1d6883b1072 0x385201ac2470266 0x20f41f885390b5e) (w 0x8c0268127006a 0x4241df8133194a 0x8e02684af00e2 0x18fa01ac4f70159)) (q (w 0x126401a40ad9cce 0x6c404e403581f2 0x22aa04ec3870712 0x8c1bb837f1afe) (w 0x137c1a7816c824f 0x6640d1882101da 0xabc0fc83cd00ca 0x1c41bf88ab1082)))))) (q (q (q (q (q (w 0x28243c987230c2e 0x2102099c023124a 0x8c49281330c2a 0x349450c8ad88267) (w 0x22ac1a68b190fb2 0x91e011837706fe 0x91c15c8a8f1935 0x8c492813310be)) (q (w 0x4ce01189191082 0x29946408793056d 0x23d43eb88d100e2 0x91e011887b1232) (w 0x1f5c47a811b1041 0x91c011807111a2 0xdfc4558e8f1042 0x217c02684a906ee))) (q (q (w 0x2494099887b0c82 0x23443eb88f51232 0x21ec132802300e2 0x8c48c89250266) (w 0x8c68d89248237 0x91e77589ec8267 0x996011811b009a 0x4cc3c98c811081)) (q (w 0x23d43eb88d100e2 0x10d412241338046 0x32043c98a6d1616 0x23d43eb88d100e2) (w 0x217c5f28821124a 0x13425487d90266 0x4ce01188410046 0x4cc0118e871249)))) (q (q (q (w 0x84410489f28267 0xfc4099885f1da2 0x46e02680230236 0x8c08d826510f5) (w 0x1c40a488408237 0x46c48889250c2e 0x20844e481338046 0x24444928907115a)) (q (w 0x91601184930236 0x241c132c4991159 0x22ac7478821056f 0x46c488837706fe) (w 0x217c122892500e2 0x362122c0230266 0x46c488824513e2 0x8c099885f124a))) (q (q (w 0x2c840f78c2881b3 0x35ac5b380330f26 0x4fc0ec809900b6 0x27cc0b5816d002a) (w 0x49c6a483ed00f2 0x22ac263806306a6 0x26fc1c483871042 0x13dc5c788ad072e)) (q (w 0x4241df8493120e 0x24440d88617009a 0x21ec320885f0236 0x1f5c47a892501b2) (w 0x16e011807111a2 0x2744558e8f1041 0x46c488837706fe 0x36443d864110be))))) (q (q (q (q (w 0x23443eb88f5124a 0x16e02d802300e2 0x16c04ecb8f120d 0x249448c80d910f6) (w 0x1c4011811b1222 0x16e011804d048e 0x234478781f708cd 0x4040d888f50fae)) (q (w 0x244443d8265171e 0x1c401189250236 0x29b42eb8c0281b3 0x1d6c3c9879f0a36) (w 0x13dc5c788411902 0x1f5c4688493120e 0x24440d8861711ea 0x21ec49280710236))) (q (q (w 0xadc48841278046 0x8c038811b124a 0x8c06c89068267 0x2084747885f1082) (w 0xddc1bf88ab0266 0x27402d81270046 0x46c488805b10f6 0x16e011892500e2)) (q (w 0x26aa038c02311f5 0x1c448c409d8932 0x8c02d8dbf0046 0x1914669404d809a) (w 0x366100899480e3 0x1a0a08dc5670099 0x7fc1704127831e 0xb2462189748267)))) (q (q (q (w 0x2d9c5dc8cfa848b 0x2e5c30b88f884cb 0xc162d38630856f 0x273a192c58b1835) (w 0x35e21cbc8c90f8e 0x3a41c543ad81d2 0x25c2718eda81d3 0x95c12c842b127a)) (q (w 0x273c65b8bc884af 0xe2e740885e84b3 0x20f42fa85a51501 0x11c21e5c839104e) (w 0x23a41cb441581f2 0x186c30c8258872f 0x10660ba8cf084b3 0x1c6a22fc78d196d))) (q (q (w 0x64428344679b1a 0x26ea26ccb23098b 0x1742271c1ad057a 0x10aa27fc58b053e) (w 0x14de6cc863d0b0e 0x165e330857b8cb6 0x18ea2ccc5af0a71 0x18aa2dfc4e10b6a)) (q (w 0x1a4459d45c792e6 0x25bc61f8ac28ba3 0xf1438c871b12c6 0x9122ebc2b50b42) (w 0x180c54642458c3a 0x179c2e08c608bd7 0xb1c16488808bf3 0xd5c1d8857a8c2b)))))))) (q (q (q (q (q (q (w 0xbf42f686ca8af7 0x1c6438d896312de 0x192607c89d08c83 0x194e0b580af02cd) (w 0x14fa348c6571e19 0x25943d146a59b6a 0x10544aa46bd878e 0x175e2eb8872882b)) (q (w 0x2104371c7031075 0x1c3e3338c3c8e13 0x32fa06cc0d91205 0x21ca38bcac503fe) (w 0x7cc38b40d981b2 0x77c1254717958a 0x96421b826b04da 0x1d2c2d086310c56))) (q (q (w 0x1ca44bb871684b3 0x1d561c183810566 0xb444a884cf1811 0x1a0c4a48cd50c36) (w 0x1d2c0f981ff019a 0x24fc4b78ac512aa 0x1d860d88c570e36 0x4fc3cacaf51d85)) (q (w 0xcec19e898703d2 0xddc1bc88ab069e 0x1ec66b38dea8f3f 0x18ac2f68ac31071) (w 0x1ec63d8883d0b4a 0x25bc3d88e191155 0xf1c38c871b12c6 0x210c285879f0362)))) (q (q (q (w 0x1d543b0479f904e 0x48609081388eab 0x232443987c70ea9 0x143458d475591d2) (w 0x1cd4358848b09e2 0x1c6438f85a1056a 0x180c1bb81390242 0x14363aa849901f2)) (q (w 0x23a446482b50ec1 0x258c52685d71b7a 0x14340d883c70e32 0x175e07c86bc8a1b) (w 0x1c243cf850d1085 0x315c22d87288a1b 0x143628688268e13 0x255456280d511b1))) (q (q (w 0x116c38487930e02 0x2542394c3830702 0x1d560fa861b099e 0x1d8616d80cd024d) (w 0x17b430c879f8e5e 0x2cd449f84cf0992 0x1ec638d8c091516 0x18c42f684cf0f3d)) (q (w 0x186c3cfc74b0c56 0x1436286882a8f67 0x35c23dfc2011589 0x198462247d18cc2) (w 0x6c45668872902f 0x1984707881710ea 0x21566228900902f 0x24fc3df8c451219))))) (q (q (q (q (w 0x198442a8dbd0e0a 0x6c456680d88f7f 0x1f4440b83790f7e 0x383c2758a471156) (w 0x36628688410cc2 0x1c7c23286b10bf1 0x223c62b88870362 0x311415a8493095e)) (q (w 0x198431d858f144a 0x189c0a280d91c5a 0x175a06cc50d1082 0x311442c88570362) (w 0x211c52388ab06f2 0x198470780d91092 0x1e7a06cc50d1082 0x24fc4b782db01aa))) (q (q (w 0x2a2c38d85ed0c36 0x14362d082b50272 0x1aac06a80cd14a9 0x1c040b8897512ae) (w 0xacc154870d0e46 0x18ac54587870f26 0x15a2ebc2c90c3a 0x123c08b851b081e)) (q (w 0x1e4439a86970eae 0x103e24c87870f26 0x1a6c20787b30c55 0x27f465f8aed09f2) (w 0xb6406a80cd03e6 0x2a12207c10105b6 0x146e1e38c8d1a72 0x1e1c3c987350e46)))) (q (q (q (w 0x6c408085ed0c56 0x1c7428d45f98932 0x103c37b894d0e6a 0x40415982a90bf2) (w 0x315a207c4990362 0x12640d8840f0f62 0x146e5908760881f 0x17e6397861b19a9)) (q (w 0x1a6e134828d1771 0x103a3b0c4e90855 0x103e41d88390bae 0x20ec28680c51051) (w 0x1ea441888350e06 0x20ec15a8a8a818b 0xc4c455870f0c3a 0x31441e85a50e26))) (q (q (w 0x20a4381840e8baf 0x31441e85a50bae 0x210c41a88310f52 0x210406c82f50c8a) (w 0x3a4470a40c5904e 0x20ea207c6610c76 0x253438e8139188a 0x103c59c82d90b4b)) (q (w 0x209c41484eb0592 0x19842bd8e0f1156 0x31606c8841018a 0x25bc6cb86e10c55) (w 0xf1c38c871b12c6 0x15ee22385bc81b3 0x358c36184f10d31 0x3e424986490226)))))) (q (q (q (q (w 0x2b1c45545d781a6 0x18c426986e28c93 0x16845de871b12de 0x31440288271082) (w 0x141c29b86588d33 0xd446188597076a 0x175c61745978cc2 0x19242cb83231052)) (q (w 0x198441c8487056a 0x209c0d186991086 0x424420882b100a 0x25d2243c0c5077e) (w 0x4822ebca0712ee 0x166c691464989a6 0x20a40698da28d33 0x12ac49f896f13b6))) (q (q (w 0x19241e6883b0e36 0x210424382b50b42 0x209c06288050346 0xc4c60e8b608dc3) (w 0x79c23d8bec8dc7 0x13623cfc31316c2 0xdb4619865d0b16 0x20dc2d4863d12a6)) (q (w 0xefc2078e9109ba 0x1694170436d92ce 0x20a4069836d1672 0x209c370884312ce) (w 0x210424380c5100a 0x210c324883a86db 0x19843338805104e 0x316062884106da)))) (q (q (w 0xde456f8971174d 0x103e723853e86db 0x3492243c0d312a9 0x22ac1a68ad91632) (w 0x244226cc37706f2 0x35436e458b8932 0x77c2bf80c30986 0x25d44ab8a070c56)) (w 0x24fc4b78333066a 0xf1c38c871b0e1a 0x2d2c2c90c3a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(3,48522420038801344739023957520084541444),(5,2150098839976533167854894152990724),(14,15033376864),(17,136897721466945),(22,125357748953229),(26,38387748641262868523048985),(36,9371954901324368175222),(38,8523808833),(42,9740205143287027277828),(43,9740205152083120300036),(45,138546988908609),(47,83572548509828),(48,534850550051387489403358281860),(49,102815948365981),(51,7969849226587675009158),(52,229256563998765),(56,76473708684613130934255743),(61,176480005865517),(68,14942214005766452543494),(74,103366643687583),(75,95668115996806),(78,106390158035981836828803097),(79,89462281723582112904519697),(81,12986944728738331500553),(85,128451320029296518781566984),(86,140754468815036),(90,1135043460841013357),(92,9187546028826126966950),(94,8707800064226497896588),(95,126457260539968),(98,9408614162702839119897),(99,207266465685549),(103,544983936980459539),(107,435579043897361967706576557386363226660870),(108,37782916652445147303510038),(109,1040457422568210614),(110,38388006895683750492110877),(111,76773578762594728556044414),(116,846776247359086725),(125,9371761230047717007486),(126,846779545894019228),(127,1441221706257014815),(128,974901),(130,10604445847),(131,65288783480748355504734344),(134,16711630906),(135,1582191373794258791636246970105860),(141,8523653185),(142,977381735259152537),(144,4612122918173140164633),(145,10805747849),(146,1121466134257213464),(147,983017480915911197966488092676),(148,136352327270441),(153,1387137825308311557),(156,1441205211434950681),(158,47193313712719480935624310020183834636),(160,8818602117611753029788),(164,309521885785522502704942096409),(167,1186364371467711703749784309651682463020188205875874771498514654576646),(168,229256563998821),(173,16644833376),(184,96725650673923516201844767),(187,1031445275443667077),(188,3501383072076922303766703468608220092350824471),(192,15302459432),(198,869299194237894807),(199,983017480915911197967628943364),(201,8301863596116854153366),(211,123158724812825),(218,1582186419313723367543556622385158),(219,1947304454500553425822304321011718),(223,869290396399902854),(224,12080439348),(232,1062975419295572101),(233,1387141124380270633),(240,15237560108913170620451),(241,140754200330281),(245,69520245237368733740277912),(252,37783433323401100503883788),(258,16979959965),(267,125356406571173),(270,869298094726373530),(272,1139547058656444516),(275,1031443075414147224),(276,14647174191377277050914),(280,100067236438181),(281,126455515504802),(282,15975173135896802664489),(283,20771337609745775615846075549136060422),(289,8486344542155005001830),(290,4612217497063447240724),(291,1117018615159627896),(299,4564007682799988736002227411517574),(300,2329632701950890040981961524386759869124297402620387205126),(305,51177326554227825285614408649511403526),(306,65803276476886850673603669348126498822),(311,8486344533357234012204),(312,71636086715060426458071173),(313,123151745294385),(320,109964048203817),(324,1153058408301519001),(329,16644866168),(330,14093884496544902397999),(332,15301812264),(333,12215214247),(338,136354744303736),(341,5152044032257279179542126351687710),(347,1720513604644421711),(349,15827941476119320141841),(351,58337570675921678262050950),(353,97318457409695),(360,123315045777652445849600045),(361,7971754532725210340484412470247428),(366,14462814860124271362078),(367,4612172439626294001684),(380,1396149973036613654),(384,8486529193584326156325),(386,1711436584052170797),(402,131403183644839),(412,584365431650461100515561529484),(438,4612122903329330618397),(453,1117023015084687404),(459,32039855021072293331976208),(462,869299743993495686),(463,125357211459648),(465,869299743725060230),(470,1031427680908845189),(471,1157564207824707773),(477,109963377418294),(478,209460656513044),(481,9372081033454781276352),(485,68915117961012250795507752),(488,1010196855010560369844457848877),(501,881479806860929592300569116708),(509,125907840114821),(513,1121522214787137688),(514,179227241021511),(515,1139541011544252456),(516,1884359),(519,129758077427876),(520,139103590375581),(521,284375701607084907073009647046406994147816392953593862),(522,26599578012717786016718868),(524,10330573032681254363156),(525,8265114233055598477448),(531,15053020595190753755202),(532,1008905833407258720),(533,1917132),(535,12986944728738331992096),(537,125907571892405),(546,1396149973036736550),(554,123615100264523036400721926),(555,2576170582233198251804808091779078),(556,17047478430),(557,175928370536465),(559,69787005302761323715306171338552754182),(560,21103644591356310488466182758950109190),(561,125357210992681),(563,1445724206037114900),(568,11400484171913575448596),(569,114912656949392),(570,16711753912),(577,129757741818073),(579,1387138925356883993),(594,109961364316249),(595,2535571098588731946571302363709446),(610,15034212507),(613,1062975416341700632),(620,448186586314141596727149846583),(625,4464643538976615112721),(626,1153060608667328729),(630,1139536613564973213),(633,103367511445551387431854150),(637,1035913681101463580),(638,131407411978404),(639,16040902827),(640,8412553061708635938874),(641,12913288357382577635358),(643,15034212510),(644,139654017663150),(646,2535541384400568912232851265757190),(649,14020088505352818663457),(653,983017480915911197966957854724),(662,250093812170447533423001124868),(664,2150187987981889525463080228667396),(666,124826092412249133610844197),(667,140754468855996),(672,990910679035838597),(674,1884360),(676,77077544396103195135762582),(688,15436677241),(689,125355868651561),(701,1135037413930541228),(702,3434420939639401350863678538959279347046883334),(704,2251510887994791519974630409420804),(706,126941712560545388294848554),(709,9150593932853139660825),(714,208915598762085),(715,1148557009912029365),(716,139103590523076),(721,1391648022005620768),(722,1393902753974092754518774757731528181467521030),(731,1148547663124029610),(732,138554371768492),(735,1153060607928934573),(738,569499569941668454443222695961),(739,4612235516959917588512),(740,38388006895661207014055961),(741,851279838328455196),(744,36574359871296433486667817),(745,1396185707433091094),(746,572025876515315760),(747,563000534916046868),(750,851283139212181532),(752,208915733127217),(757,15237406969484752117785),(760,1544801750317023282),(764,980563363679048020811141709890),(767,36573252963067569612496921),(768,15436529783),(777,140754200109240),(778,102266795630643),(791,1139531665762648237),(800,97020909241572704186195990),(808,1720444884026638398),(809,8117414155484147122321),(830,2028404381750012634529708617285636),(831,125907571744902),(832,1825580282690812405835944039596036),(833,14647012050793696116740),(834,58160661711664728167154769337147179033),(835,14794766178158820032578),(836,14610172612439680614406),(837,1139541011543195688),(838,15089787958356128956422),(839,2398342471100536193044),(840,636378258511903378327228219562),(841,3481897),(842,3514653),(843,3547417),(844,4612140935320965455897),(845,4415955906095528640176924841856235898583326726),(847,3252489),(849,3219725),(850,125907236135076),(851,3350797),(852,16644276252),(853,14462598659850004201478),(854,1860053724232704050),(855,14794640053176776130566),(856,3481969),(857,71333523232275341860118673),(858,3514711),(859,3547437),(860,1139541013222129728),(861,3252501),(862,2398355982999265476630),(863,3252503),(864,1031432628711235718),(867,3449113),(868,3514649),(869,208915598884965),(870,125356405588009),(871,1058441031329284259),(873,3350811),(874,3416349),(875,6899906537417474179206),(876,3547421),(877,119988322805682997972582406),(879,3252517),(881,633902378322629610597353013400),(882,71334187369105191335133341),(883,3547433),(884,3219755),(887,3416365),(888,2531629),(889,3481901),(890,905319193217540233),(892,37783396389402547207905321),(893,13909376508015984435222),(896,3547445),(897,17114800353),(899,1148554808674230453),(900,517282369375199245499814467817048390180870),(901,3547447),(902,3383611),(903,140204444491960),(904,3547451),(905,1121499123834855581),(907,419240837358330313181934381312629085962246),(913,3547457),(914,14499618272979467206722),(916,3568289389731831205532159521272591609015508998),(917,262472608100405034159400132612),(918,309521886043776935682948923472),(919,14610298737421724516418),(920,262472305979671133941301526556),(921,1711436586065600541),(922,3383639),(924,3449175),(926,10872717379),(928,13355991172),(929,10872717391),(931,1711493765972091005),(933,208915598762029),(935,109962035494984),(938,11419353181773895727338197251643776348635954987012),(939,3514721),(940,10872717352),(942,4686036011203349413976),(943,3416421),(944,15705284765),(945,139648849444990),(946,125355198283876),(948,89070911914012),(949,126454709911654),(951,4612235522459690565682),(952,10872717398),(953,89070643478552),(956,9335110950025413558412),(957,1148522920622030982),(961,1135006623510863996),(962,123156175028320),(964,209465086230616),(965,93697912764126968506892313),(970,77077285997556130443968670),(971,8671001142324062691491),(975,9187455930443958083736),(977,1396149973036736534),(979,3763460089245669244944),(983,94568872706092),(988,136904298733752),(993,12885499968),(994,119697676230353639839383581),(996,58337570662409229239976070),(998,125352715067432),(1000,1148557009912373468),(1008,62642445459561250032830964955716427782),(1051,15705145384),(1080,1067479017849200692),(1103,109963646017594),(1104,869290396399935622),(1109,12483231802),(1115,128656552230976),(1149,16643981413),(1151,139653681873022),(1173,175926223028269),(1174,15436906617),(1175,12987079838376689066057),(1176,83571004678233),(1177,106389051204313617468227613),(1178,12986944725439058542621),(1179,12618009843965538787359),(1180,12618009843414642122777),(1182,1013405584475791494),(1183,3416373),(1184,544983936980631572),(1185,15237542063728671211542),(1186,4464643538976615276576),(1187,3121529),(1189,208915598770235),(1190,3449141),(1191,140754468831457),(1192,2150158270771006118228631549427716),(1194,169328482099220),(1195,169328750534692),(1196,125907840114851),(1197,34714232175998011382568290275386300969195655241734),(1198,2629913),(1199,3088705),(1201,3383607),(1203,140754199961781),(1205,140754199969945),(1206,140754199961753),(1207,3416445),(1208,3121473),(1210,169328750534676),(1211,3121461),(1212,1441205211435089945),(1213,1387164214258737193),(1214,140754199945369),(1215,1387137825644060713),(1216,1947304454500553425822304320987142),(1217,208922041360492),(1218,842272647127736468),(1219,103366241058973),(1220,193140408490553001469529890820),(1221,119997251088368065889673222),(1222,1860053724232958002),(1223,140754200043673),(1224,101167217803417),(1225,1153061707239137463),(1227,123155503849561),(1228,238047824592916),(1229,125906229436550),(1232,1139547061073256568),(1234,3137847),(1235,1139536612423999645),(1236,1441187617638162457),(1238,129757741818020),(1239,125907303153798),(1240,3449209),(1241,3383679),(1242,1121522213444591750),(1243,1031427131354554541),(1244,129757741351061),(1245,4464643538976615301152),(1246,3121505),(1247,37783433305411993916342304),(1248,16711614617),(1249,16711590041),(1251,209461327560736),(1253,15369707684),(1254,194068164771872),(1255,2150158270771006118235229424582662),(1257,115457101795695840444506167),(1258,1031427680908771462),(1260,103366643761308),(1261,1153058408301519029),(1263,833265447134494760),(1264,9482437169997410730036),(1265,15839568073),(1266,102265454100538),(1267,105563988983872),(1268,1139547609419489464),(1269,1031430429889437869),(1270,15369576612),(1271,2629941),(1273,136350314561656),(1274,1693419988264427607),(1275,136902688047257),(1279,828762947555868816),(1280,1582186424452580546205703156662278),(1281,1387138925356941332),(1282,91820294979716),(1283,208915598639163),(1285,11806208973589176516640),(1286,2398315446753187594260),(1287,815246650846314536),(1288,10805772439),(1290,1148519072331456662),(1291,8121147432),(1292,1116992225001382008),(1293,846776247359135892),(1294,1139510223138218132),(1296,139654017687726),(1298,140204713124056),(1299,869297544769233046),(1300,3137917),(1301,4686036004055584038967),(1302,1116981778298609784),(1303,12986944727088527310875),(1304,140754468479133),(1305,13023932792477925957654),(1306,52178486787628681143596889899664859186),(1307,1153060607593193629),(1308,1031445275444060308),(1310,6085460710890110692861538700902412),(1311,7416311779893550694536),(1312,1148521271623278762),(1313,1148520721666203798),(1314,1153060607593242781),(1315,140754468429981),(1316,14093884496543493054526),(1317,1148522920890466438),(1318,170428463505415),(1319,1144044063093145672),(1320,1148557009912299708),(1321,1711436585864273949),(1323,11585104753182225391642),(1324,15369576557),(1325,139104932602009),(1326,846779546565075101),(1327,208915598639155),(1328,1387208744345378836),(1329,206716306989096),(1330,9150611980239077974053),(1331,1720444882952634419),(1332,11585127269531094761514),(1333,4686035995256739479588),(1334,208915733127276),(1335,1744450650320982405170890815881220),(1336,16711950529),(1337,169883070341228),(1338,1441221704109449264),(1339,8523265057397478129798),(1340,628950013665657792779689353389),(1341,206716709838936),(1342,1144044063093145641),(1343,797232802361991302),(1344,4612235524110300315736),(1345,119997251088368065889599494),(1346,2555776747748960717202868393869318),(1347,15237582629114894598191),(1348,207261499015204),(1349,37783433354953237272592409),(1352,4612172442925231693872),(1353,562985691509088301),(1354,11437445230550093021225),(1355,1148521271623344298),(1356,12483518615),(1357,71334187369106840803901597),(1358,2398355982999265452057),(1359,66497856892333821625868436),(1360,9335174027361385980077),(1361,1148554809278111897),(1362,84628386370159656615223316),(1363,2398315442904896897044),(1364,1630311),(1366,12986944727638820331552),(1367,1157562001888608352),(1368,517249968732870609721648218416342255255558),(1369,139104932602040),(1370,11843273600171703156777),(1371,103366442524829),(1372,103366442524825),(1374,12986944727637813362713),(1375,106389051208817216625811481),(1376,869292046472691846),(1377,11437373172956055093273),(1378,169328482099236),(1379,26296534919090384597680153),(1380,1013420430231576724),(1383,11437512780696078565398),(1384,26598323611591230288461832),(1385,70729171052472615723876506),(1386,26598766324441800062976008),(1387,1121500773102297238),(1388,842272647731773588),(1389,2398355982999265525792),(1390,26296534932601183614009369),(1391,1711436584387567645),(1392,74961665948353913049776276),(1394,15034024032),(1395,17047142519),(1396,1143983581094944841),(1397,84628054391824420939399176),(1398,14351864145614343290884),(1399,3568225410830828503389053222119651370225238022),(1400,14093884498194169839678),(1401,4612231004565740625940),(1402,131403183644834),(1403,13422878841),(1404,1387138925357015081),(1405,4612235524110300184664),(1406,572025880273715288),(1407,125347882704933),(1408,76776124606942131891970169),(1409,14094388937636923261046),(1410,103366643761215),(1411,8782533445845597685855752194072582),(1413,208915733127260),(1414,1026904281481256984),(1415,1058450378654703789),(1416,1058450378587480221),(1417,12752183431),(1420,855787295844180131),(1422,103367511432038939214929945),(1423,138553766936617),(1424,14647012061241271173124),(1425,1148520721598988442),(1426,9371954879332323631193),(1427,12483076154),(1428,136354743648297),(1429,12215083159),(1430,13904122818233013486354436),(1431,125359358943328),(1432,140203505017030),(1434,26598766346968594762637317),(1435,9482747973347549380672),(1437,1441187619047579689),(1438,262472608100405034160608231430),(1439,846777897163530403),(1440,589382020818824303714407374620712511971334),(1441,77380587498735047901970460),(1442,1157564209166270528),(1443,136352864600105),(1445,1139541012684046376),(1446,1638503),(1449,139653682094278),(1450,1121499673590669476),(1451,572013781484757033),(1452,136903694672053),(1453,762647837003685480734055014420),(1455,1008892082800304153),(1456,101167352037528),(1458,1139541013222031412),(1460,2398315445104255696916),(1461,1121499673590669460),(1462,10256632915856673923093),(1463,124830113842996745295560791),(1464,4685765761137155219481),(1465,1261056275853246471),(1466,140754200043703),(1467,633900562867675701213234724998),(1468,2398315447853504561184),(1469,1139539913710731452),(1470,130857387204771),(1471,1026915284114751629),(1472,9150485846458861035529),(1473,129757741686985),(1475,29318849468125857552998420),(1477,1135006622973657132),(1478,136904298799288),(1480,1139536614571606189),(1482,1720444884563222575),(1484,1121521663688777769),(1485,1441187618846269481),(1486,1441187618846138393),(1487,1585320401054588960),(1488,106115154485405),(1489,1261056276323049479),(1491,1441205211435089949),(1492,11585104751532957933594),(1494,118479416146543790589607942),(1495,105564659392553),(1496,842272639073714204),(1497,104465954168855),(1498,175926223028265),(1500,119686534126683053747281926),(1503,564532698138107373520033136656),(1504,425883413369146834369548369936),(1505,125906229436460),(1506,869298644078395420),(1509,1441187617638129681),(1511,11437445230550361497641),(1512,1148547113099706558),(1514,918828892655034500),(1515,139654620758057),(1516,130857387352227),(1517,1391679362986172466),(1518,1441221704109383721),(1519,16711606425),(1520,8449473580253670703168),(1523,8117414157133615825029),(1524,140204444229816),(1525,4685909891718796730393),(1526,1121496924677243028),(1527,129757741490339),(1529,124830113842996743147839543),(1530,127006882054309),(1531,127006882054306),(1532,8486358061202238013623),(1533,169882935853115),(1535,4612235516959112183844),(1536,4612235513110821486633),(1537,14093884496544365551703),(1538,2892057),(1539,20936923117559486195339417478492135430),(1540,4612172457769041264672),(1541,118477608307068424572575750),(1544,1387141124380139545),(1545,84628054184646193965113349),(1548,1153058408301600951),(1549,128654404575399),(1551,176480005865580),(1552,1441205211435089951),(1553,1441205211435032607),(1554,869299194237894814),(1555,1135009372893569078),(1558,125905692565638),(1559,1148557009912266936),(1561,1148557009912447166),(1562,84628386437707053687554068),(1563,125907571744931),(1564,17181909193),(1565,175926222757905),(1566,140754200305848),(1567,208915598770227),(1568,99516875636776),(1570,17181909217),(1572,16980582625),(1573,12986944728738331959328),(1575,1445722006745423892),(1576,5192913411011999348847916925296774),(1577,1040435979809480854),(1578,837736057117556761),(1579,1441205211434975257),(1580,15034212513),(1581,14020912673430744506413),(1582,13423345728),(1583,140754200109209),(1585,1067482317055287450),(1586,84628386370166254490329113),(1587,15839568089),(1588,1855518784765534233),(1589,314470320990737138909272211462),(1590,14093884494345342271579),(1591,29318849441101510674194452),(1592,119997251088368065889640454),(1593,2576170576490284032236265043787782),(1594,1441205211434917905),(1595,140204444229785),(1598,8412553066102185599013),(1599,7971754532725210308949869229817860),(1601,109963242799145),(1602,65288783404191010264350853),(1603,1582216129874555527191914881269764),(1604,9334921798841802350744),(1605,3579091728801162666009),(1607,15385147566806989709348),(1608,136902688022681),(1610,136903694672025),(1613,208915733127269),(1615,176479871082532),(1617,106390084249006641569308697),(1620,15369576485),(1623,8377618127575923848265120891322372),(1624,208915598630941),(1625,171516769864796046878317748015293614186502),(1626,25502392427),(1627,63140865323836744350787136037151031302),(1628,980563363679048010365646946333),(1629,1153061707373330590),(1630,846777897162473512),(1631,419240837358325359305714266051415610802180),(1632,119997251088368065554096134),(1633,1693419988264427545),(1636,435579043897361967706576557386363226685446),(1637,17181909145),(1638,99517413490845),(1639,15369273453),(1640,15369347236),(1642,980563363679120083354257047618),(1643,208915598680141),(1644,208915598639195),(1645,208915598680155),(1646,140204444491992),(1647,4612231007312170688537),(1648,229256563998828),(1649,1711436585126076507),(1651,7084391994753176395920),(1653,2576168112700238546999185020272672),(1654,106390158035981287140098077),(1655,1031427681110368419),(1657,84628386370159656816549908),(1658,108312969625734),(1660,1711437685778554909),(1662,7969822190145161576581),(1663,990902432094724249),(1664,10403119255),(1665,84628386370172851560062996),(1667,7646782886665987351421507783270406),(1668,115457101795695840645857311),(1669,140204713124024),(1670,1035933478955040817),(1671,9482747944760381505580),(1672,15369560245),(1673,1121499123700441241),(1674,9408839381174296338594),(1675,729669461498568728),(1676,1657454962382864432),(1677,208915733127213),(1678,169328347611155),(1679,855785096552341656),(1680,9408681751338913300631),(1681,4612172460518357049369),(1682,99516675170438),(1683,12349530247),(1684,684600475647549464),(1685,815240603197677592),(1686,1153060608666935469),(1687,1153061708312830135),(1688,4612100391928666128416),(1689,14093884498194169970782),(1690,12618144968447705677891),(1691,980563363679120080605477978178),(1693,684616968859017240),(1695,1153058407294967991),(1696,1153060608600219836),(1697,918838790138994845),(1698,1638599),(1699,7121289991998451941527),(1701,1657385143259897873),(1702,9372067505061565464729),(1703,169882935984220),(1704,208923115102300),(1705,84628386433217747979804692),(1706,1153060608599883949),(1707,8032626513990533241755717719015430),(1708,628940037776913478527738871934),(1709,136355146989688),(1710,206716306989143),(1711,855786745148711066),(1714,136904298733751),(1715,125906229436456),(1716,628950013665657792779689353373),(1718,1711436585126076493),(1719,9371972910221762240575),(1720,140754468774108),(1721,1693423287000637465),(1722,1067482317055295675),(1723,56826413396900891879309452),(1725,84628386437713650757320721),(1726,4686036004052832387092),(1728,125906229502109),(1729,1148524020469555370),(1731,154484940767252),(1732,119997251088368065554128902),(1734,1878069770264682516),(1735,1396185707433091110),(1736,9187451425191371735092),(1737,9482747950257939415094),(1738,1157562001888378944),(1741,1148557009912176828),(1742,53171067177950769392573696896862978054),(1743,1121502422705283236),(1744,2398315446753187569689),(1746,125357211066432),(1747,138551887888425),(1748,16913072252),(1750,15302459433),(1751,1884388),(1754,15906676909),(1755,99517413482653),(1756,119997730703713982338015238),(1757,12214411318),(1758,11437373172956055117849),(1761,125357748912192),(1762,14093884498192760496190),(1763,98960409002033),(1764,1139536614571606173),(1765,16711737528),(1766,1157565308678693022),(1769,90673421260580225223573545),(1770,4612172460517820334109),(1771,26296534919090384597655577),(1772,842272647731642501),(1773,36574359911841474718187545),(1776,8486358058452586348694),(1777,77378373745328265700499616),(1778,1153060608667033787),(1779,11437553339481406758953),(1780,123616244075262640916799494),(1781,102816485245085),(1782,11806353092075116109849),(1783,1031427131153162388),(1785,11806353092076055748637),(1786,846777347407552660),(1787,1387137825308483604),(1788,824258248618221716),(1790,19647000139807061178556441),(1793,828762947824410776),(1795,37782510945674365168328729),(1796,4686035973816061370404),(1797,1139514622123278364),(1798,170978420703273),(1800,1139540462862295213),(1801,10604470301),(1803,208915598516253),(1804,208915598368813),(1805,52178243294709244506054344116218904602),(1806,93696104699460626273296406),(1807,20771398456974586570857357837525565446),(1808,1441221704109482016),(1809,139103926198300),(1810,9150440845654275063862),(1811,1121522216062230676),(1812,1153060608666984621),(1813,3434420939639604184864141953612790400483901444),(1815,68010194767478374821666956),(1819,15368822821),(1820,783714856385847430),(1821,15503769735),(1822,1139547610023370909),(1823,118761014403205),(1824,9408902456312050704557),(1825,56826376431345803499569292),(1826,105565331054656),(1827,15705350341),(1828,139653278580777),(1830,1153061159294713928),(1831,139651399532585),(1832,114856402481050574767521833),(1833,136904231821408),(1834,93397969182890906916487209),(1835,1867976),(1836,1031447470976794665),(1837,1031447466412941349),(1838,140754200338596),(1839,140754468315293),(1840,16711884896),(1841,17181909088),(1842,9445881514501187559607),(1843,16980459741),(1844,1139539363417817152),(1846,84628054283725385901481992),(1847,855787295844008087),(1848,9187487456735156240438),(1850,125352446443561),(1851,15503786150),(1853,175926222970927),(1854,990910678767403141),(1857,1040432681274597528),(1858,139654889177207),(1859,572025876515373101),(1860,1117012018089361432),(1861,139104864895017),(1862,140204712665245),(1864,140754468774093),(1865,139104127631533),(1866,139104127590604),(1867,140203773452492),(1869,129757741424773),(1870,15705350308),(1871,139104127631589),(1873,16980418761),(1874,139104127385773),(1875,139102986404013),(1876,15302459513),(1877,1148520721598955670),(1878,15301812310),(1879,1139539913710534820),(1880,1148547113099509926),(1881,1031425481885556869),(1882,109961363660824),(1883,74961924067654159196782712),(1884,36574359871296432546979857),(1885,12080422964),(1887,140754199707672),(1888,1058471819668201636),(1890,136902688039065),(1891,65289410679056260041703569),(1892,76776124715046115403587741),(1893,7969822190145161535621),(1894,127006882062499),(1895,9408911456361392824487),(1899,628950013665657792779689238685),(1900,9372085527159139516598),(1903,936859236700561541),(1904,1053963820920447028),(1905,571985124563274103195517976710),(1906,4685765761137155350569),(1908,4685909891719199416349),(1909,1117018613817319544),(1910,136354878521385),(1911,1441187618107924497),(1913,9150400301163202388088),(1914,1441187618846335017),(1915,109963243364404),(1917,126458401071225),(1918,123158725075040),(1920,119686534126683053747314694),(1921,10201538584),(1923,11806353092075116109853),(1924,12618104422856315822087),(1925,16644243480),(1926,9298230999068846686378),(1927,1441187617906696224),(1928,15385147560757058314260),(1930,109961364168728),(1936,828761848245592197),(1938,208915598639149),(1939,1441205211434917917),(1941,1878070871991263261),(1943,1031423831544217732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467433 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91419b81e50491 0x18ac37684a70986 0x1c343c68089196a 0x1a3c37b894d057a) (w 0x187408089750bae 0x7c09e40898592 0x7e34389510da2 0x2261bd837d0111)) (q (w 0x44a09ec47112a9 0x78465f41e58932 0x1c041e682d9057a 0x4043c387930e46) (w 0x135403641e18592 0x5ec350814d0296 0xb3400d8a8515da 0x44415682bd0596))) (q (q (w 0x1b641e682e105b6 0x34c39187010d2e 0x52c00b806c848b 0xab415e8a8502f6) (w 0x1354266845e80db 0xdf42eb868f129a 0xaf4542417b92ea 0x32cc1e6445f855a)) (q (w 0x34c0bd8723048a 0x1354165801e848b 0x1b5449f8d8d05b6 0x117c1e68da10e36) (w 0x34c0bd80f501ee 0x1c7420983cc803f 0x1b1436386d512de 0xdf456b80f30226)))) (q (q (q (w 0x169207ac1a306ee 0xd4c73740898112 0x1d9207bc3b11486 0x14ea209c74f0d32) (w 0x18c3c2445f8b56 0x1b2c3aa863088e3 0x24fc4b782d9196a 0x3e435e87290e36)) (q (w 0x2102266c59b058e 0x5ec2d246498e06 0x3f607e8d2482f7 0xd341078def1bd6) (w 0x9840a28bb08d0f 0x36462084d88d43 0x1a1c07c82610f9a 0x1a8440281a30f56))) (q (q (w 0x20ac41c8843018a 0x25bc38e870881b3 0x11c08b86c50d8e 0x6c410883fd0066) (w 0x1364266883c89b3 0x2014031875900ee 0x32406980d5019a 0x3e424c86bd027a)) (q (w 0x1c3c41d81b11072 0x20ac06c88290646 0x210406283bf0212 0x210c3d48831106a) (w 0x1d641fd883681b3 0x4f61d880631622 0x68c3918245078d 0x1c6c2f18c56848b))))) (q (q (q (q (w 0x134c6c686310a3a 0x1e4c381883b0932 0x68c06982450eb6 0x1a1c414813d100a) (w 0x191442080c504c2 0x1ea441888350f56 0x20e406c82f51086 0xd341898cbc827b)) (q (w 0x182465d43fb84c2 0x1d6441b8e3f0956 0x3dc1a98a5d1622 0x442255c3b100c6) (w 0xf1c1e6801f00da 0x1a9c36486950e3a 0xb6c21386ff129a 0x18c465885ed09aa))) (q (q (w 0x9143c986cb196a 0x12ac40281a301a6 0x20f41fd88290f9a 0x36417a8839027a) (w 0x9843228109065e 0x20c441a8841018a 0x2ada00fc8430f52 0x1b60a283130b96)) (q (w 0x31a206cc261141d 0x20e41678ac312c6 0x7c455882b06f2 0xc8c06c88048223) (w 0x25e441d870f0222 0xde456189630e32 0xefc084882b059e 0x7c4558841018a)))) (q (q (q (w 0x36d44dc40d99072 0x45c06889888223 0x2b5c07980f5155a 0x14741bb837b0152) (w 0x1a5c3ab897918ae 0x1e4c3c884f90e46 0x12642698adf137e 0x1c3c402883b16be)) (q (w 0x314130831300da 0x1ea441888351082 0x210c00f88ab0c3a 0x26ba036c0d91072) (w 0x20f44a8848503b6 0x32d426384c9099e 0x1eac0f0862d0d96 0x18743d48831106a))) (q (q (w 0x1bc05540f58362 0xf3435380510e3e 0x133c2538427139e 0x18b43158cb50992) (w 0x12bc41981e108ca 0x3341bd837d01ea 0x2242d280c901aa 0x514324883b0362)) (q (w 0x20d442080c504c2 0x22ac30e87a91062 0x210c0368829003e 0x68c069817a80df) (w 0x1b4414806f100a 0x1ea4421801f1156 0x31413088351062 0x16fc752894e803f)))))) (q (q (q (q (q (w 0x5c0a5406d8cc2 0x161462583311312 0x1d6a037c5c109e2 0x18f2044caad1332) (w 0x2ae3308d9b080e 0x131c4f180891065 0x126416485b10c76 0x20a4069806d1076)) (q (w 0x2ac1b383551156 0x198472f88050346 0x20e40628841003e 0x30cc037865c8113) (w 0xddc312852b0b22 0x24d44bc8b9d139e 0x1a543ab871d1266 0x1bfc4a682ad057a))) (q (q (w 0x20f416d868f15a2 0x1b441d84990112 0x22ac06982c91072 0x2ac1b383551052) (w 0x1ea472f88050346 0x7c33088351062 0x962036c0c51082 0x6b437487170de2)) (q (w 0x24ac1e68c0b0706 0xf12037ca931cf6 0x2ae1c080898552 0x3302062c3e70919) (w 0x223207ac51b03fe 0x10dc135413d893e 0x5d60ba8e6c8297 0xc1a0bdcdcd0cbd)))) (q (q (q (w 0x79c10c41ad83ce 0x2a641b282e30616 0xc2a0f0c16502da 0x1ffa122cd27140a) (w 0x9664cb89070b16 0x24c1dc81871bc1 0xcc62b082a484d7 0xcc475885cd1d9d)) (q (w 0x4c2838e3f0856 0x12f46a2808b011a 0x38fc74b4331956e 0x62c13580130cbe) (w 0x2b82135c0910772 0xcc400981610062 0x12f413581d90116 0x10aa198c0ed1742))) (q (q (w 0x96c2dc844b0b6e 0x96e04780bb0466 0x96c0ec818713fd 0x5840af80130062) (w 0x349c5b0836906ca 0x1c4c1898b6b17da 0x8ca0afc0ed1742 0xcc2119c30317a2)) (q (w 0xc4c006800f127a 0x1582007c3b70622 0x10ac12dcd451d62 0x4449e8ae109d2) (w 0xc4c0768219054a 0x3c18183b70622 0xc441898330854b 0x1f62152c2a51b6e))))) (q (q (q (q (w 0xc4c152893d15ee 0x50c0b542a5876e 0xb41ff84e90663 0xb8c076800f054a) (w 0x285a007c3b90762 0xa9630385f51cea 0x217c492861d0291 0x1ffc48889191156)) (q (w 0xa921fdc8c11082 0xffe1cf83c712be 0x36dc3a0836501d1 0x109e1ff83fa880f) (w 0x109c27583690661 0x6241d8877b015e 0x2b245d0819906ee 0x114257849301da))) (q (q (w 0x2be2198407023a 0x10240578c590a91 0x47450880ed1592 0x2cc05d8416815f) (w 0x3b45648ba103b2 0x19ea057c0af023a 0x9dc5bf418989d6 0x261c321816b03ce)) (q (w 0x19740c4867b06d2 0x6140c58ad7061a 0x3b45648ba1030e 0x6260c4865c830b) (w 0x12140b0850716d6 0x2b245d08185015e 0x2dac33d40af81da 0x2e8424284eb02c2)))) (q (q (q (w 0x19ea0c2c0ed1592 0x11dc0a1865306d2 0x61408e84af03b2 0x2b241dc83b11742) (w 0x8cc186418581da 0x9ac0b18a990322 0x8ce04983b914ba 0xffa0c4c4df0311)) (q (w 0xec41fd8e430332 0x8cc283818906ee 0x10ac015825908ee 0x137c2758ba1041a) (w 0x261c6fa8b6b09d2 0x1d92119cab701da 0x8cc4f987590ada 0x36ba119c0ed16d6))) (q (q (w 0x36dc0f48f0d0b9a 0x10ac4c384eb0466 0x17d42e8423389d2 0x3bac6b387af0ee2) (w 0x36041d6820b17c2 0x2e840c483770466 0x2dac6fa8259130e 0x8ce26f850701da)) (q (w 0x58c186802b1409 0x6240c58191032a 0x2e8411980910772 0x58e4c380ed16d6) (w 0x6264218ded1001 0x1874280418b8622 0x1d920cac62d0c62 0x349a119c76b0aae))))))) (q (q (q (q (q (q (w 0x9ae4f980130626 0x94109813507f5 0x4843ff427785e2 0x249413b83318622) (w 0x2d64460891110be 0x3ac448f426b84d6 0x246476385591a8a 0x82c1fd88410ef6)) (q (w 0xcc417881ad03ce 0x2304488885f124a 0x11dc215826b0022 0x58c1a7836502c2) (w 0x131c27584df09d2 0x1a4213bc0ed1742 0x276c0d681e90416 0x9ac13b831317da))) (q (q (w 0x13ac2638ba101da 0x5841b2834f09be 0x13a4215847702c6 0x2d84763825a84d7) (w 0x349c0d681e70ef6 0x244c0c4886084b7 0x1ddc391896f032a 0xe7c15281898f02)) (q (w 0x9409a8259032b 0x349c302825b0026 0x3b41788d271336 0x137c27584c71742) (w 0x58c0b08365069e 0x9ac274842b08ee 0x19ec732865a82c3 0x65412dc53f0b0e)))) (q (q (q (w 0x58418882e304b2 0x11f4215826b0c0a 0x13a40b1834f06ca 0x2e8426384eb09be) (w 0x20e40a487f682c3 0x2404481890910ae 0x2f020a4c5e90bea 0x2f2c26784c91736)) (q (w 0x2164430884b173a 0x37b448641638fce 0x58e0b1856d0ff6 0x20b4421861d0795) (w 0x16543a5885a832b 0x244c0c5886084d7 0x1c8c4b7816304d6 0x181c3c087770312))) (q (q (w 0x62e1cf8149032a 0x9645d08deb199a 0x62a13bc3110626 0x62e188831304b2) (w 0xcec52e81e90f29 0x62e171818b0762 0x24475581d9153d 0x4c02080430116)) (q (w 0xb8c0c58db701d2 0x5845d080ed04ee 0x15b441340418622 0x2a640b240e990b6) (w 0xa9403487768317 0x9de24f883880d3 0x1a42b982a58fca 0x20b2034c61d0622))))) (q (q (q (q (w 0x1a603488a70ada 0x1a448d856d1085 0x3c0b3406981d2 0x4c0488b130286) (w 0x8ca007c16101da 0x10ac20380431d62 0x3c56483ed0026 0x36dc6668365041a)) (q (w 0x3e02080ed00d2 0x4c771802b1c5d 0x2c4c0f582571a02 0x37ac19d833d14ba) (w 0x104007834f0762 0x3e188816101da 0x37ac1d68b131e5d 0x14f2020c34f0762))) (q (q (w 0x1a600983fd0426 0xddc59d861d00f5 0x2c4c3de87af13ca 0x1a400687dd0f56) (w 0x2e840078d810082 0x154c14f825e80f7 0x8b46a281ed1d62 0x2b2412d409193da)) (q (w 0x24474e856107e2 0x3604020807b0416 0xc4c5d080ed001e 0x1ee1b48dc8801f) (w 0x5b4057c185015d 0x3b4221844915c2 0xda432183110626 0x58403d8a370cc6)))) (q (q (q (w 0x50c0158bd481d3 0x2b820c2c16702da 0x28dc3318313015e 0x162454b818500f6) (w 0x190c188842b0b5a 0x5841b4898701d2 0x50c32940af81da 0x79c18683b90ef6)) (q (w 0x2bc01882190022 0x162454b81851422 0x1ec074842b0b5a 0x3b41b489870c86) (w 0xa4a03dc31102c2 0x2be03d800f0626 0x1f64034820b0a79 0x2bc03d8313001e))) (q (q (w 0x3a41f88eec81d3 0x104034820b0122 0x1f6442080af1b02 0x3e189807b001e) (w 0x24f471c8ea907f5 0x78410c81ad076e 0x349c0b08ba1005a 0xbbc1b28369069e)) (q (w 0x3b400782f10062 0x11e476381048083 0x79c1dc877b0616 0x349c07682f1035a) (w 0x349c0208cf5001e 0x106076800f05e2 0x106020800f08e9 0x61c08283b71c71)))))) (q (q (q (q (q (w 0x78410c8245035a 0x349c0b08041005a 0xc41778365069e 0x1b04076800f05e2) (w 0x3c69380ed05e2 0x340450a8142805b 0x1c3c259815f02ca 0x8640158485069e)) (q (w 0xb44cd82ef06ca 0x3c1788d2702c2 0x34040b2404181da 0x592034c1bd142a) (w 0x1a40a181050326 0x62c0954069897a 0x104034407b823a 0x864012802b00f6))) (q (q (w 0xbc4693899b06ca 0xbbc1a7802d090a 0x1060768161001e 0x58c135856d1235) (w 0x1ddc0c4872312de 0x5240ca86070f02 0x12bc56483fb073e 0x94015807b0082)) (q (w 0xda41a78ba10432 0x121424982ef06ca 0x349c0b0802d1336 0xae076800f05e2) (w 0x210430e82af03f1 0x2494455885f1232 0x10ac75885611182 0x1ec6a2806500ea)))) (q (q (q (w 0x2d8408f8cff0966 0x6b40f3877b0616 0xb4242899b0056 0x349c1a7836906ca) (w 0x58400782ef05e2 0x2f3a007c0ed1742 0x41c098402b86f2 0x217c337884c805b)) (q (w 0x294c3034041809a 0x1c6c38e896f1362 0x1d5c2f2851c80cb 0x6c43038a530f22) (w 0x128c0328c5709a6 0xf9c3a6868480d3 0x2a44e786af150a 0x2e7c21886190306))) (q (q (w 0x18c43168ca30a3a 0x1d5c5d18adf1962 0x1dfc39a869712de 0x1a43ba87810eee) (w 0x19457e8c57050e 0x1a60d884a309a6 0x273c1cc80f90189 0x18b421886190c3a)) (q (w 0x17d435787150c62 0x25bc3ba87350a06 0x1abc3a6851d0eee 0x2e7c3c086971746) (w 0x6c425185170306 0x181a03ac77f0eae 0x1ee08084a31512 0x20ba048c74b19a9))))) (q (q (q (q (w 0x15ac41740a988c6 0x279c10580a8815f 0x166c16f40c5805e 0x2764753889b1186) (w 0x3a643480c908fe 0x3a9c461861d1801 0x18c44d82c908fe 0x85c10d81e901d2)) (q (w 0x21a401781ef117a 0x1842074c82f018a 0x41e417812908f6 0x279a08ec5711181) (w 0x384191411f805e 0x231444d8a9713b2 0x25343c68a6d05be 0x3240f788c305c2))) (q (q (w 0x163c35c80c510d2 0x1f0c459810713c6 0x3a6074811f03d2 0x2c72083cd531171) (w 0x47e080849909ee 0xe3c199828f0c99 0x4c62598c2e8257 0xdbc0a4c1591645)) (q (w 0x4c13a80f103d2 0x1d1c462802f13c6 0xebc30888c30646 0x2bc45e87bd095e) (w 0x7bc170894d0f1a 0x32407480c510d2 0x2d120acc82f0502 0xdd433686610092)))) (q (q (q (w 0x56407089e70412 0x3144348101005e 0x12605788bd01d2 0x20bc074cc390501) (w 0x12641781290092 0x56606984eb101d 0x18aa0afc06d0ffd 0xb2430e89570a6a)) (q (w 0x2c3416c41618202 0x58e3c087010a66 0x1f8c00a80630ee5 0x297c69b84d31642) (w 0x1f9c3f681630bda 0x1fc43d08c5b02c2 0x1c043ba87f90fea 0x5863bb896f0f02))) (q (q (w 0x10aa0a8c1510eed 0x6ac1e6416387da 0x95415f827c82cb 0xf1c0cd8cb6830b) (w 0x1cba0c3ccb1078a 0x6263a58631099e 0x193a0c5c5770fc9 0x5f61c8833502fa)) (q (w 0xb3c388870b1469 0x65612c8a7a8327 0x1320f0c5670ff5 0x181a0f5c7f30ae2) (w 0x1fda063c5f3018e 0xd443f187ed1dd2 0xefc03841f986d2 0x145a038c04d0c0a)))))))) (q (q (q (q (q (q (q (w 0x13ac3f181ab1a76 0x1dfc3ab8071098e 0x1c63fc804d14f6 0x5443158a590ff5) (w 0x185c303877712de 0x17cc038880102a3 0x542038c1eb009a 0x5460f5804d0be6)) (q (w 0x1c40a881f91001 0x13430282590ff2 0x54627b848e80e3 0x1afc5418b6d0fee) (w 0x31d45ee86890f4e 0x1cd4391870101fe 0x1e8453d87750f02 0x150c2f987f50fe2))) (q (q (w 0x1fa40f5840b0ff2 0x96417a804d00e2 0x7ae02686050fca 0x1fd43f887a10fc1) (w 0x7e61c2804d0be6 0x1fa40f587eb032a 0x1c6026860500e2 0x29b20cacf030099)) (q (w 0x25bc32683c50bb2 0x1e043bb89b30e46 0x185c02685f30eea 0x3242f783ea83d7) (w 0x1f9a10bc2e105b2 0x13fc32d421980c6 0x15a4459421b8676 0x916519809c8467)))) (q (q (q (w 0x226a12bc1a501b9 0xb2406981591686 0x182a12cc2d905c2 0x11f431d425b88f2) (w 0x9ae0698d5284bf 0x14602881af022d 0x9d607583fd0909 0xafe2d985ab116d)) (q (w 0x16a40248e690909 0x31741f889e313da 0xc360108cbe8617 0x1d62198c66f1461) (w 0x15ac036436f8ae6 0x159c48e438f9232 0x15cc14c4399924e 0xeb630a82d8873f))) (q (q (w 0x3bba1d7ca931155 0x32c470b89cf196e 0x7742c043cb996a 0x363c534864d0182) (w 0x4ac010838d0ba6 0x3714795879887d7 0x18667e806087f7 0x34721ffc4d31e49)) (q (w 0xfc45644407819a 0x13a41f68cfe882f 0x109e4a3863087db 0x203a218c67701d1) (w 0xc643f780d3082e 0xa0417080c9171a 0x15ac44188bd0862 0x1e4c38081f7158a))))) (q (q (q (q (w 0x168446286170c56 0x127c48244179186 0xb842be81188863 0xe1c16587010d2e) (w 0x25044dd87810712 0x34c0808a7b0bfe 0x301c08c44438346 0x106416482c7050e)) (q (w 0x17fc4a089bb0d2e 0x68c22186070f02 0x23c446787d301a6 0x135a218c4310202) (w 0x2ee430d828d0296 0x251431586310e8a 0xf142d0850d01ea 0x233c3e9885d1a1a))) (q (q (w 0x1c0439183bf11e2 0x1ddc4b787810d6e 0x3872224c1010c0e 0xb1c4aa830d0216) (w 0x15cc41f44638202 0x18b41e8862a88ef 0x12ae1d88d4287a3 0x185c5858a870f0d)) (q (w 0x181403687fc897b 0x1340368922899b 0x19b4528800089ab 0x125c48244d98cde) (w 0x13fe03b8be689f3 0x140610682070ed5 0x22a2281c4a31bb5 0x245c42e8adf136e)))) (q (q (q (w 0x1c6c2cd85a112de 0x134c0d583cd1812 0x207c18982b90a37 0x18140268923001e) (w 0x2382295c83f1242 0xc4c2d08d2308ea 0x14d44e087fc8a6b 0xd6c1ac881f10ba)) (q (w 0x2484189852b117e 0x248c02688be8a57 0x30bc3cf86e28a6b 0x13449186610262) (w 0x1814295835d117e 0x1c3c29a452b8626 0x1814295890f1aca 0x380c3b5452b8626))) (q (q (w 0xbb4177802f01ce 0x2e9a176c3130a56 0x196251806900ca 0xbb4034c477123d) (w 0x14ae2b9891e85db 0xbaa2a9ce950c75 0x3bc17742eb81de 0x15ac48b45578ed6)) (q (w 0x155e41f855719de 0x185c45483a11245 0x13ac40f45618c3a 0x160625787068afb) (w 0x26c42c08607123d 0x348c24c878d11c2 0x16841ad881f07fe 0xd6442e835d1242)))))) (q (q (q (q (q (w 0x224c48286030aae 0x127c540458585da 0x19ac61e458b8c06 0x162c48f8585121e) (w 0xd6442e85a1120a 0x24841a288a90c3a 0xbb4449855706ba 0x162c3dc891e8b0b)) (q (w 0x24143fe82ed1126 0x18741ac885d0b42 0xd7449083451152 0x69467545918aae) (w 0x164448784d309ee 0x180c30e835b103e 0xd14454838d120a 0x161449182ed1126))) (q (q (w 0x155c1ae89210ffa 0x12643dc890e8b0b 0x1ff42c5891f0b0a 0x22a430e82ed1126) (w 0xd7449085a1068a 0x24142ab835910ba 0x29b44a187868b0b 0x39c256812f01e6)) (q (w 0x24842d082cf03aa 0x180c1ac885d06ba 0x22a41c68585120a 0xbb44498557068a) (w 0xffc5148dc48b17 0x224c1c6858b121e 0x207c1a288a905da 0x21741ae892106b6)))) (q (q (q (w 0xd16482855706b2 0xd14491870700d1 0x3bec63b891e8aaf 0xd1449185850aae) (w 0x1c9c1118c7e868b 0x155e24684050f4e 0xd161a2831d00d1 0x274a2c2c58f0eb9)) (q (w 0x2ed441f458b8c46 0x18f46cd8ea48b23 0x248c48f866106ce 0xd1445f8477009a) (w 0x6c456389048b2b 0x1ff445482ed1126 0x19844be84cd055e 0x11dc0268923123e))) (q (q (w 0x165442e8345117e 0x243c71e85c48b4b 0x1ff426682af0b4a 0x19842ca885d12fa) (w 0x247c45482ed1126 0x22fc23b804d1246 0x38345614595868a 0xb3c3fe84cd120a)) (q (w 0x247c176889306f2 0x22fc23b804d1246 0x16422d2c8a9068a 0x1c8c176889306f2) (w 0x26d448b86cb0f26 0x16943ea8345117e 0x248430e8477123e 0x155a2c8c8a90b2a))))) (q (q (q (q (w 0x12c4b18735126e 0x2b5438c8053009e 0x3e40d8849918ae 0x37ac07e8ad88097) (w 0x16443ea834d0a02 0x12c381890e809f 0x241444988cf0fa6 0x248c17680d90c02)) (q (w 0xd1445f8605009a 0x13449180d9055e 0xbb41a288bf0c0a 0x146a025c04f10ba) (w 0x344c487881f056a 0x12c3fe831f1546 0x1644490804f10ba 0x22fc302804d1246))) (q (q (w 0x248c2c88597068a 0xd1445f8605009a 0x1dc137404b80d2 0x6c715404f90ba) (w 0xf1c4dd817f0142 0x4040d881130232 0x28616d82cb05c2 0x354206ccc7515dd)) (q (w 0xb844a685390f1a 0x35409940fd8192 0x24607a80908267 0xcda176c101195d) (w 0x281c45443458592 0x10ac03b81848a03 0xd7c3ea84e90ed6 0x3ac121418580c6)))) (q (q (q (w 0x363438d89a88487 0x12c43c88bf09aa 0xe6c18b8bb28a37 0x105436288930226) (w 0x146c02588791b1a 0x337c48f89050932 0x694025887909a6 0x38443bc8e928a37)) (q (w 0xa43fe851b1242 0x207c06480e5005e 0x136431f40298486 0xc0441f451b86aa) (w 0x18c43c9870105c2 0x12c43c85330b36 0x245c10481108603 0x134c3b580c90602))) (q (q (w 0xa4078851b1242 0x207c02588790202 0xcea014c0690486 0x59445f42438736) (w 0x2484295896d0cde 0x253438e878d07fe 0x21e415881f705c2 0x207c064883f0096)) (q (w 0x13e44a0430181c2 0x12c43c82c709f3 0xef61de83fe8a37 0xd2c2abc66f0c7d) (w 0x164478388be8b23 0x7dc170894d0e3a 0x247c1de8921107e 0x207c18088930a36))))))) (q (q (q (q (q (q (w 0x324025887901c2 0x1352180c02910ba 0x164445f81b116d2 0x164602588790c0a) (w 0x128c08081b11289 0xb840fb883e8b2b 0x128c30387810e02 0x1ff42c8891f0202)) (q (w 0x324025887910ba 0x86a2c8c0290602 0x18ac49185610cd2 0x207c3c6834914da) (w 0xef448f894d117e 0x1f4c28d89550a1a 0x1ff406488f1119e 0x164449085a10602))) (q (q (w 0x12c43c802910ba 0xc5c6a38a268437 0x79448243bd923e 0x6942698d8d0d8a) (w 0x3cc1de8349103e 0x143445f8317144e 0x32447888cf0fa6 0x164449083010ffa)) (q (w 0x12c43c802910ba 0x79648f821b1126 0x25043bb85ed19c1 0x16840f284a30c0e) (w 0xc043fe85911242 0x21e4080802910ba 0x21e2014c0c90096 0xb24064804b09f2)))) (q (q (q (w 0x12c43c80291152 0x86e52d892083cb 0x13544d4895d1a05 0x102c2a24301917e) (w 0x2b7c4de8abc877b 0x143615c8c5689f3 0x264c491451b89aa 0x1d5c62584f109ee)) (q (w 0x105416d88930dfe 0x15860258879034a 0x2cf22c8cc771245 0x300c28a84f30b86) (w 0x1cd44d987570f4e 0x1e1c3c883910352 0x2b7c1fd80dd097a 0x13dc311810109a6))) (q (q (w 0x31dc40f89230436 0x21e446787d301c2 0xef401488a90096 0x105206ec1e5123e) (w 0x248c746881f034a 0x19bc60c889317d6 0x6a6257804b10f2 0x1b2c2c789e3122d)) (q (w 0x25d44a6878d0c56 0x1ff40d489210c3a 0x324025887901ba 0x79448f80291152) (w 0x133206ec3bd11c2 0x12c43c87fd170e 0x86e26985d68353 0x1a3c07081ab103d))))) (q (q (q (q (w 0x248c41f82b90352 0x21e406e88bf009a 0xa445480c90096 0x37648281e5123e) (w 0x1ff40d4c4991209 0x794305891e8723 0x21dec0dd0926 0x24821fdc66f0cc2)) (q (w 0x38440f83fb0436 0x142c02588790202 0x247c01488a90192 0x3741c883bd03ca) (w 0x37618b8c508053 0xf941ef82c10739 0x86e1b08b9083cb 0x312c2648183139d))) (q (q (w 0xe4615683c1155a 0xdf41bd8237140d 0xef62998dae846f 0x27021e0c9cd1559) (w 0x28e42a244cd8642 0x12cc41f856b122e 0xa623b891f0052 0xef448b84030a89)) (q (w 0xa423b891f0812 0x6bc0cf8c6a8053 0x24bc62584cf0992 0x300c3c8875709ee) (w 0x102630b87871366 0x21722cbc61311c1 0x22a42c785a1030a 0x1ddc4b78a070c62)))) (q (q (q (w 0x128c66f8607103e 0x21e401484c70202 0x163c0c245a58096 0x131c50386311152) (w 0x60c1488462830b 0xb640288abd0a2a 0x1a5c3ab8dbd05fe 0x1e4c3c889630e02)) (q (w 0xb1c07c81850f0e 0x1f4c1af80dd1126 0x40447888cf0faa 0x12c43c8029098e) (w 0x14623285a5123e 0x18c42048be91245 0x1f4c028885d0b42 0x241401484c7119e))) (q (q (w 0x184c470850b034e 0x2af2028c5a5123e 0x34c0d28d8d0ea6 0x184c4708051103e) (w 0xa426385a5123e 0xf02028c04b10f2 0x184c15c88e1034e 0x131c285891f09aa)) (q (w 0x14445f81b10052 0x25bc66c807481bb 0x26ec57e8777055a 0x128c303850309c6) (w 0x14445f81b101ba 0x21e401484c70202 0x13ac01440518096 0x238206ec0511242)))))) (q (q (q (q (q (w 0x22a425782c90ac2 0x10544498c891832 0x12c43c80d30212 0x248406e881f034a) (w 0x247c482849900a2 0x37941cd8d748307 0xb2444988a90696 0x60c2518941058e)) (q (w 0x21e406e881f01a6 0x2484273842b0096 0x21e2028c02900a2 0x165a0c1c04b0862) (w 0x22fc0c1891f0602 0x37440f80d300a2 0x3552028c04b10f2 0x301463240dd86c2))) (q (q (w 0x30e44708185957a 0x131c0258879034a 0xa42be883f0052 0x21e4069857c8603) (w 0xc04034434b8096 0x1124255850080d3 0xc9c49184e912de 0x2bf440f8777117e)) (q (w 0x128c66f86070b4a 0xa42638101123e 0xc0602588790212 0x1441808c390a89) (w 0xca2028c0691242 0x2412034c32d0486 0xd245fc4301813a 0x3cc08981a5103e)))) (q (q (q (w 0x224c18b839b144e 0x22a43c9870112aa 0x36342eb8b0b0d8a 0x19bc33489211246) (w 0x131c0258879123e 0x532089c0510052 0x87440f8137034a 0x224c454863709d6)) (q (w 0xb1c16489210db2 0x181c4a085a50f02 0x12c43c81010226 0x44e0288029098e) (w 0x248c01484c70601 0x8764978904829b 0xc0601484c711c2 0x13dc0a884bd0f4d))) (q (q (w 0x42c180840b120a 0x1d5c0a681af033e 0x2c2c3c387910e6a 0x169448f86691246) (w 0x404089834b1242 0xa4263804b10f2 0x186c397410b80a2 0x31c42cf85930c5a)) (q (w 0x24fc4b789210c62 0x146c491871b0cc2 0x1f4c302804d09aa 0x12c43c88f1119e) (w 0x44e0288029098e 0x247c33d81830af9 0xa428588bf0226 0x6a4085405180a2))))) (q (q (q (q (w 0xfec4b5405180a2 0x12c43c81010a16 0x44e31183ea8217 0x1443fe83fb1995) (w 0x4042858477123e 0x224a0a6c04b10f2 0x1443fe818397be 0x22fa0cfc477123e)) (q (w 0xfac4918ef518ee 0x1c044bf82d9033e 0x258c38689b30e46 0x18742eb87870f26) (w 0xb240a68921140e 0x40446787d31152 0xa4263804b10f2 0x247c41f80510ffa))) (q (q (w 0x1d5c10e419f88ee 0x23844918b0b0f22 0xb640f789ed18ee 0x1443fe8029098e) (w 0x12c43c8477123e 0x6a649083bd122e 0x25343c68b0b0b21 0xa426389210352)) (q (w 0x1443fe8477123e 0x1443fe83210216 0x21e41638477123e 0x262c65c410b8096) (w 0x3c9c38d893f12de 0x9fa0d4c5930b3e 0x9bc1a982550422 0x163c2d0885d009e)))) (q (q (q (w 0x19c42e404f8856 0x1c0411a897f06ee 0x13a402786310f26 0x20fc01484c70faa) (w 0x1ff425982c7033e 0x21e423b891f00a2 0x24841de89170096 0x13e08588bf029a)) (q (w 0x207c0d581a91811 0x1f4c0a68921009e 0x12c43c88f1119e 0x22fc15c8029098e) (w 0x247c0c1883f0216 0xa602887fd08ee 0x12e0148c45121d 0x243c33986670a69))) (q (q (w 0xa602586050052 0x14aa025c98b0e5d 0x1502014c83f0052 0x24fc025404f81ca) (w 0x12e6588cb51c2e 0x8d45da87930e36 0x39618a8de280a3 0x42e3ea80451c75)) (q (w 0x83c760414d8ab6 0x67e2a887d48307 0x67a0d4c43f08e5 0x10e02280430aca) (w 0x106a0cfc6690c15 0x22c022803f095e 0x24b201fc14d0fb2 0x152c01440458a86))))))))) (q (q (q (q (q (q (q (q (w 0x83e2a880288117 0xa210ec54d0051 0x1734014426f8a9e 0xc9e2e780288603) (w 0xa2116c22d0051 0x2cc4014422f845e 0xd2e5ec80288653 0xa21cdca770051)) (q (w 0x2dbc01443bd97ee 0x1026629802887f7 0xa220acb530051 0x3b3401440b98172) (w 0x10c675b80288837 0xa221fc5490051 0x3a0c01444499c82 0x11ce5fa802888c7))) (q (q (w 0xa223bce770051 0x2fcc01444ab9db2 0x36e06d8028897b 0xa226ac54309f5) (w 0x150c05f407180e2 0xa65be8028817f 0x1f6227dc5f30099 0x30e43a74501829a)) (q (w 0x1343b186670086 0x1d64280814d13ce 0x1404538800d0022 0x15743a7403f807e) (w 0x44006810b007e 0x4630b8090801b 0x30d2009c00d0025 0xe4537403f81a6)))) (q (q (q (w 0x2461fc80bc8087 0x2e74186837b0111 0xb640f987231282 0x40430387810e02) (w 0xacc75c40898592 0x109a044c1010112 0x25a05ec9f509a6 0x341ce4097801a)) (q (w 0x53600686d68217 0xe8a186c00d1495 0x343e4437b801a 0xe8e0068ac0873b) (w 0x30b21cdc00d0735 0x345bb43f9801a 0x140600688a0884f 0x26d228dc00d14fd))) (q (q (w 0x34692452b801a 0x6fe00681be8a6b 0x19fa2a0c00d13a9 0x340334543801a) (w 0x15160068cf480cf 0x266a2a4c00d1c71 0x340f2454b801a 0x13e223804e801b)) (q (w 0x7962f9878914d9 0x276212bc4f704ad 0xc1a2a6c25100c6 0x153e116834b1606) (w 0x1cc4379843704d9 0x7dc4bf8da10dfa 0x31c22a8c8cb11d6 0x206c3e289a913de))))) (q (q (q (q (w 0xec42a8885900ce 0x1fe403682b90646 0xb543e588cb11d6 0x18c426085ed196a) (w 0x1306315861d1156 0x1c045a0898b1e01 0xf2c6dc872e8aa3 0x1e4c65a8cb11c2e)) (q (w 0x1441c183810aa2 0x15d461c88dc80a3 0x15f655785619076 0x174a2c8c5a913c5) (w 0x2cdc2b0459381f2 0x1586302857d009a 0x15403586a30d39 0xdf40cd83c680d7))) (q (q (w 0x15f600089968337 0x24422b0c56102b5 0x35d473345978ae6 0x16de2b5883a8b4b) (w 0x2b2188c3111d65 0x157c41d40ad81ba 0x11cc1948e9c8b73 0x16e45ac8d110653)) (q (w 0x22ec18e86108b7f 0x16fc3028915009a 0x170e2a589ca8b7f 0x16dc48645bf8b7e) (w 0xc7c55c45b78b7e 0x18608180608b7f 0x24fc2e2c97f1075 0x172e16388590e0a)))) (q (q (q (w 0xc843fc8dbd1201 0x158430b864c8b9b 0x87c10e85c10202 0x173e1638a95088a) (w 0x173c48a85cd17d1 0x1bdc4d989111076 0x21642e582c70b8a 0x253438e892b1176)) (q (w 0x7416388590b8a 0x245463b88ba8b8b 0x1444c08f0e8b97 0x29b414685cb0706) (w 0x1c743c6826904da 0xac437e894d0de6 0x1f2c41d81f715f2 0x16842e288eb1196))) (q (q (w 0x56c084856110b2 0x172e0fb883a8b8b 0x23740378d951871 0x29b441d82b10aea) (w 0xb644a6871d0f1a 0x23ac46587cb0b96 0x1fe42b085a1058e 0x21642e2801d1222)) (q (w 0x171610f820e80df 0x10ee220843b0839 0x8fa220cca91589 0x394c48842918522) (w 0x3d434d45cb803a 0x1c0435b892b1e1e 0x7dc26087930e46 0xc5c41d82b50cee)))))) (q (q (q (q (q (w 0x1f2c30586111ce2 0x1fe431388eb1196 0x15842d0888f1222 0x25bc61f897e8983) (w 0x742e584c08b9b 0x223c5ef806f10b2 0xc2200ec15b00de 0x16dc2cb406f86f6)) (q (w 0x16dc0ad44c190ea 0x27b4597459790ea 0x7443a85b71222 0x21d42db89110852) (w 0x16dc4888efd003a 0xbc200ec01d10ea 0x16ac13f4429861e 0x258c3d145cb84aa))) (q (q (w 0x11c6238801c8b9f 0x258c38689b307d5 0x281c2eb8a6b0f0e 0xfae164861d0202) (w 0x6ec28083a31aed 0x8442e54501868e 0x1dc3b0856b121a 0x18c1a9878509fe)) (q (w 0x3bd41e688a50332 0x14440d8273003a 0x232c3e5883b0ac2 0x172c3b0405191d6) (w 0xd4c23884ff00ee 0x39644864273803a 0x24fc562897b03de 0x130441d80510e36)))) (q (q (q (w 0x131c27f40519076 0x13061e68b0b0332 0x1972025c96f0095 0x12cc07b84c50c12) (w 0xec400e80671abe 0x26a45ef87f881ef 0x3dc40d804b0e36 0x16dc0268875122a)) (q (w 0x232c3e5815b0c0a 0x223c41d856111d6 0x1e4c1e540f780a2 0x1c6c5cd819b0aa2) (w 0x206c2cb804b8096 0x20ec47588cb0f96 0x56e2b080f7114a 0x360448a811b1219))) (q (q (w 0x1320cdc01d001e 0xc6409a44c58ae6 0x394448641358966 0x21d430e82c91802) (w 0x3dc452815b0336 0x158441d8051111e 0x16de72d89568aa3 0x24342a887930e02)) (q (w 0x66c43a82c91802 0x3dc452861d02b6 0x20ec2b08051111e 0x30042db890c80a3) (w 0x158441d861d0592 0x163c4f18ae481ef 0x243472a80f682b7 0x20ec30e82c91802))))) (q (q (q (q (w 0x140413940f78ac2 0x7423880770422 0x9ce1fc845e8337 0x2294028819b1175) (w 0x56c53640f781ee 0x39c44aa894d0f1a 0x34c13984151b96 0x15cc48884cd0ff2)) (q (w 0x158441d80f71036 0x16e402888bb003a 0x351406d401d8c8a 0x36543058c3916ea) (w 0x243400e85731222 0x22ec41d85b90ad6 0x376200ec59700a2 0xe340c9405181de))) (q (q (w 0x3de0ca87ee81b7 0x430384a3164a 0x200a0adc01d0202 0x129a0c9ccdf19f2) (w 0x205462b87a501fe 0x1f8c2518afd0992 0x20444b78a6d003a 0x25bc0c9880f104a)) (q (w 0x743c087770e46 0x56e0ad81010002 0xb2c06a8cb512a1 0x1eec45a807b05c2) (w 0x1fbc203801d1162 0x159c29d88bc8327 0x64c0f78a6d0b1e 0x2bf453684c9086a)))) (q (q (q (w 0x25bc3c087010946 0x743f78d730eee 0x64e0808001118a 0x2bf41c48e1f14d9) (w 0x1ddc4b789bb0a06 0x2e7c3c086971746 0x404303877f0eae 0xae442284a30362)) (q (w 0x6c408084a31376 0x23520cdc01d0326 0x1dd439a819b1a6a 0x7408084a30c0e) (w 0x25bc07f8ab08337 0x1ddc26484cf0e46 0x9ce3038afd0f02 0x1e843f8801d1262))) (q (q (w 0x1d2c23043898fea 0x6cc4d9896f15e2 0x1ddc26484cf0a1e 0x181c57e89bb0eea) (w 0x740808389132e 0xe263fa87a10fe2 0x8440a682a70d65 0x18c2c780130982)) (q (w 0x1fac3f68a6d06a6 0x341c391896f0ff6 0x1e043bb816103f2 0x1fc400e81010c0e) (w 0xe243f387f50f42 0x64c0cd8803132e 0x536080800102b6 0xbb20adc1010af9))))))) (q (q (q (q (q (q (w 0x31cc2978d8903fe 0x1f9c15989cf0d12 0xa1c26384d114f2 0x2e9c0b280ff029e) (w 0x18140d58ced019e 0x1dd40a6880100e2 0x1e0436c87010e46 0x341c3f6877f0eae)) (q (w 0x1fd4401815b0c0e 0x400e87f10f42 0x3b243f140718202 0x181c68387ed00e2) (w 0x1e843fa880302b6 0x430287f11002 0x1c600e814d0202 0x28406a818f197d))) (q (q (w 0x1a5c5d187010e46 0x1dfc3ab8b9f0f02 0x128c4dd82b30c0e 0x212a067c1010362) (w 0x6c471086051d92 0x128c30387810e46 0x3b5c00e810100e2 0x33a0a7c4eb0c0a)) (q (w 0x26ec14382651a6a 0x1cd40a780ff12f2 0x1a5c5d187230eea 0x1dfc3ab8b9f0f02) (w 0x128c0d881010c0e 0x720a7c01d00e2 0x218a0adc0710b2a 0x53c275815b1dae)))) (q (q (q (w 0x15cc421414f8c0a 0x53e0a6814f02b7 0x110a067c0cf04c9 0x33a0b0c82311a6) (w 0x1d5c5cf86971746 0x25e414380ff0efe 0x26ec30387810e46 0x33e08081b10946)) (q (w 0x382c53c8b0f1c45 0x110c40680cf100e 0x53c0b08e210c0a 0x2e8c3bf8757173e) (w 0xddc0a681b10d2e 0x181c3c0872312f2 0x7408080710946 0x181c3ba87351a6a))) (q (q (w 0x7403884a30202 0x235406980a0819f 0x2e7c0a780cf104a 0x1c0434b87571746) (w 0x181c3c0877f0e46 0x7403881b10946 0x106468440718202 0x28c14a8a00819f)) (q (w 0x33c02184f71492 0x25542f682cb0036 0x6944a0811905c2 0x40401f8c1101a6) (w 0x1a5c3ba89b30946 0x1c04203877f0eae 0x226a00dcd730f02 0x18144a082c91ad2))))) (q (q (q (q (w 0x6c40784eb0946 0x1fbc46287bb1162 0x740808001116a 0xfe0a680711186) (w 0x181416b867904b1 0x23146b987810e02 0x7408080010fde 0xfc0a680711186)) (q (w 0x6c580880e807f 0x230c45a87bb1162 0x1c43f788c5029a 0x10e0808001003a) (w 0x28e45b8e470b31 0x28c2d486790c75 0xdac4268201117a 0x13ac01f82d90086))) (q (q (w 0x22d4302801b101e 0x53446188b10f76 0x23146b987810e02 0x400e80710fde) (w 0xc2c054401b8202 0x10e2578c5c807f 0x6c460803f807e 0x28e1c684bc80e3)) (q (w 0x230433b8c390465 0x14e2067c0710036 0x351420a85ab04b6 0x105c61c884d017e) (w 0x230406788bd0cee 0x1c641780710036 0x2fe0268c39124d 0x13405f855d11cd)))) (q (q (q (w 0x278a05fc0710036 0x155448e40cf9d3e 0x239c05f86771d46 0x6c038804d0aba) (w 0x351420d84aa817f 0x12bc47340ff9d46 0x8042ce8569042e 0x4e438d893f0ebe)) (q (w 0x4e41028d0e8273 0x200c07f814d923a 0x249c009892909d6 0x161c29c414f809a) (w 0x35140b0c08b082a 0x5340c7cea307fa 0x200c00e84eb029e 0x249c05f81010002))) (q (q (w 0x6c038804d1252 0x21140fe8aa6829b 0x4a0a7c82501a6 0x53c48e80ff031e) (w 0x53402688030362 0x2fc0808001003a 0x6c038804d1252 0x13ac09c886281ff)) (q (w 0x4e60d8814f1cbe 0x247420a85a909c9 0x30e46a2860b0272 0x74401892901fe) (w 0x13449381010002 0x605f801b00e2 0x239a05fc5751089 0x351207fc0bf0786)))))) (q (q (q (q (q (w 0x189c07f41399872 0x1c402689270002 0x2fc473401b8036 0x3fe2d6844880e3) (w 0x35434f805702e9 0x2842fc8391196e 0x1ddc4b789bb0a06 0x1d5c5cf86971746)) (q (w 0x132426781b10efe 0x181c3c0872308b6 0x23a202bc1010946 0x198400d414d8912) (w 0x312400e401b8cde 0x5d602688b4829f 0x23f20c7c60b11e9 0x23d4333867302ea))) (q (q (w 0x64e07c848e82eb 0x22d20cdcd650039 0xadc0d888fd0cd2 0x1ce43a8879b173e) (w 0x18140ba801d0e6a 0x1834336800083f3 0x235a000cd0b1566 0x198462f82178aea)) (q (w 0x22d402688fd106a 0x20d2119c6050642 0x18c2a242598ad6 0x22ac29d853910a6) (w 0x3bd42c785a1102a 0x1ac438e85e71e4e 0x114c22686fd129a 0x96e41a82b90c0a)))) (q (q (q (w 0x18c0b680770e85 0x66440a85dd098e 0x25bc1e68f270c62 0x22ac3b687670e46) (w 0x14ec2c78a910bce 0xb64064885303de 0xae412d895512fe 0x9644768cdd003a)) (q (w 0x23f411988f90966 0x222445a82c7009a 0x114c22683190642 0x8ce4e088350c0a) (w 0x122212dc4b50039 0x11d447481a703f2 0x5d400d8451089e 0x8cc3fa860d0c0a))) (q (q (w 0x34644f141a78202 0x1c7c46b88ed0d62 0xae42868c8b0ad6 0x1144229844d116a) (w 0x8cc3fa801d106a 0x64a132c60502ea 0x1e7435a88e90932 0xc5c47e88891a66)) (q (w 0x6c47c82650cd2 0x113c0808175003a 0x1fd4302845108a6 0x85a00dc1a70466) (w 0x6e41a801b1872 0x5320bac49b11d1 0x40430387750e6a 0x6c47a8451089e))))) (q (q (q (q (w 0x53600d88f502ea 0x23b400d856711e9 0x64e2d78b8282eb 0x5d40a680cf11ad) (w 0x33c2c88174819f 0xe72067c14d11ae 0x720a6c093011a 0x19c400e41758952)) (q (w 0x85e333801c834f 0x72119c66d0039 0x19ac00e41cf839e 0xa56339801c84cb) (w 0x7215bc6630039 0x137400e42d78972 0xe26256801c85db 0x720e6c1cd0039))) (q (q (w 0x137c00e41c98392 0xe76235801c8723 0x721e1c4e10039 0x141400e444989b6) (w 0x114e28f801c889b 0x72235c46f0039 0x148400e446d88da 0x11c625b801c88df)) (q (w 0x720eac1d50039 0x6f400e41c38386 0x75e0eb801c837b 0x7224dc5290039) (w 0x148c00e44a78a4a 0x76293801c8953 0x19ea255c50b0a0d 0x142c33c44ad8a16)))) (q (q (q (w 0x12de28584ee896b 0x19d20ecc50b03b1 0x142c33b44b98a16 0x13062fe858a897b) (w 0x542000c6270001 0x180c01a41518bf6 0x5f6311817c806b 0x1052095c6230255)) (q (w 0x17f408944db8cd2 0x11c40ea849a8227 0x137e2b9883489bb 0x23b2270c2ed0c7d) (w 0x21ba12cc54304b2 0x20d2067c259019e 0x33c12cc8d70aea 0x6c26f88f4819f))) (q (q (w 0x21bc2a1825889df 0x30e446b450189de 0x23b42b3856911ea 0x150c46b45018a02) (w 0x22d402d88fc8a0b 0x33c47a8295042e 0x16c2b8850480b7 0x2efc277886f0a02)) (q (w 0x21c042807f0ace 0x16c2128423083e 0x2d64444405b8a02 0xe5c00d886f0c06) (w 0x107c043808500fe 0x23d425784250846 0x2d64437407f89be 0x137c47a84af0036)))))))) (q (q (q (q (q (q (w 0x123c0fc818e810b 0x113c042888901f2 0x23d425780cf08a2 0x23a424c807f09be) (w 0x2aa4201405b80b6 0x16c64887f480ff 0x137c47a801b10de 0x1cc162401b84b2)) (q (w 0x1b3c129829704fe 0xf941d283a280b7 0x514078408587be 0x33e04982c2810f) (w 0x2a12078c5711065 0x6c344418f8036 0x94e00d872e83f3 0x1a3212cc01b0d55))) (q (q (w 0x6c39242978036 0xb1600d87308587 0x2eb21d2c01b139d 0x6c0bc43e58036) (w 0x107e00d8cc882f3 0x32fa211c01b190d 0x6c08744258036 0x113e00d8cd4821f)) (q (w 0x6da228c01b1aad 0x6c78041b78036 0x13be00d8d0689bf 0x37a20dac01b0369) (w 0x6c29645018036 0x141e00d8c728a0b 0x35a285c01b12b5 0x6c13140d78036)))) (q (q (q (w 0x143e00d8d9c84c7 0x118228fc01b1771 0x6c58344618036 0x148e00d89508a43) (w 0x61a168c01b05a1 0x6c1e541878036 0x62600d81888797 0x362050c01b0141)) (q (w 0x6c11b40d98036 0x22600d8088846f 0x110a008c01b0021 0x6c1e844438036) (w 0x12e00d804a87a3 0x17e2139c01b04e5 0x1824272401b8036 0x1a0c0fc44e58616))) (q (q (w 0x139635c84e48a4b 0xae415a806d10c5 0x8cc3054527809a 0x3a4417685528a53) (w 0x14be12d860a8a5b 0x8e41786050045 0xbc2030c08d00c1 0x33fa046c0e70a96)) (q (w 0x15122a8c3f10722 0x134c535456183d2 0x162e15b84e08afb 0x70e0e181d7012d) (w 0xde40ebcab51769 0x113432e4597859e 0xdf461043b98772 0x16666a2808a86fb))))) (q (q (q (q (w 0xcea2cec1910955 0xb446b645a98216 0x7360e680968b6f 0x77c28f80210d05) (w 0x255c4ba84070506 0x1c0419983c5078e 0x1dd43c0870d0e46 0xbb431d42838592)) (q (w 0x147e16b86108667 0x2b722dcc7891295 0x293a2e8c379059e 0x37dc42245d98ae2) (w 0x1c042ec85b110c6 0x40424986070f02 0x249c66f892901a6 0x40456743998732))) (q (q (w 0x36dc27f87628bb3 0xc7c06f45dd86ca 0x6c40d58803104a 0xc7c10682f081bf) (w 0x264207dc0fb0ec6 0x3ee18f80fb040e 0x68c41283910bb9 0x66406f80fb1006)) (q (w 0x3ee27488fe81bf 0x280a2e7c0f30b9d 0x22eec1fb01aa 0x83417545e38c12) (w 0x14522f2cb3f0ed2 0x151c13740a7814e 0xbec244821f0802 0x26cc3288a670b82)))) (q (q (q (w 0x125c2fb89630e6a 0x1dd44fa454789ee 0x35ca2a3c5f70a8e 0x125c2fb80f90df6) (w 0x13440da45e989ee 0x145a0dac42f0a2a 0xfec3ba40a7814e 0x156c323849709ee)) (q (w 0x17dc24b86070a8e 0x141c20681b489a3 0x10d46a541b58f4e 0x101439382c3085e) (w 0x12240da80a70ae2 0x134460186210c3e 0x1d5c3588d351e12 0x1dfc3be87351366))) (q (q (w 0x125c2fb86070eea 0xe4c1ca838509ee 0x29e2f4855b0a8e 0x345a0dac4470855) (w 0x8663f687e30432 0x339a206c5e5100d 0x2443728a9b016e 0xcc2e5842b0b66)) (q (w 0x2461a983fd00ee 0x190a05bc46b012d 0x34c34742ed85da 0x10640c7442f8346) (w 0x1226255865e8833 0x2ea2268c4590951 0x25d2283c62306fe 0x1c347108507028e)))))) (q (q (q (q (w 0x1e0438087230eea 0x193c095850e828f 0x1c344d9872309de 0x188c27d87750f02) (w 0xa22277c2c906fe 0xb72283c2d7042e 0x81c00942dd8586 0xd9c3c1450f841a)) (q (w 0x95e24c82568a2b 0x118a184ca110611 0x15d442845178aba 0x157642f8c390a8f) (w 0x3c9a2e5c295131d 0x218c10b84d308ce 0x2132233c85f009a 0x209c23385e5899a))) (q (q (w 0x39c42380c910be 0x343a233c0e1100e 0x10642f88610082 0x179642f804d0bc9) (w 0x35122f4c55f104d 0x353c56245ef8816 0x7bc2c784c70beb 0x17e64f689e31472)) (q (w 0xca42fc85ef10a1 0x15ac424885b0bd2 0x270c4e088470632 0x10423385e510c6) (w 0x1f9c42f84b3104e 0x119c665885e88cf 0xa8c18344678fce 0x17be0cb84aa8bcb)))) (q (w 0x218c2fdc2171cc5 0x180642f884d009a 0x3062309c56b104d 0xa5430546159cc2) (w 0x217c730885f0c02 0xc03 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139104932528181),(3,48522420038801344739023957520084541444),(5,2150098839976533167854894152990724),(6,77378373745328265700417696),(7,140200014946461),(8,63144577096415981166736575117937287174),(9,1327236),(13,119697676230352541602906178),(14,9445732883617782431840),(15,9408974450673028759577),(17,136902083600424),(20,130852958003302),(21,11437445232199628939305),(22,7969822202239789465736),(26,4685909891718998056985),(31,139104932593728),(32,1157519670556688428),(33,136903761854528),(34,15301812327),(36,105564190449728),(37,309504959495711181206230114310),(38,8523808833),(39,1067471872701177989),(40,102816485318789),(42,9740205143287027277828),(43,419248647688464360947454777582931891519513),(45,4787230556315634463286921876758685),(47,83572548509828),(48,65289373785582406743613593),(49,102815948365981),(50,4612231007312975994905),(51,972881985667440797),(52,74960337634153570848030872),(53,188188647669256628425568886788),(54,1148483880039546905),(55,869295895434412176),(56,17047289982),(58,4203861993007592461054597037361256371992076304),(61,4464548944141980303385),(63,1121522214786760807),(66,77378373745326616365867168),(67,810731505810702365),(68,2454389459438440714338481368932358),(69,15973531750),(70,125906430894233),(72,567034573331907164577582973061),(74,103366643687583),(75,11678236816),(78,106390158035981836828803097),(79,89462281723582112904519697),(80,3568538506166380563053765629552914523060600838),(81,15237582629113820569655),(83,572023679639806007),(84,15302393920),(85,1441187618577834029),(86,1153060605781311661),(87,12885729344),(90,1135043460841013357),(91,941362834717261920),(92,9187546012332781256806),(94,37783396506507135588950045),(95,17046683721),(98,864790645331632192),(99,572025880273682477),(103,11879678111),(107,53171270007002193249724695823788646406),(108,435577547887050109217807182445045920972806),(109,1072105645993954110118923034679),(110,1153060608599924909),(111,76775976839324308716658721),(114,77378373745328265633202329),(116,1153058406689931305),(120,13422764072),(122,119997251088368066158075910),(123,105563317854232),(125,1144042963044900990),(126,69218234967719484525551652),(127,9408979017502763098214),(128,974901),(130,10604445847),(131,693304454018111067058216312852),(133,106115691405456),(134,16711630906),(135,163424709428498568361369796612),(136,125905692557461),(137,4259869779082362584854504896625700583462051846),(141,8523653185),(142,136352327344192),(143,103367843486942512965656601),(144,4612122918173140164633),(145,10805747849),(146,1121466134257213464),(147,983017480915911197966488092676),(148,136352327270441),(149,115464000900497403604779055),(152,1148557009912004761),(153,1387137825308352517),(154,9187302795410364596360),(156,17181909191),(158,819721658608042009),(160,8818602117611753029788),(163,13909417024467765731357),(164,77075994711966219140046997),(165,90673421386694209130831914),(166,869297543829512349),(167,16980582496),(168,103367843486943064869093398),(172,76472712416232191306178581),(173,16912449657),(175,9408956453870396514344),(176,1144040212722647142),(177,15705120965),(178,1441205211434975261),(184,96725650673923516201844767),(186,14564270176),(187,1031445275443667077),(188,427414925790639929054189556803002207272983),(189,9482775008696860131486),(190,115464000900497403604779039),(192,15302459432),(193,1058471819668267181),(194,240188175608678257885429604377),(195,7708107968794513469805570184945670),(196,980563363679057028011201675309),(197,83571004481560),(198,869299194237894807),(199,311979932621640291905047756806),(201,139103590523081),(202,83571407069208),(205,136902151168096),(207,140204444418241),(211,141304224292960),(212,114912388055181),(214,855785096552423587),(218,15906717917),(219,237698391407338813264566026246),(222,88521357631584),(223,106114550341785),(224,12080439348),(225,106114550341728),(228,88521223381088),(230,783714856452989024),(231,106113677893728),(232,1062975419295572101),(233,1387141124380270633),(234,106113677860960),(235,3800322047248498573353),(236,7084274890716094791777),(240,125354527105048),(241,140754200330281),(242,572025880273846360),(245,1697926886896181310),(252,1783450743219552262),(258,16979959965),(263,13288915046),(267,141304358969440),(268,5608481266640972120088),(269,1139536614571647149),(270,15973269606),(272,1139547058656444516),(275,1031443075414147224),(276,14647174191377277050914),(278,100616522457190),(279,100617059360870),(280,100067236438181),(281,141304224751712),(282,15975173135896802664489),(283,63140865363456567636623088149843804166),(289,869298094726373546),(290,21103887997607551152179954134307512342),(291,1117018615159627896),(297,1783483732595408962),(299,4686035998007800078361),(300,1765436344710070278),(301,136903761928288),(303,140754468831429),(305,6247232241761881723086555094056966),(306,141304358510688),(309,84628386433217749590450201),(311,130855172620390),(312,71636086715060426458071173),(313,172884214037734623960729943488191921496070),(314,1031445275443699845),(315,66526426497049),(320,109964048203817),(321,7646770497895939762241768792465414),(324,1153058408301519001),(328,89462835157434469720555528),(329,16644866168),(330,141303955857504),(331,1841997538375368710),(332,15301812264),(333,12215214247),(338,83571004612648),(341,5152044032257279179542126351687710),(347,141304359002208),(349,15827941476119320141841),(351,1067479018654507072),(353,1769972933713297474),(354,32040076413534073833144348),(360,15053106174029839482925),(361,7971754532725210340484412470247428),(363,136903761535072),(366,311992929976338370547667189790),(367,4612172439626294001684),(373,846777897163456645),(374,139104060145760),(380,1396149973036613654),(384,140203773485158),(386,1711436584052170797),(388,855785096552390808),(389,1139536614303203392),(390,140200551866512),(392,1031424932129742981),(402,131403183644839),(403,140203772993638),(404,1148543812349902950),(408,139104932602013),(409,140754468831328),(412,584365431650461100515561529484),(418,11585104749883287748634),(421,130854165962854),(438,4612122903329330618397),(439,10872717433),(445,106115691372688),(446,1441205211435065375),(452,14563876960),(453,1117023015084687404),(455,9408956495651838369817),(456,14832345184),(459,32039855021072293331976208),(460,628948501364243721530451927065),(461,869295343665283174),(462,114912724066400),(463,1867897),(465,106114751766686),(466,262470491963644309505084358662),(470,1387210952025743396),(471,6862751811348434706477),(476,1153061704621613152),(477,109963377418294),(478,108863866290278),(480,29319845722921223789608992),(481,139103053652064),(485,7708107968794144530410048858595334),(488,123324453689205225219964973),(498,14462819345579271913478),(501,2576175532481312576006844515188742),(502,112713432015001),(508,15369347237),(509,124826276897700420455694423),(511,1711436584387452957),(513,1121522214787137688),(514,179227241021511),(515,169328347652115),(516,855784545454309478),(518,6936804533562499235868),(519,129758077427876),(520,139103590375581),(521,564561110182453760571430117401),(522,139653681823846),(523,628949711470952176310502662185),(524,381137188077392734601691590458186976591878),(525,108863933407334),(527,53171270007002193249724695823788670982),(529,188180789725234124029280960516),(530,51176616607988650182734148460234194948),(531,77380439803183068995756192),(532,869295345544495252),(533,1917132),(535,2398342471100536168473),(536,74960411407617964070862950),(537,125907571892405),(541,995414278663643272),(543,77077212251122128661954662),(544,1387234592800825397),(545,2576165627752072500370512789315590),(546,1396149973036736550),(548,14832738400),(550,140202699120736),(551,119697676230361338300080194),(552,980545228758551464768329465862),(553,122610379268192),(554,123615100264523036400721926),(555,2576170582233198251804808091779078),(556,17047478430),(557,175928370536465),(559,129207985610916),(560,2576128490155725788161253572739078),(561,828762947690102886),(563,94566053412888),(565,114912455172192),(566,114912723607648),(567,141302076940384),(568,119310501748832),(569,108863866314854),(570,16711753912),(571,13423132774),(577,129757741818073),(579,1387138925356883993),(580,1148548759615160417),(589,9445723876418527690848),(594,109961364316249),(595,9445732885817342558304),(596,8191345279406278180960),(597,14966571105),(598,1157563659343888481),(602,1157564758855516257),(603,1135028615823720545),(604,1157564759124410465),(606,1157564759123951713),(608,1720444882952609847),(610,8523358249),(613,1062975416341700632),(614,16711688345),(616,76774907085813264256581728),(618,702618171617910812),(620,77682819084258487620018294),(621,9482747978850074370150),(622,77379369959587935748825184),(623,14610114065644726231046),(624,140754468438112),(625,4464643538976615112721),(626,9335174023511216169024),(630,1139536613564973213),(631,7646782877296332602530418688983046),(633,103367511445551387431854150),(636,309514329667000428255363964953),(637,8523800641),(638,131407411978404),(639,8117414164280642871429),(640,15089873537195483340806),(641,4464643543924417740825),(642,30529029805961730265759748),(643,1148554806459310176),(644,139654017663150),(645,4237577169921632248848063414657918930960883718),(646,1441205211434917913),(647,12148121765),(649,14020088505352818663457),(650,851279846986522748),(651,828762947690102857),(653,97318457319579),(655,136901546942560),(656,1072086601833347573243160272902),(657,262470491963644302907209203716),(658,163421989087109479419942584324),(659,774685110967869465),(660,139104932790368),(661,136904567070873),(662,140754468773984),(663,140754200109152),(664,2150187987981889525463080228667396),(666,12148031637),(667,140754468855996),(672,125906699329684),(673,15369576629),(674,13221798050),(675,109962705862697),(676,95668317429913),(677,15369412773),(678,103366643785891),(679,945841807353975290509101285478),(680,1031434826123780192),(681,1153060608197492940),(683,1139547609687924924),(686,1153016070660259881),(688,13221847205),(689,125355868651561),(701,1135037413930541228),(702,38388006895661207953637405),(704,1148554807667597493),(706,8744328716818601181272),(709,140204712624224),(712,139103993372873),(713,11437553330685313736729),(714,4464548950739251470361),(715,463906499706937385),(716,15973548134),(718,14966546529),(721,1391648022005620768),(722,9335119975917507018939),(724,869298094726267024),(731,1010273924621856611163716468781),(732,4612231018860734251067),(735,136901815607449),(737,15369707701),(738,13288390695),(739,4612235516959917588512),(740,38388006895661207014055961),(741,136902150922336),(742,126041880452183827153264681),(743,1860069663393112117),(744,3210026235240525332505),(745,1396185707433091094),(746,572025876515315760),(747,563000534916046868),(748,1396146124611698710),(750,11363442076524398977029),(752,208915733127217),(753,1157564209167015989),(754,1076464776895717551),(756,11543568428),(757,15237406969484752117785),(759,14966841441),(760,1544801750317023282),(762,4612172457768370216996),(764,69218973071682260129210421),(765,17114800224),(767,36573252963067569612496921),(768,94566053838892),(777,11543552044),(778,1153058406758015072),(791,1139531665762648237),(800,97020909241572704186195990),(830,2028404381750012634529708617285636),(832,1825580282690812405835944039596036),(837,1139541011543195688),(839,2398342471100536193044),(841,3481897),(843,3547417),(844,4612140935320965455897),(847,3252489),(850,125907236135076),(852,16644276252),(854,1860053724232704050),(856,3481969),(859,3547437),(860,1139541013222129728),(861,3252501),(867,3449113),(868,3514649),(869,208915598884965),(870,125356405588009),(871,1058441031329284259),(873,3350811),(877,119988322805682997972582406),(879,3252517),(883,3547433),(884,3219755),(887,3416365),(889,3481901),(890,905319193217540233),(892,37783396389402547207905321),(896,3547445),(899,1148554808674230453),(901,3547447),(902,3383611),(913,3547457),(917,262472608100405034159400132612),(918,309521886043776935682948923472),(921,1711436586065600541),(922,3383639),(924,3449175),(926,10872717379),(928,13355991172),(933,208915598762029),(935,109962035494984),(939,3514721),(940,10872717352),(945,139648849444990),(946,125355198283876),(951,4612235522459690565682),(952,10872717398),(953,89070643478552),(965,93697912764126968506892313),(971,8671001142324062691491),(977,1396149973036736534),(998,125352715067432),(1000,1148557009912373468),(1051,15705145384),(1080,1067479017849200692),(1103,109963646017594),(1109,12483231802),(1115,128656552230976),(1149,16643981413),(1151,139653681873022),(1173,175926223028269),(1175,12987079838376689066057),(1176,83571004678233),(1177,106389051204313617468227613),(1179,12618009843965538787359),(1180,12618009843414642122777),(1183,3416373),(1184,544983936980631572),(1186,4464643538976615276576),(1189,208915598770235),(1190,3449141),(1194,169328482099220),(1195,169328750534692),(1196,125907840114851),(1201,3383607),(1203,140754199961781),(1206,140754199961753),(1207,3416445),(1208,3121473),(1210,169328750534676),(1211,3121461),(1212,1441205211435089945),(1213,1387164214258737193),(1215,1387137825644060713),(1217,208922041360492),(1218,842272647127736468),(1219,103366241058973),(1221,119997251088368065889673222),(1222,1860053724232958002),(1224,101167217803417),(1232,1139547061073256568),(1234,3137847),(1235,1139536612423999645),(1236,1441187617638162457),(1238,129757741818020),(1240,3449209),(1241,3383679),(1245,4464643538976615301152),(1248,16711614617),(1249,16711590041),(1251,209461327560736),(1253,15369707684),(1260,103366643761308),(1261,1153058408301519029),(1263,833265447134494760),(1264,9482437169997410730036),(1265,15839568073),(1267,105563988983872),(1268,1139547609419489464),(1269,1031430429889437869),(1270,15369576612),(1273,136350314561656),(1275,136902688047257),(1281,1387138925356941332),(1283,208915598639163),(1285,11806208973589176516640),(1286,2398315446753187594260),(1292,1116992225001382008),(1293,846776247359135892),(1294,1139510223138218132),(1296,139654017687726),(1298,140204713124056),(1299,869297544769233046),(1301,4686036004055584038967),(1302,1116981778298609784),(1303,12986944727088527310875),(1308,1031445275444060308),(1310,6085460710890110692861538700902412),(1311,7416311779893550694536),(1312,1148521271623278762),(1314,1153060607593242781),(1315,140754468429981),(1318,170428463505415),(1319,1144044063093145672),(1320,1148557009912299708),(1323,11585104753182225391642),(1324,15369576557),(1325,139104932602009),(1326,846779546565075101),(1327,208915598639155),(1328,1387208744345378836),(1329,206716306989096),(1330,9150611980239077974053),(1334,208915733127276),(1337,169883070341228),(1338,1441221704109449264),(1341,206716709838936),(1342,1144044063093145641),(1349,37783433354953237272592409),(1352,4612172442925231693872),(1353,562985691509088301),(1358,2398355982999265452057),(1360,9335174027361385980077),(1362,84628386370159656615223316),(1364,1630311),(1366,12986944727638820331552),(1367,1157562001888608352),(1371,103366442524829),(1374,12986944727637813362713),(1375,106389051208817216625811481),(1377,11437373172956055093273),(1378,169328482099236),(1384,26598323611591230288461832),(1385,70729171052472615723876506),(1386,26598766324441800062976008),(1387,1121500773102297238),(1388,842272647731773588),(1389,2398355982999265525792),(1391,1711436584387567645),(1395,17047142519),(1396,1143983581094944841),(1397,84628054391824420939399176),(1401,4612231004565740625940),(1402,131403183644834),(1404,1387138925357015081),(1405,4612235524110300184664),(1406,572025880273715288),(1407,125347882704933),(1410,103366643761215),(1415,1058450378654703789),(1416,1058450378587480221),(1420,855787295844180131),(1423,138553766936617),(1424,14647012061241271173124),(1427,12483076154),(1428,136354743648297),(1429,12215083159),(1430,13904122818233013486354436),(1434,26598766346968594762637317),(1437,1441187619047579689),(1438,262472608100405034160608231430),(1439,846777897163530403),(1442,1157564209166270528),(1443,136352864600105),(1445,1139541012684046376),(1446,1638503),(1450,1121499673590669476),(1451,572013781484757033),(1452,136903694672053),(1453,762647837003685480734055014420),(1458,1139541013222031412),(1460,2398315445104255696916),(1464,4685765761137155219481),(1465,1261056275853246471),(1466,140754200043703),(1468,2398315447853504561184),(1469,1139539913710731452),(1472,9150485846458861035529),(1473,129757741686985),(1477,1135006622973657132),(1482,1720444884563222575),(1484,1121521663688777769),(1485,1441187618846269481),(1486,1441187618846138393),(1489,1261056276323049479),(1495,105564659392553),(1498,175926223028265),(1505,125906229436460),(1506,869298644078395420),(1509,1441187617638129681),(1515,139654620758057),(1517,1391679362986172466),(1519,16711606425),(1525,4685909891718796730393),(1526,1121496924677243028),(1527,129757741490339),(1533,169882935853115),(1535,4612235516959112183844),(1537,14093884496544365551703),(1538,2892057),(1540,4612172457769041264672),(1544,1387141124380139545),(1545,84628054184646193965113349),(1549,128654404575399),(1551,176480005865580),(1553,1441205211435032607),(1554,869299194237894814),(1555,1135009372893569078),(1563,125907571744931),(1564,17181909193),(1565,175926222757905),(1567,208915598770227),(1568,99516875636776),(1573,12986944728738331959328),(1575,1445722006745423892),(1578,837736057117556761),(1579,1441205211434975257),(1582,13423345728),(1583,140754200109209),(1585,1067482317055287450),(1587,15839568089),(1590,14093884494345342271579),(1591,29318849441101510674194452),(1592,119997251088368065889640454),(1594,1441205211434917905),(1595,140204444229785),(1598,8412553066102185599013),(1599,7971754532725210308949869229817860),(1601,109963242799145),(1602,65288783404191010264350853),(1607,15385147566806989709348),(1608,136902688022681),(1610,136903694672025),(1613,208915733127269),(1615,176479871082532),(1617,106390084249006641569308697),(1624,208915598630941),(1626,25502392427),(1633,1693419988264427545),(1637,17181909145),(1638,99517413490845),(1639,15369273453),(1640,15369347236),(1643,208915598680141),(1645,208915598680155),(1649,1711436585126076507),(1655,1031427681110368419),(1657,84628386370159656816549908),(1660,1711437685778554909),(1663,990902432094724249),(1664,10403119255),(1672,15369560245),(1674,9408839381174296338594),(1675,729669461498568728),(1677,208915733127213),(1679,855785096552341656),(1680,9408681751338913300631),(1681,4612172460518357049369),(1684,684600475647549464),(1685,815240603197677592),(1686,1153060608666935469),(1687,1153061708312830135),(1688,4612100391928666128416),(1695,1153058407294967991),(1696,1153060608600219836),(1698,1638599),(1702,9372067505061565464729),(1704,208923115102300),(1705,84628386433217747979804692),(1708,628940037776913478527738871934),(1709,136355146989688),(1710,206716306989143),(1715,125906229436456),(1719,9371972910221762240575),(1720,140754468774108),(1721,1693423287000637465),(1722,1067482317055295675),(1725,84628386437713650757320721),(1726,4686036004052832387092),(1729,1148524020469555370),(1731,154484940767252),(1732,119997251088368065554128902),(1734,1878069770264682516),(1736,9187451425191371735092),(1737,9482747950257939415094),(1738,1157562001888378944),(1743,1121502422705283236),(1744,2398315446753187569689),(1746,125357211066432),(1747,138551887888425),(1748,16913072252),(1750,15302459433),(1754,15906676909),(1755,99517413482653),(1757,12214411318),(1761,125357748912192),(1763,98960409002033),(1764,1139536614571606173),(1765,16711737528),(1769,90673421260580225223573545),(1770,4612172460517820334109),(1771,26296534919090384597655577),(1779,11437553339481406758953),(1782,11806353092075116109849),(1783,1031427131153162388),(1785,11806353092076055748637),(1786,846777347407552660),(1787,1387137825308483604),(1788,824258248618221716),(1790,19647000139807061178556441),(1795,37782510945674365168328729),(1796,4686035973816061370404),(1800,1139540462862295213),(1801,10604470301),(1803,208915598516253),(1804,208915598368813),(1805,52178243294709244506054344116218904602),(1810,9150440845654275063862),(1811,1121522216062230676),(1812,1153060608666984621),(1819,15368822821),(1826,105565331054656),(1827,15705350341),(1828,139653278580777),(1830,1153061159294713928),(1831,139651399532585),(1835,1867976),(1838,140754200338596),(1840,16711884896),(1841,17181909088),(1843,16980459741),(1853,175926222970927),(1854,990910678767403141),(1858,139654889177207),(1859,572025876515373101),(1860,1117012018089361432),(1861,139104864895017),(1862,140204712665245),(1864,140754468774093),(1866,139104127590604),(1869,129757741424773),(1873,16980418761),(1875,139102986404013),(1876,15302459513),(1877,1148520721598955670),(1878,15301812310),(1879,1139539913710534820),(1882,109961363660824),(1885,12080422964),(1887,140754199707672),(1890,136902688039065),(1893,7969822190145161535621),(1903,936859236700561541),(1904,1053963820920447028),(1906,4685765761137155350569),(1913,9150400301163202388088),(1914,1441187618846335017),(1915,109963243364404),(1921,10201538584),(1925,16644243480),(1927,1441187617906696224),(1928,15385147560757058314260),(1930,109961364168728),(1936,828761848245592197),(1939,1441205211434917917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2467433 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e430fc547104d 0x10642f86270082 0x209a310c7230a19 0x11d442f455d8aba) (w 0x187e42f83170c3e 0x2142312c563104d 0x218455e863114b2 0x1c6c4b781b10082)) (q (w 0x209c28687210eae 0x187c426860108ce 0x6a309c61310b6 0x3c4238c71196a) (w 0x184c26984cf100e 0x143438d893f12de 0x187c42684bd104e 0x1804233884f0f5a))) (q (q (w 0x184e2ae804110c2 0x22c20a847309f9 0x13f6066810e882b 0x17745018d7b05fe) (w 0x7bc38086970e16 0x35140a889ed0e7e 0xe5431284150802 0x215c24c80f9006a)) (q (w 0xb1c0808601109e 0x184c4248467108e 0x157442f866910c6 0x34c217fc5e9104e) (w 0x31c465a801b099e 0x1c6c49f896f0bbb 0x6c4293806d18ae 0x213c3d6884d097a)))) (q (q (q (w 0x104430855d0c02 0xbfe42382ff08ce 0x126407c84f70489 0x119c26981a510ae) (w 0x17f4020860110c2 0x916309884910c6 0x9145e28ab7100d 0x217c30084bd063a)) (q (w 0x916020855d05fe 0x166c42889e310b5 0x1d5c3188abd0b1e 0x26a438d872112de) (w 0x6c4020886109a6 0x19a442688270c02 0x119c2ae885f048a 0x91617184748083))) (q (q (w 0x151c233c9ed0a82 0x10440380ed104e 0x5ea020c85f05fe 0xcec09f81e915ea) (w 0x1042b1417b867a 0x12ac68a4041904e 0xcf419d813f03d2 0x12142b0833a85ff)) (q (w 0x34040498ad28a4f 0x2f2c2124541820a 0x262c65a82528a8f 0xf5c32e455d9962) (w 0x6346128a270322 0x15861d38d830686 0x94a2aece170ab9 0x255a129c6190c36))))) (q (q (q (q (w 0x17bc32d41138226 0x195424d45638cb2 0x3a422f7c4a90bd3 0xc0432f4601856e) (w 0x39ec1c182628c27 0x1c0439185211876 0x1042b9882684c7 0x163c53982d88083)) (q (w 0x14864f689e303de 0x187e30d84c915f5 0x129c24d844d016d 0x17dc66140b78386) (w 0x18962698abe8387 0x22da316c6230145 0x13ac6d284ed16f6 0x13ac6e4891889db))) (q (q (w 0x13b419885690ae2 0xc2c2f1860c8663 0x21a405788bd09ca 0xcc41b18369023a) (w 0x159c4f188bc823b 0x36e31180da8663 0x22ca272c54b0a75 0xcc631a83310ae2)) (q (w 0x1ae431b825f0a71 0x97c198863a84bf 0x6f40e6425f8d72 0x17b40ff82d8837b) (w 0x7360c4862b024e 0x6ce0d081b304b1 0x1382198c4f518d9 0x398430744e186a2)))) (q (q (q (w 0x13d61b0804089db 0x1842307c29509d9 0x11d44364637862e 0x18144f0860a8c8f) (w 0x87414d833a8c93 0x1ce43cd8c030b82 0x126407c88ab091e 0x10044398beb09ee)) (q (w 0x105414a83d707a6 0x185c75d88770c16 0x219430286450bfa 0x191c19087e90c6e) (w 0x21fa14dc3bf0c92 0x20a42af829b033e 0x18c44b88bb4833f 0x191e0d58c088537))) (q (q (w 0x872324ce290081 0x13443f86570606 0x5ea181c60510d2 0x20241208e270292) (w 0x4841ff8269098e 0x1bbc4b788710082 0x278c2c7850d0e36 0xc0c36689ed03de)) (q (w 0x28946c8860b10fa 0x13443f88291b8e 0x184418c87e90c0a 0x704436819f10d2) (w 0x219c30e8a8a8293 0x1b344f1858f0292 0x371c41483190fd2 0x21f443686111b22)))))) (q (q (q (q (q (w 0x21a4026887f144a 0x20220a4c605033e 0xc0e26384d319fe 0x87424480930461) (w 0x364467f8ee10602 0x27b41f886110646 0x67c434804d10fe 0x21b40e081490c0a)) (q (w 0x122432388088913 0x278c1f8858f0606 0x289443e8d911b8e 0x21fc30881490646) (w 0x67c4348605009a 0xc0e41486cd10da 0x874150823113d9 0x19040798a3e8543))) (q (q (w 0xc342a4805d176a 0x2a4440488ab0766 0xa8443b859b1baa 0xddc32b88730c06) (w 0x52443283230606 0x182c5128d9110fa 0x20a46e381c10c22 0x67c434804d10fe)) (q (w 0x19620a4c60510da 0xd1c020419f88a6 0x20a42ba81488383 0x5242578c828293) (w 0x43c63f41499052 0xa862fe839507ca 0x398a0e8c1d10081 0x133c1824303852a)))) (q (q (q (w 0x1c8c4b780ab0a16 0x357430f87810eee 0xbba182c5f7092e 0xc741ac8b3f0a6a) (w 0x20641b68908861b 0x25a1a3c1b10ba2 0xae41e0422f845e 0x114e4e187ee87cb)) (q (w 0x12264008347112d 0x1dbc49980cb0a09 0x10b460982cf1aa6 0x12644418e45034a) (w 0x22e45f6880f096e 0x1a5c3ab847f199a 0x166c31487930f22 0x1fbc3dd850f098e))) (q (q (w 0xc34461861d1386 0x22f415f89ac885b 0x10b6186850f085a 0xd3456c854d0a69) (w 0x434216882e8a0b 0xc36287830d0a0a 0x7a216c47f17d9 0xc7c4c8450b8c0a)) (q (w 0xc3428587e50a93 0x1b43f2450b8a1e 0x17f62878ccc8bef 0x166c6ea85490fc5) (w 0x15243fd46418572 0x152440046418c82 0x333c14d46418c82 0x10b43f5464786f2))))) (q (q (q (q (w 0x190429588010c8e 0xc34282810d098e 0x10b62fe850b0a1e 0x2c7a320c4c71c0d) (w 0x1d5c55e88e513da 0x190441189a90e42 0x3542320c1b1098e 0x37cc38d853b12de)) (q (w 0x17f4320842c8c8f 0x143c282810d0a16 0x6c41f2430d861a 0x115c32543e58942) (w 0x8742e085e70662 0x1ac43cd85d9043e 0x1cfc39d87390e16 0x2aa429c848f0b1e))) (q (q (w 0x13dc20183f10802 0x1f6c18e8149163e 0x1914742810911a6 0xac424c80f911ca) (w 0xd41c983951086 0x12bc3088909052a 0xcc64728c3911ca 0x12bc1988637112d)) (q (w 0x34c6c3433191ca 0x10e4035439384d6 0x1ae1338269002e 0x1e3451e874b046d) (w 0xb8437e894d0de6 0x140018019002e 0x2f6c11b4003806e 0x4044ab861d0592)))) (q (q (q (w 0x10842118a3c800b 0x2612c86e90012 0xf4430d85b7083d 0x140c78009002f) (w 0xc28081650e96 0x68401b82590dd2 0x63a002c3c5079a 0x2b144ab8577009a)) (q (w 0x1ba400180550dfa 0x1a7c0fb83c504b2 0xf340d0803703f2 0x8de63a82af18ae) (w 0x1e3400285770099 0x2459082d9129a 0x1ba434f800300aa 0x8dc12c81f90de6))) (q (q (w 0x31d41e2816503ee 0xabc1e681a118ae 0x15d40354003806e 0x1fc2004c1f70de6) (w 0x148c4688885026a 0x144426484cf0c0e 0x6416682cb14be 0x1d2c6fb82d90192)) (q (w 0x243c786fd0efa 0x7dc08080ab051a 0x315c63a83c502ca 0xdc15783cd0332) (w 0x25dc0024009808e 0xc37989571dca 0x7dc1578009046e 0xec0c7400398ea))))))) (q (q (q (q (q (q (w 0x7dc0018af9047e 0xf14373870103a6 0x1c8c1e681a118ea 0x1d2c00b4005855e) (w 0x5e10b81e28013 0x2400cc0670081 0xddc14b881d1156 0x31d461181651dea)) (q (w 0x253438e878d078a 0xec6488149158a 0x233411d82390446 0x24646d68017095e) (w 0x147424c8902806f 0x15626986310bbe 0x121410e830102c5 0xc34090804080d7))) (q (q (w 0x2074076806b098e 0x1c844b7875700aa 0x1fec0d88c570e36 0x11d425780370646) (w 0xbd41df80171b5a 0x246411d8225043e 0x19a40f140178c4e 0x5e48c8017117a)) (q (w 0x5c48d866103c5 0xc3402040179232 0x3e424c8ad4806f 0x15ac00b40558362) (w 0x163c28985e6802f 0x3a344f1892500d7 0x1ac408b81a51042 0x1cdc39d869712de)))) (q (q (q (w 0x170411e823b0e7e 0x230407c88e3043a 0x8942ba89070932 0x100449c821f002e) (w 0x87c1128907041e 0x2dc2238d5a8157 0x2ac13289e302ea 0x230410e83270602)) (q (w 0x5c112857511c6 0x113437a40ab843e 0x356c1ce843b003a 0xc041328471016e) (w 0x238a00ec327037e 0x134c07e40b79d12 0x111c410887b1472 0x2dc4f183ed0866))) (q (q (w 0x356c1f78193124a 0x74180820f0472 0x15d447180ab0ffe 0x87c00b821d1182) (w 0x2fec4ab401d844a 0x2de2d085f48157 0x83c08bc6690271 0x4e209ac225043e)) (q (w 0x83c09a88c30cc2 0x2cf209ac225043e 0x179c6718cb502de 0x107410b83230dea) (w 0x1e34257860b0c22 0x2b1437e894d0d62 0x10cc45882f50292 0xfbc5c1858f087a))))) (q (q (q (q (w 0xec2ba88b3116e 0x83c11d82390446 0x87419383010b82 0x4d609a8225043e) (w 0x13f20b7c5751025 0x8f408a8d7b01aa 0x7408b8134822b 0x89410f8017041e)) (q (w 0x45e0da8a38803b 0x3240708c6f1045 0x15d447289e3022e 0x351403589e2826b) (w 0x1ac438e878d079a 0x4d456286fd129a 0x8e46e586090646 0x52418085c10476))) (q (q (w 0x741df81390cc2 0x5c10e82f5041e 0x102035c225043e 0x1ac10b41358412) (w 0x89410f820f0272 0x87c688820e80d7 0x1ae00b806b044a 0x1ffc67f8dd51041)) (q (w 0x2684223892500aa 0x278c2c783f11ab6 0x874180823d0476 0x15d448388e3003a) (w 0x87c00b806b044a 0x28e409185ee803b 0x356c21e8447083a 0x740ba89e307e2)))) (q (q (q (w 0xc04035857511c6 0x89410f8017043a 0xb1c2908924802f 0x150c4f1887b1342) (w 0x5c493857511c6 0x1562d08bfe803b 0x252c2e984cf02f1 0xb1c30b838d140e)) (q (w 0x1e3437b870d12c6 0xb1c2be418f929a 0x1e1c30b80a28327 0x13240c741b59296) (w 0x2ca20dfc95707d6 0x86408b401d803a 0xb1c0c98055037e 0x10cc40081490c2e))) (q (q (w 0x30e425785870cde 0x1fcc10e89e30806 0x15ac2ba83030ff6 0xec26688030fe2) (w 0x89400b8239043e 0x18d426c4209803a 0x239c30189e30c66 0x13440185751216)) (q (w 0x372c25e86090616 0x5c17a84150272 0x88e104801d044a 0x247411bc04d1179) (w 0x5c111856b0477 0xb1c29042238412 0x114c46188b30292 0x39843058233009a)))))) (q (q (q (q (q (w 0x16cc1ba89d8847b 0x142447f88ab053e 0x52441285870096 0x239c295855113c6) (w 0x235440188c5155e 0x15d411d821d047a 0x398430582330ad6 0x87c01d82090446)) (q (w 0x12e112801d002e 0x82623a84330645 0x824459422391ce 0x8ec20a8223009a) (w 0x5c17a856b0aea 0x12c0848225003a 0x8f611285c48447 0x64c5f588c9037d))) (q (q (w 0x23242f88938837f 0x45214fc3e904cf 0x5441ca873f0d2e 0x45607c8499006a) (w 0xa7c08a80671031 0x185c0c981bf1156 0x12bc02582390076 0x10041638101052a)) (q (w 0xf4c18e8149047a 0x7461c822308ea 0x45448440678082 0x154033411591a6) (w 0x12c11c81150c2e 0x100416382950cde 0x11d418e8149047a 0x19e00e8c390446)))) (q (q (q (w 0x126416c85eb0ded 0x12c00b82391216 0x8f42008067058e 0x11d414a831d0292) (w 0x5e111801d1872 0x5c112821f08ed 0x125c2dc40178ae6 0x200c1cc88248097)) (q (w 0x19e0ba84b1095e 0xf0408ac9e30fe5 0x6ac3f2858f0572 0x134c318859b0ff6) (w 0xae43f241518fde 0x5443c98723079a 0x4520a8c7ef0356 0x18c42c781511a52))) (q (q (w 0xf3438d896f09a6 0x1f943f781ab0572 0x5463c683ca822b 0x64e31f8d411ccd) (w 0x13ba0c1c1830081 0xe1c0f54147828e 0xf4428083cc837f 0x1c8c30b84fb04e6)) (q (w 0x6fc3bb896f0f02 0x18f20dfc04d14f6 0x14d20f5c63f0b4a 0x88e6f7834d1632) (w 0x126a112c6010aa5 0xdec1ee423988da 0x9ce255865c847b 0x7e2102c2050081))))) (q (q (q (q (w 0x116c1be8451055a 0x86e10d8040853f 0x200a166c3670081 0x3de330866f01ee) (w 0xbd678187ff1d7e 0x1572056c3610159 0x127c481430d92de 0xd9e668804086c3)) (q (w 0x7aa112c2b70449 0xc6c04641eb86a2 0xdf63528040811b 0x10213cc2790081) (w 0xb440e6424f849e 0x334380896f08aa 0x25043c0877703e6 0x128c0e1807b0c3e))) (q (q (w 0x94a168c2c70202 0xbe21c6c5a7024e 0x43e6bd810f0542 0x102150c26106e9) (w 0xd9402042f986b2 0xd4e1a9804086b3 0x1021afc35f0081 0x84402042c18582)) (q (w 0x83610680408423 0x102103c2070081 0xd54020434d869a 0xd962d8804086ab) (w 0xdc21b9c26106e5 0xce4020437184c2 0x9ee13d80408673 0x1021bac5b50081)))) (q (q (q (w 0x1e402043998b66 0x9f613e804080f3 0x97213fc27f0081 0x98410a425d84c2) (w 0xdae1b58040842b 0x102128c2510081 0x9842dd407780ee 0xfae2d5804087a3)) (q (w 0x16f21f6c5ad0081 0x95402043ef84c2 0x936126804084ab 0x102039c0730081) (w 0x2a84020441f943a 0x108e56c80408843 0x102216cb110081 0x98457a4439961e))) (q (q (w 0xe8e1d180408877 0x2eba138c2710081 0x27ac020445184c2 0xfe61fc804088ab) (w 0x306a213c4270081 0x2564020445784c2 0x11c658c804088db 0x10223bcd590081)) (q (w 0x36dc020448f8f2e 0x13666da80408943 0x102031c0630081 0x286402044ef9c22) (w 0xc96130832489f7 0x10222fc45f0081 0x1b3c02044fd9436 0x142e75380408a0b)))))))) (q (q (q (q (q (q (q (w 0x15ea15fc2bf0081 0x34020451184c2 0x13fe27f8040801b 0x102289c9a70081) (w 0x2cfc02040dd81ba 0x44608880408a57 0x102042c0850081 0x144020454d8a9a)) (q (w 0x3fe07f804080a3 0x33a02dc05b0081 0x24402040cf84c2 0x154674d80408123) (w 0x1022a9c62f0081 0x34b402040df81be 0xbfe13082fe8abb 0x1020bdc26102f5))) (q (q (w 0x9842a045158a2a 0x143e287804084c3 0x102111c2230081 0x15141794041815a) (w 0xe4407684a1090a 0x1512056ce6106b2 0x15541de4541840e 0xfcc1fe8d450476)) (q (w 0x220a1f9c6050026 0x364a06dc8c501b6 0x37c401890b0ba2 0x1e4c06d857b809a) (w 0xd9c11d86cb01b7 0x22ac573861d07e6 0x12142a0842317da 0xfce73082950c0a)))) (q (q (q (w 0x181430e80db0c55 0x36e5738207052a 0x108e1a6825113b1 0x36c189855508c5) (w 0x8ec21188ab0b36 0x14d4240820706fa 0x155605682950c0a 0x108c5f680db1155)) (q (w 0x15ea06dc605040e 0x379c05144238c0a 0x108c4628883105e 0x1874318878712c6) (w 0x8340288bed1156 0x8ec2cd80db0026 0x112423e842b0306 0x18142aa83f3098e))) (q (q (w 0x2fb2056c0ad052a 0xe6447f40db8a1e 0x8ec5e1853b08be 0x282c38d896f0d96) (w 0x21146c9861d0572 0x8cc02680df1252 0x60e06d8605052a 0x1e1a1f9c2bf0a75)) (q (w 0xfcc11d86cb0146 0x185c06d88830c0a 0xa540c188c3118a 0x220c4178b570466) (w 0xa540c188c501b6 0x83410389e68147 0x28e14a81830146 0x36e4e180ad1185))))) (q (q (q (q (w 0x2b20c1c2950466 0x60c026892901ce 0x28e30282330146 0x24a41a685bf0159) (w 0x28c455804d0466 0x8cc14a80db0c0a 0x1442a680128147 0x17ec0518e6280a3)) (q (w 0x2b610680128147 0x26a206dc4fd05e6 0x202c44886cb12e2 0x1b2c3fd41838fd6) (w 0x1c6c4b1896f1586 0xb3c1bc8bb50e32 0xfce2b288e48467 0x20040d885d11211))) (q (q (w 0x11f63308423912e 0x18f427ec3ed1ccd 0x11f421182cd0c7e 0x145417844238146) (w 0x108c07385bf063e 0x157427e8a508847 0x14223ec2cd0cc2 0x13f64558051869a)) (q (w 0x39f2211c4230c0a 0x145625780130a6a 0x155628a8d450779 0x20622aec34d0a99) (w 0x6c42ae88ab0ba2 0x128440585490fc6 0x28c3028555040e 0x51431383468943)))) (q (q (q (w 0x18740a28182868f 0xd1c3028627003e 0x7c1b687ea803f 0x81c2a4801f86ce) (w 0xd1e25084230146 0x28c25080ad003d 0x152200fc3470846 0x13f41a3801f015a)) (q (w 0x189c05180370c0a 0x118c009401f8846 0xc4c2a48bed01de 0x60a00fc01f0a1e) (w 0x1224455861d0b2e 0x135440940ad9156 0x225c61387328307 0x1c6c4b1896f0056))) (q (q (w 0x1564448402b8e32 0x60c01581831be6 0xfb4215402b8bee 0x10ac2c38562868f) (w 0x181401588aa86db 0xd6407680da8057 0x4541f288868847 0xac2698bc30c8e)) (q (w 0xefc05183f30306 0x100c30285f71156 0x7c0518aa9015a 0x14430285f708fa) (w 0x2fb423d8b58803f 0x7e211801f0a1e 0x12cc2a485410909 0x11f401b801f01ce)))))) (q (q (q (q (q (w 0x834179401f8146 0x107c009402b81de 0x142a056c2cd0056 0x2b616680ad08fe) (w 0x22ac5aa85d11131 0x37c028850f1216 0x181402685bf1006 0x15344554051803e)) (q (w 0x12f41f28e4c81bf 0x209426989c31006 0x2b4494805106b2 0xefc026801f108a) (w 0x3a200fc0a30c0a 0xbe46cf4051897a 0x3a4028882e81d3 0x354a028c01f0146))) (q (q (w 0x2760d2809d180a 0xaa028c50f00a1 0xae0098051059a 0x144015847f083d) (w 0xae02882cd0a16 0x11545c584131a55 0xc74074852b081a 0x3b407785bf0146)) (q (w 0x30146794051895e 0x694312882f01d3 0x230c40788b308ca 0x124c257805108a6) (w 0x3b4064801f0146 0x3a60748abc80a3 0x1b144b78adf01bd 0x2d5444181070c0a)))) (q (q (q (w 0x114c46180c5101e 0x3b402887070026 0x7c05180c901de 0x14606d802b14a2) (w 0x146028847f01b5 0x28c34c81111179 0x203c22982cd1186 0x14417c82e906b2)) (q (w 0xb9430840c5803e 0x31445984af00a2 0x31602882f9003e 0x22e4722878b0a09) (w 0x114c242851502c6 0x1b2c3c38963095e 0x230c30e8467117a 0x2fb444182cf059a))) (q (q (w 0x22ac17c801f018a 0xdc3028051069a 0x14416680a30056 0x22ca015c051048a) (w 0x694269802b09f2 0x22ac4618453101e 0xd3416682f906b2 0x28c302801f00a2)) (q (w 0x200408a87e2803f 0x26342c183448057 0xde16481010e1a 0x3c42028c1831009) (w 0x18c3a740a381a6 0x262808008818b 0x124412c82f7013d 0xf141e684050702))))) (q (q (q (q (w 0xb0c15582dd0e4e 0x10aa04fc8d50fbe 0x6c45b440df885a 0x49c1c6844e81df) (w 0x1d8a083c1cd0e96 0x3ac076887f16b6 0x4d41be41118192 0x60e2b58804824f)) (q (w 0x208c0c185211039 0x5241638c390cde 0x203c18b880b063a 0x7363028825009a) (w 0x5ba106cd450829 0x1420e6c805039a 0x20142ac881d00fe 0xca4104816e80a3))) (q (q (w 0x1440e688050cd2 0x4e42398e5c80ff 0x146028807f048b 0x2014028856b1039) (w 0x1fe0b7880480a3 0x30e433085dd1045 0x1c6c49f896f00fe 0x20443d281b10a1a)) (q (w 0x203c40282b90292 0xc4c2fd816f8fc6 0x1460288317039a 0x9120e6c2d70c15) (w 0x20140c1881d0abe 0x35a122c0510632 0x4d438e878d0e96 0x1d0426484cf129a)))) (q (q (q (w 0x7bc01780fd05b2 0x27b419485f907e2 0x202c16388110f4a 0x208c30482170632) (w 0x9143308183103a 0x1814407804d104a 0x144190831f0292 0x35e6a2847280a3)) (q (w 0x20142af805100fd 0x372c23c816080a3 0x1844306866900ff 0x5bc10b416180a2) (w 0x584407804d104a 0x14430682d50c0a 0x20120b0c0511382 0x20720b0c1610abe))) (q (q (w 0x18420b0c1610306 0x170c308407f80fe 0x5840a48183103a 0x36a028c6a900a2) (w 0xdfc141416181ce 0xcca0a3c1470c46 0x3d40fc416f856e 0x2e742a34183836e)) (q (w 0x255c0fd81f11736 0x101c099810683f3 0x16a4160827a820f 0x252a099c1c104a2) (w 0x21120fdc9571c6e 0xb9c29e42458ad6 0x1c423383f108ea 0x1c64938245123a))))))) (q (q (q (q (q (q (w 0x1c413dc5731089 0xa0e1e1855280e3 0x1420e7c1cf00a1 0x6ac5b442ab81da) (w 0xb0e49f830c8583 0x96c167cc951005 0xb0c38d8f271352 0x1c443f88d50fbe)) (q (w 0x1fa12dc57511ce 0x157c12d88c5062e 0x249c44c856b123a 0xd944f1425b8ae6) (w 0x2a946fb82dd91ce 0xb3c038887f01a6 0x1c6c38e893f0d8e 0xb3e49385291e4e))) (q (q (w 0x18ec4018dfd06c9 0x21fc16785e31a9a 0x249c15c83bf00e2 0xb3e4948e49098e) (w 0x239c0d58ae90781 0xc6414489f7155e 0xa2649382cf0572 0x14a416080e905b9)) (q (w 0xa2440180d30346 0xb3c038887f1252 0xa26493856b123a 0x398403383c111cd) (w 0x124c6a688030346 0xefc15c82cf0512 0x249c0a2807110fe 0x2d1461c8e4e80cf)))) (q (q (q (w 0x249c12d892900ce 0x1fa033c8990ae6 0x247444c83170abe 0x96e5eb88c50ad6) (w 0x15d44938ec511cd 0x7b2144c8990ae6 0x8ae11581ed849a 0x293a126c36b0a25)) (q (w 0x3ec1c883e507d6 0x335c00d40fb898e 0x24fc4b78c71196a 0x6e15c8c570e36) (w 0xf34457819908ed 0x163c53e42cf83f2 0x398400c88af1296 0x2ed42b98377124e))) (q (q (w 0x6c4a6871d0f1a 0x1c443f824d1252 0xb3a16ec7df11aa 0x3ec15c88d50fbe) (w 0xb3e038887f0222 0x13641fc805b091d 0x9d424280131c8e 0x4442b989271cc2)) (q (w 0x24a400d80fb077e 0x2354038887f049a 0xb74028405b8fbe 0x25bc0fd88ae81f7) (w 0xb3c02d871b06a6 0x144126892901f6 0x16e724807110fe 0x393a07dc1b1029d))))) (q (q (q (q (w 0x3ec5b441119c4e 0x15cc49381110192 0x1c443f880309d6 0xb2430e805481f7) (w 0x18c421b82c48223 0x1864379878d04da 0x15437e894d0c36 0x60a0a7c5a105b2)) (q (w 0x2f2c6e9819d051a 0x1c0435b892b1e1e 0x17b431587930e46 0x24a42d0801b029e) (w 0x7dc2b5891d01f6 0xa2440182b900b6 0x1f7c033805104b6 0x16e038887f11aa))) (q (q (w 0x2112033c0d300a1 0xe44028405b80b6 0x53e03b803281f7 0x12f20fdc06300a1) (w 0x12ec30589f70642 0x14212dc27b124e 0xdd41a3427586be 0xe0438e81508513)) (q (w 0x121c54e894d0706 0xf2c1c1818682a3 0x1c743c68e7b1c2e 0xb1626f83cc830f) (w 0x239a167c48700a1 0x91448e42dd9d46 0x27a05fc0bf05ba 0x96c0288d951c2e)))) (q (q (q (w 0x186c263880319fe 0x18ac318817f01f2 0x1e3422285d9196a 0x258c39a86930e3a) (w 0xb6437b86fd129a 0x27b461c858f03de 0x239c48583f113c6 0x5c2ba855f123a)) (q (w 0xb1c08088450ad6 0x24a413d892700b6 0x5e038887f017e 0x121402dc0e100a1) (w 0x1842038c4c709a6 0x18c009409f8642 0x5fe23a88de817f 0x182c313809f0979))) (q (q (w 0x14846a242458b96 0xc644418415058e 0x270c434855f0c22 0x20bc00b8605009a) (w 0x96e00b8605009a 0x96c45e856b0045 0x91400b8605009a 0x27a442180238966)) (q (w 0x13441783210966 0xd02122c0170c0a 0x15ac122425b9656 0x230c185823a84f7) (w 0xb7600b8605009a 0xc8452d89f711c9 0x12cc011827b05ba 0x8c04f82dc84f7)))))) (q (q (q (q (q (w 0x91413d856f0966 0x27e0e480508047 0x20ba0e4c57f0015 0x5c302804d082e) (w 0x9ee0538838848b 0x27b2093c3f1024d 0xb7614c80f11ace 0x19a42768d230fc9)) (q (w 0x183a172c01718ee 0x191401187e51a46 0xd6c028831d05ca 0x7c1ae88430b42) (w 0x20ca172c2dd1082 0x210418e82e508ea 0xc7c2fb42e585ba 0x20bc02680171082))) (q (q (w 0x5a173c2dd05ca 0xb94417804d0bee 0xb7442089c105ba 0x2d3403f42dd85ce) (w 0x20bc18e84750302 0xb9600b8605009a 0x33bc6b382eb0eb1 0x16040c042e785ba)) (q (w 0x606172831d05ce 0xb940c085f7105d 0x60616e85bf0c0a 0x142172c43d07a1) (w 0xefc032832b001e 0x3e3f281811082 0x20b41d082ff1309 0x25bc16e80ed1c32)))) (q (q (q (w 0x210c41581c30eee 0xffc02881811082 0x20ac0e1877712de 0x3b642181811082) (w 0x21041d082230531 0x2b7c15542238302 0x1ddc16e80db12de 0x20bc187882b0386)) (q (w 0x60442087e5001e 0xc3c0768223105a 0x210c3f2800f105e 0x36e4c38050801f) (w 0xc3c076c27b1055 0x1ea441881bf105e 0x60442084a3002e 0x19406d41bf9882))) (q (q (w 0x210416e830f105e 0x5c0df80ed0302 0x210442187e5001e 0x134460400f8302) (w 0x3b62d1897e81b7 0x307a0dfc14910f5 0x70e07683cd0bda 0x20a2111c363059d)) (q (w 0x20b43d48831028e 0x240c2c98890828f 0x127c7564299914e 0x1dc2173c607059f) (w 0x742174c1270aa2 0x42425241d187ea 0xb1c089897485d7 0xc54765839a8227))))) (q (q (q (q (w 0xbfe262801685ef 0x29e44880a71205 0x832186c1f700a9 0x15d4459807f062e) (w 0x36b45a68b4705fe 0x91415f407f8ae6 0x100c21989e310d2 0x8c25788bd0616)) (q (w 0x9161fc89ec841b 0x2fac02880191155 0xb1c18684af04ae 0x246c44889030c2e) (w 0x185c18640198ff6 0xc3e19888008617 0xcae27b849907f5 0xb1c3c387eb111a))) (q (q (w 0xc3c30b830b14da 0x644f182450b1e 0xc7433783d3037e 0x15ac1068303062e) (w 0x15cc17f80170abe 0x182c23a80230816 0x43a00cc07f095e 0x1d443ad89630d2e)) (q (w 0x328c06880cb072a 0x126407c809d006a 0x88204ec4d309ee 0x6403f85730ad6) (w 0x1e1c00881be8197 0x2344195854b0dee 0x3464f686170fae 0x27cc51681991909)))) (q (q (q (w 0x22541a58519062a 0x300c57c85c10bb6 0x1e444d987010eae 0x6fc53687870f26) (w 0x3c2c04684b100e2 0xbfc460838b01a2 0x27b406589250c2e 0x241c27b89e30b1e)) (q (w 0x1fc2b5891907e2 0x32e00b80190ae6 0x17420e83f11651 0x1fc0ba839b08d6) (w 0xbfc2b980191182 0x161c10e405d8196 0x24644f689e303ce 0x12a42248d5b0ad6))) (q (q (w 0xb1c18540d182ea 0x26840df838b124a 0x24644f1808d01f3 0x230403f80170ad6) (w 0x15cc02e889505fe 0x10cc07c405d8032 0x15ac48c89e3044e 0x32c0ba8017112a)) (q (w 0x642b9805d00fe 0xd2c0478a20811b 0x107401289f300be 0x24641f889ed13c6) (w 0x5d400c85730ad6 0x23402e807f0196 0xd2403382e080bf 0x1e4c0858d750e02))))))))) (q (q (q (q (q (q (q (q (w 0x44430b862b1156 0x7bc2c781bf124a 0x89c219838b0b22 0x15ac48c89ed13c6) (w 0x17c1ce846b1ab6 0x32c0ba805d0ffe 0x64460807f002e 0x662af82ff0ae6)) (q (w 0x35f202ec2950a5d 0x70419d405f8b42 0x23627d8df880ff 0x232047c16d00a1) (w 0x3bcc178408d81ce 0x32c10389908197 0x2d454840cb89f6 0x14ea05ac2b9124a))) (q (q (w 0x58406582e30716 0xd3416688ab016a 0x277c18d88c102c2 0x23604688950196) (w 0x2d648c8a510475 0x142065c2b709a1 0x22207cc0d3023a 0x128c30f410f86c2)) (q (w 0x15cc13b411d8202 0x5b6246839682c3 0x1ab2103c5731061 0x836080861d0592) (w 0x1492110c2550b19 0x840b9828503ba 0x1e8c22280a50182 0x29d41e38955158a)))) (q (q (q (w 0xe1439187010e16 0x5ce1278a40814b 0x77679382c30e35 0x142113c34f00a1) (w 0xde417d423b86a6 0x36606c8c7c84ef 0xe401d85d90f69 0x91e1238b468077)) (q (w 0xa1602883931129 0xb36309859d18c5 0x1674049825d0685 0xe4c02840938956) (w 0x10ec44a8c25029a 0x3b7c049865f087e 0xb341f78261087a 0x1ffc00d88c10742))) (q (q (w 0x157c5a388d10fae 0x44445589070032 0x225212ec92503de 0x2dc2c484ad0ac2) (w 0x13c038811706da 0x444455825d0962 0xbc4d0892507e2 0x27b40f7838b042a)) (q (w 0x91c0df8b4713c6 0x11bc0cf404f8032 0x45c20e8a390602 0x13c4f183f102ea) (w 0x91c10a8025005e 0x278c1c589ed0032 0xa12027cb470abe 0xe846128561029a))))) (q (q (q (q (w 0x6c08888c11156 0x1f5c51c84b10ffe 0x2684492838b11a2 0x741458228816f) (w 0x8fc1348cdb0312 0x253434986f30f1a 0x11c46882e10dfa 0x2dc064847b083a)) (q (w 0x24940f7858f07e2 0x76c12382b1037e 0x10f4288890703d2 0x79c10e830107de) (w 0x268400c89ed009e 0x2d1c2af89e30716 0x48c2f480d0803b 0x740ba841d1472))) (q (q (w 0xc041f78511087a 0xe2c02781e7043a 0x278c00c83f11342 0x665a3855f13da) (w 0x24200ecd5d1205 0xadc00b404f8422 0x2de27385528123 0x181425a855b01fd)) (q (w 0xfc475740d1877e 0x283448c88e303de 0x34c2b583e50572 0x5c33087ff02be) (w 0x131c0d580d1009a 0xfb427782ed0c92 0x1441aa80b70856 0x16440f040d1840a)))) (q (q (q (w 0x1edc05040ff8fe6 0xb243808697113a 0x181c62789410f02 0x48e08080d30946) (w 0x5bc091857101fd 0xfb4068820500a2 0x1edc62a844281ff 0x6540a6cb71113a)) (q (w 0x81402880ff002e 0xae421740ff81a2 0x57e026801700da 0xbd20c4c4951559) (w 0x3fc455805102be 0x103a07fc0d1040a 0x15ac6d0891903de 0x5c330806d0572))) (q (q (w 0x132091c123009a 0x48c0b78017029a 0x3c2a091c63b00a2 0x139c31d812301ee) (w 0x34407f842b06ea 0x13641b040d1840a 0xba416740f78ace 0x3de175849f01ee)) (q (w 0xb2407fc6970831 0x17fc4a082ad0f02 0x26ec27186070886 0x5440d180d30202) (w 0x34608480d08247 0x53668d82b5138d 0x23343e783610885 0x3fc3c041518ace)))))) (q (q (q (q (q (w 0x22415982a9058e 0x26ec2ff89410c0e 0xd840d180d30202 0x159c46687cf02a2) (w 0x246c07b81228113 0x22446687cf01a2 0x131441e40898ace 0x48e2b3801701ff)) (q (w 0x54627f81730379 0x1e04391850d1079 0x159c08084a30c0e 0x18c0a8876482bf) (w 0x1d220a8c39106a6 0x130c26b813b0da6 0x19f421a81df066e 0x255c503894b01aa))) (q (q (w 0xb245ce897503f2 0x101c0a888a70c3a 0x1c34391870112de 0x181c3ba87810eee) (w 0x233448d815f01ee 0x48c06885670f9e 0x3de04480510202 0x43e46687cf021e)) (q (w 0x18c4146814b04a5 0x16840c180f50c56 0xb9406540f5833a 0x162c6b78a5d1aea) (w 0x246c1ab8a470c86 0x25bc495837701ea 0x66439187010d6e 0x251427187810eee)))) (q (q (q (w 0xad4481849f05ce 0x23343e780f70202 0x1441c8810f114e 0x5d475440898112) (w 0x159c07b85950112 0x32e2b988388113 0x131c1c8806715e5 0x25042c78c3e80cf)) (q (w 0x5d451c80c913c6 0x181c3bb896f0112 0x19e0b080670202 0x20ca07ac4790a7d) (w 0x19e2b880670ae6 0x335c230805700e9 0xa1c2718cb50036 0x140c08e8c571746))) (q (q (w 0x1a5c4b780670362 0x1e043bb87230e02 0x58408082070c0e 0x144126884280af) (w 0x165402b808901a6 0x181c3c087230a1a 0x282033c1610202 0x14345d180671062)) (q (w 0x1a5c38087230362 0x58408086070f02 0x2514068884280cf 0x1d602b81610202) (w 0x14202bc0571085 0x89404440a18822 0x5a033c0670722 0x15c0508067028e))))) (q (q (q (q (w 0xb5403a81a300a2 0x58408086070112 0x389c6d340578ae6 0x5c2ba806c80cf) (w 0x2aba03ac057009a 0x278c61c84d901de 0x19c064807511ca 0x13400b806d124a)) (q (w 0x1cac28e406780ae 0x1bbc3ab84f304da 0x1c8459a85790e6a 0x163c28887190e36) (w 0x14346d08499048a 0x7bc48485390362 0x30e44f68401155e 0x234c08481010806))) (q (q (w 0x5c03689250572 0x19c2638057009a 0x19c03a88e480cf 0x19c1f88da680cf) (w 0x15c026801700da 0x13400b806d163e 0x3ac05f406780ae 0x1c6c45580a300a2)) (q (w 0x6c462b8b690d1e 0xae4064860b042e 0x15c026801700da 0x33cc07580c480eb) (w 0x22ac05186c700a2 0x2da4347871b0e3a 0x12bc73081b118ae 0x1b415c80c900ea)))) (q (q (q (w 0x1d602b804d002e 0x1d4044c0191231 0x13400b806d0ad6 0x11c0a7407580ae) (w 0x18c24981190026 0x1b1c2638051090a 0x1c740f78d8d0146 0xae42868a0d0e36)) (q (w 0x5c0368b6900ea 0x22ac0d88057009a 0x504215404780ae 0x11241d883b91a5e) (w 0x13b424283230722 0x5c1df8e61042e 0x28e2b580888143 0x42416a80470142))) (q (q (w 0x1d4026801700da 0x2d1a023c0571156 0x2841c8848502ea 0x5c036810905aa) (w 0x15c4558075009a 0x28602380d300a2 0x1b415785a10385 0x6c402b804d002e)) (q (w 0xce422580de817f 0x25e464f85c6818b 0x163c138833b06ee 0x2ec01981ef018a) (w 0x146c04a81d90166 0x4c03b84ff02d6 0x18c0d88109077e 0x34c028835302e6))))))) (q (q (q (q (q (q (w 0x15c02680171156 0x11c0508075017e 0x163c15c8c088067 0x15c026801700da) (w 0x1c6c4b78a5e812b 0x7bc62b8b790167 0x25413e827f054e 0x18c12a801300ee)) (q (w 0x10ac26381b106a6 0x2cc076409589d2 0xcc26380951bda 0x34c02880a10362) (w 0x5c03688ab008e 0x1e4a019c057009a 0x13400b806d0c42 0x1434036404780ae))) (q (q (w 0x25602b804d002e 0x8343638ba30035 0x5c03687190e3a 0x2540d88057009a) (w 0x281c26384850926 0x11e0198075008e 0x295c07983771c49 0x12fc261848b066a)) (q (w 0x281c4a5843509ae 0x1d2438687350f1a 0x7e414b86f7129a 0x23443eb832d120e) (w 0xe4424284931cc2 0x40416a83bf00a2 0x187416480750212 0x2e6c5ce8bcb008e)))) (q (q (q (w 0x15c026801700da 0x2e0456840958066 0x12142498e6102ea 0x34c0d185d7098e) (w 0x15c026801700da 0x11c01982c900ea 0x29942c780f48143 0x39844ab894b03de)) (q (w 0x1c6c242893f12de 0x28402880950722 0x13400b806d05aa 0x11c019807500ae) (w 0x5c044806c8067 0x1b42b58057009a 0x17ec02b804d002e 0x11e02b804d002e))) (q (q (w 0x6a03ac273002d 0x5c03687cf119a 0x19c0238057009a 0x1f0400d40898ad6) (w 0x5c0368575118e 0x19c0238057009a 0x224033803307e2 0x15c026801700da)) (q (w 0xce12a833e8037 0x34402880d30581 0x13400b806d0036 0x13ac6b8404780ae) (w 0x62033c01b008e 0x6c03680670cc2 0x6602b804d002e 0x15c026838f002d))))) (q (q (q (q (w 0x255c45540198032 0x13ac00c8661148a 0x1c6c49f81f7008e 0x6c068806d1e1e) (w 0x6c402b804d002e 0x11e6908eaa8033 0x13400b8e611449 0x2ca400d801900ae)) (q (w 0x15c026801700da 0x19c3008e9480cf 0x5c00d801902de 0x289200cc057009a) (w 0x19840c986390906 0x643028125002e 0x181409280170fa2 0x84003401b8032))) (q (q (w 0xb6c16c86bb0dbe 0x643918701053e 0x643f240078592 0x252c2c784ca80af) (w 0x22ac00c801b1002 0x922033c0570c0a 0x1ba40618337006e 0xb6412c86db03e2)) (q (w 0x116c14f8b9b05b6 0x1c8c380803782e2 0x19c3c387930e1a 0x22ac164861d00ae) (w 0x200430287f10f42 0x4a02bc0190036 0x18c10c804f809e 0x4540158057065e)))) (q (q (q (w 0x6400d8801077e 0x45c1d882cc80af 0x11d44f184af0646 0xb542fb855f1d6a) (w 0x18140928017077e 0x11c19140678032 0x184429e81e703d2 0x19c68b847b0902)) (q (w 0x5c00d802b05aa 0x641df8605024a 0x187418687e48057 0x15c01588ab0592) (w 0x6400d88010c0a 0x181409280170bf6 0x85c0e6802b8032 0x643028125002e))) (q (q (w 0x258c0358444808f 0x49400b8bb50e32 0x15e1bc80190c0a 0x14ea033c01b1085) (w 0x131c0bb8013026a 0x1e4c3158a070b1e 0x187425987a9000e 0xac299805700ce)) (q (w 0x20aa02bc145008e 0xac033c4b3192a 0x22609a836680db 0x281c26381770026) (w 0x25625986051156 0xb24023803700d9 0xde106870d0c3a 0x1ea44f685750f81)))))) (q (q (q (q (q (w 0x1c0416c803703de 0x2543c387930e46 0x22ac02b82c90056 0x27dc6d440378c0a) (w 0x15c01b88970632 0x1814455802b0036 0xc644fb8da6806f 0x9da02bc01b0056)) (q (w 0x2cec38c896300d6 0x40402b889706f2 0xb2400c8125002e 0x6c01b86051156) (w 0xaa02bc01b1086 0x2a4c415406b97be 0x38643c9870112fe 0x181445582c900ae))) (q (q (w 0x2e201bc06b006e 0x45c16683b30462 0xca46a289ed13c6 0x2be442140578966) (w 0x2d32036c01b112e 0x168431884c71c4e 0x15c49f896f00da 0x5c023803701c2)) (q (w 0xac00c8605024a 0x5ec0ae8c6280db 0x278c4f68a39022e 0x24ac1bb8b4d18be) (w 0x15c259806d0e36 0xac023803701c2 0x643028125002e 0x15c031804e80af)))) (q (q (q (w 0xdc01583bf01c2 0xac259802b192a 0x13e00d8da8806f 0x20ac41889370795) (w 0x1cd4391896f0f52 0x1d6c3a982b9055a 0x12540c483c10ea2 0x77202bc4d30356)) (q (w 0x18e41c88c90f8e 0x1f0446381dd1065 0x11c027806300ae 0x13e035803700a2) (w 0x3242428447096d 0x27b429c81ef141a 0x6c42182b907e2 0x11c01b80510356))) (q (q (w 0x6e015804f0976 0x13c15c8a591ba9 0x11c01b80510036 0x61c4a684408057) (w 0xac3d4882b1062 0xdc028804f0036 0x167c0bc401b80d6 0x295c4a582fd0986)) (q (w 0x4041bc861d0156 0x1bdc3868963058e 0xae562894d0f1a 0xe0c04d8009036d) (w 0xad4495826d16f2 0x1bf437982c70032 0x253438e8e7b0f1a 0x2c40d44009958a))))) (q (q (q (q (w 0x11e00f808c806f 0x8a027c1310045 0x640ac40238a0e 0x360e0800c80af) (w 0x4ca031c1350455 0xfa4298406b826a 0x23652682d280db 0x5a04ac669002d)) (q (w 0x199400b409b8cc2 0x2c61d880168143 0x5a059c657002d 0xe8400b40b9874e) (w 0x2fe19380168177 0x5a062c3b7002d 0xeac00b40d18752 0x3861da801681bf))) (q (q (w 0x5a076c3b3002d 0x85c00b40ef8602 0x3d6132801681e7 0x5a07bc44d002d) (w 0x197400b410f8cb6 0x46632c8016822b 0x116200bc65f002d 0x1914284411d8c8a)) (q (w 0x49632284b88247 0x142098c6450969 0x4fc028413382aa 0x4fe0ab80508277) (w 0x1420a0c4e900a1 0xda4028407980f2 0x52e2758050828f 0x1420a7c1c700a1)))) (q (q (q (w 0x72c0284151838a 0x54e0a9805082ab 0x142075c0eb00a1 0x1cc028407780ee) (w 0x55e0dd805080e7 0x1420acc1b900a1 0x59c028415d86d6 0x1460b4805082bf)) (q (w 0xdc20b3c14506e5 0x5141504169828a 0x48c2c38bee828b 0x83c04583bd0546) (w 0x2240e889e682d7 0x52c31f4089857e 0x15c0d280e882df 0x47a02bc4c70296))) (q (q (w 0x167400b40e98e6a 0x5ce0588016823f 0x2baa0bbc2090805 0x5dc45e417b893a) (w 0x10c140856b16b2 0xcfa0bbc82f1386 0x3ec24241838276 0x157c417418980b6)) (q (w 0x656058810e8327 0x11ca0cece130685 0x14ec0098d450836 0x161c2cc419f8326) (w 0xfc40c9819f0353 0x391c0cfc0a907fa 0x58e0cf81631b86 0x126024853d0151)))))))) (q (q (q (q (q (q (w 0x2a60b18043090a 0x179a024c1630091 0x1bac22e824b051e 0xb2c5908269083a) (w 0x25fc2288015004a 0x1c0435b882f042a 0x323c3c981e70ece 0x18c42bc821d0156)) (q (w 0x163c08b858703de 0x22f44f1853d0112 0x22c43dd8049015e 0x230c0bb88690086) (w 0x131c0c98163007e 0x4a400acc5d0152 0xfe0398050804b 0x10e22b843b0439))) (q (q (w 0x12606f80d1012d 0x472012c025105d 0x4c431f40898322 0x159c07f40a98296) (w 0x15b453140af809a 0x37e2b9883c81a3 0x404095817d0849 0x4a6127833a823b)) (q (w 0x1662098c4cd1249 0x58e29d83ef01de 0x12090c1211235 0xabc37380030522) (w 0xcf2001c7231676 0x1d92002c23b0276 0x4a20bbc08f00ee 0x38400240ed81da)))) (q (q (q (w 0x4a606f8918800b 0x2e6441e4191803e 0x6c62b98918833f 0xc1a0cfc83d033e) (w 0x2a2c3fd41b7864a 0x168441e82af033e 0x22420dcc61d0322 0x3cc4ed89030466)) (q (w 0x67c30e81b91cc2 0x6e648c804d107a 0x39840ddc0f30c15 0xa20dec04d1232) (w 0x1454257860b0166 0x157c12088df0676 0x131c37782690aea 0x6f46f681210e36))) (q (q (w 0x22ac11382f303de 0xaac31385a10372 0x20f4157819f0ff6 0xa648c804d0322) (w 0x246c0a3814b0169 0x20f42b983bf0052 0xc4c0d685488053 0x259a059c0df1232)) (q (w 0x9040ce40b58136 0xffc3c986b704d2 0x2d448d81690b42 0x38c79082ef03de) (w 0x2b5c08180b30eca 0x147c0d583c906ee 0xad40268029077e 0x37c48c83130322))))) (q (q (q (q (w 0xffc027891a8167 0x147c059871b12de 0x246418980290322 0x2d448d40b381be) (w 0x37c48c804d07fe 0x13b205ac0290322 0x1c6c4b780b501e6 0x2cc3fd81a3079a)) (q (w 0x64415a804d0052 0x2ce06f89190626 0xffc3c9872302c9 0x147c02782b51236) (w 0x37c48c8029063e 0xffc731404f8322 0xf3438d896f1236 0x46205ac1a3056a))) (q (q (w 0x7ac07084ab0a6e 0x22ac05a835109c2 0x1fec05988911bae 0x64448c82b5009e) (w 0x2ce06f804d0052 0x26c07983ff1235 0x2d40598902816b 0x68c1e6871b12de)) (q (w 0x134014804f0ff6 0x64406f8919056a 0x13e2ba817e8053 0x20f401488bd063a) (w 0x8f2014c83d0362 0x2140ab81550746 0x2ce12b8902810b 0x1e60a08079011d)))) (q (q (q (w 0x25c05ac0bf021d 0x3862c78220817f 0x240a071cd531205 0x30e446f411997d6) (w 0x48641e89190aea 0x4820a3c1e31079 0x4a20b2c83d0ae6 0x38a0b2c1650cde)) (q (w 0x26c66540e381a6 0x21dc00c87fb1232 0x59445e80af0052 0x15343b2416581be) (w 0xdc0b4c08f01d6 0x73c07d8e610936 0x5fe61c88bd0476 0x15340c8c0770025))) (q (q (w 0x3ec02d819d811e 0x643fd809f0476 0x2464014887702fe 0x3ec0a1803e813f) (w 0x163c01b827c807f 0x25c515829d00ba 0x65c1d1803f0092 0x109c44881651236)) (q (w 0x129c278849b04ea 0x229c73081cf01f6 0x13044d28298807f 0xfc1f083a301ee) (w 0x3ec3fd84a709e2 0x109c44884cd1cc2 0xfe4538275039e 0x22f400c81cd0ff5)))))) (q (q (q (q (w 0xa443b809f007e 0xa5411b403f9232 0xfe48c803f01e6 0xfa04fc07302d1) (w 0x8ec0bb403f81be 0x9d404f810a81bf 0x50e0758764813f 0x4ec01940df81be)) (q (w 0x37c0a083a30856 0xce45e827507c2 0x55c09dc0ed012d 0x2ec238803302aa) (w 0x4a20b4c8bd04ea 0x5fe45e8177899a 0xa340cbc1df0391 0x4dc4a58335066e))) (q (q (w 0x3340af870d12de 0x131c3ba87770192 0x2bec30389410042 0x51c48c84a300f6) (w 0x23343e7817f0ff6 0x22f413a803f0202 0x5a4453861d0592 0x59448d802910ee)) (q (w 0x55c03a803e8043 0x22f401081550092 0x8404a81288043 0x29c48c4021917a) (w 0x9d401f84cd01ca 0x240a03ac8bd0042 0x8401f8377006a 0xe8c1288182814f)))) (q (q (q (w 0x22f413a83e10066 0x109c05388908067 0xcc03a87fb04ea 0x128c2c240e5917a) (w 0x1cc12a891904fa 0x131c0a0842b01ca 0xcc04f810b079e 0x246c00680750ff6)) (q (w 0x22f413a803f02ca 0x464448400d8042 0x9d401f84270067 0x5fc3fd8021117a) (w 0xcda03ac00d114e 0x29b40af8137032e 0x32406680d50256 0x1c344d9896f098e))) (q (w 0x1dd43bb8afd1282 0x24646b984a300f6 0xb240bf87fb00ea 0x23343e7800d114e) (w 0xfc01488770202 0x8430b88bd04ea 0x6c1651236 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139104932528181),(1,8782595357053584033469011606183972),(2,842260549948768284),(3,71946493752998951630847978587239448582),(4,20771378097804237154147269260521734150),(5,2150098839976533167854894152990724),(6,77379664891264798992728092),(7,9297992278596681211944),(8,63144577096415981166736575117937287174),(9,1327236),(10,16711680064),(11,130856783429758),(12,4362510361),(13,136904566120501),(14,1693478812337864801),(15,16711589932),(16,8412282806144480935964),(17,136901479833696),(18,1572928),(20,15302303844),(21,309504959495711182306547105820),(22,7969822202239789465736),(25,68915486904888828002525209),(26,4685909891718998056985),(27,14027391117),(29,170436516552711),(31,1026875697064673308),(32,140754468479020),(33,1053936331921342509),(34,15301812327),(35,99516070953004),(36,106115691053182),(37,37783396506507135588950075),(38,8523808833),(39,1121521663889670185),(40,8117414157133414498332),(42,4612235486722341052452),(43,626464460113922740964913651737),(45,10268876828),(46,136902688120928),(47,4686035973815725752340),(48,65289373785582406743613593),(49,1031424931727171628),(50,4612231007312975994905),(51,136899465756712),(52,74960337634153570848030872),(53,8707894633220998979628),(54,262474119626695481120495026180),(55,869295895434412176),(56,7969876229490519842909),(57,79724055724060),(59,77524495597596),(60,7564011834921724510236),(61,4464548944141980303385),(63,869299194237894700),(66,77378373745326616364810268),(67,810731505810702365),(68,14966546559),(69,15973531750),(70,973114566983057902891163631620),(71,8117414157133011845148),(72,141304223744096),(73,70730388551099425590353965),(74,141303955857534),(75,11678236816),(77,141304224751742),(78,21104029974472660134309260254442102790),(80,141304224292990),(81,16643981353),(82,130870905743551643613831174),(83,564558387811657079254677684249),(84,76473708540480346309533724),(85,563000534916046884),(86,16980025388),(87,15301861441),(88,105015911309438),(89,68913457754033520696860697),(90,1153025969956569190),(91,139101979770924),(92,106115691372670),(93,106115691405438),(94,37783396506507135588950045),(95,9445588736539574124646),(98,105015642808446),(99,572025880273682477),(101,991318),(103,11879571501),(104,206716307021921),(107,109963377942630),(108,29232575284770681441752368436497595491057251008518),(109,136352327786616),(110,1153060608599924780),(111,564567155734024164633257279516),(112,1071985916480692268),(113,693315334461316681952359850009),(116,124826276785102180816691225),(117,10000310300),(118,846779546027933740),(119,131407411134566),(120,13422764072),(121,141303955308640),(122,141300197212256),(123,122606217838688),(124,9334381299257760227349),(125,14831845404),(126,69218234967719484525551652),(127,125352849211457),(128,974901),(130,10604445847),(131,63144577091455758270603334582184124422),(133,106115691405456),(134,16711630906),(135,140753461821566),(136,562982392571469860),(137,520003635142338116702095508980667689304070),(138,140752388079742),(139,8744810659159710703764),(141,8523653185),(142,34896853227520455359760595800987787470358716661764),(143,1071961175321722977),(144,140752790159460),(145,131407344418943),(146,1157563659343356001),(147,125907571597356),(148,16644866148),(152,1135013219238117496),(153,88521089064988),(154,125905155678252),(156,17181909191),(157,6936818031716192993324),(158,819721658608042009),(159,121506840666140),(160,14832738332),(161,1026909785482362908),(162,9298023808193997938717),(164,16711581748),(165,16980353052),(166,572025876515233824),(167,106113677860892),(168,88520954880028),(169,88521089130524),(170,106113677795356),(171,106113677910044),(172,88521357598748),(173,16912449657),(174,139100904849436),(175,8117414157133414563868),(176,8120901657),(177,623990998330176988236791726125),(178,16980410468),(179,9298010295745848385565),(181,8449500598552899870822),(182,465525886210939919320342479406998919233552),(183,140754468438044),(184,96725650673923516201844767),(185,1071978769655718014),(186,14564270176),(187,125357278830692),(188,427414925790639929054189556803002207272983),(189,84628017435285878737109000),(190,115464000900497403604779039),(192,16711589928),(194,240188175608678257885429604377),(195,126941823042827803957633030),(196,972885281919991836),(197,83571004481560),(198,869299194237894807),(199,51344007512726368946235315768919498780),(200,89069904560156),(201,12885745728),(202,1153052359041409150),(205,136902151168096),(206,66497856896837420581224476),(211,141304224292960),(212,130307900112998),(216,136354743484457),(217,14462684238689358585862),(218,4686036004056120909879),(219,8818399452329718145069),(221,136903694205024),(223,12080578612),(224,106115557187628),(231,106113677393948),(233,1387141124380270633),(234,106113677860960),(235,3800322047248498573353),(238,309514328707733704327517413382),(240,125354527105048),(242,572025880273846360),(246,788221205262131244),(253,102815276302364),(259,991299),(260,75264081785129364494925976),(264,125905155432492),(268,5608481266640972120088),(269,1139536614571647020),(273,93096623032126379108245529),(278,100616522457190),(279,824250551634100326),(282,15975173135896802664489),(284,77379369995618929576386656),(285,103916398542876),(289,869298094726373546),(290,15369576492),(295,102816082649132),(298,129205167022124),(300,1765436344710070278),(301,846779546498056343),(303,9335083931177501794368),(305,1072086601833347569394869575686),(307,2474746155117036705663966530387993),(309,84628386433217749590450201),(311,130855172620390),(314,106115556016156),(316,6936768498718703976492),(317,572023679639543848),(321,1139523418283835436),(324,16980484140),(329,16644866168),(330,141303955857504),(333,4612172457769041379369),(338,83571004612648),(341,12147925020),(349,15827941476119320141841),(353,126035128678110234067312646),(354,119695462350815829554339846),(360,2535600811264852208619538729869318),(363,136903761535072),(366,12685058088),(367,4612172439626294001684),(373,109959283679257),(378,16979787800),(379,65289115526649130328825958),(380,106115557138476),(385,16711688288),(386,2535600811265627021416828173131782),(388,855785096552390808),(389,4686035973816061370409),(390,4612235486722341052457),(391,623997042553230498637841760301),(392,1031424932129742981),(402,131403116503085),(408,623997042553117906994400174105),(439,10872717433),(442,139104127393836),(445,106115691372688),(452,14563876960),(453,1117023015084687404),(460,130307497500716),(463,1867897),(465,106114751643692),(466,262470491963644309505084358662),(470,1387210952025743396),(471,6862751811348434706477),(477,109963377418294),(478,108863866290278),(501,130307900350508),(503,1135037413930401837),(508,15369281580),(513,1121522214787137688),(515,169328347652115),(516,855784545454309478),(528,9335174027361385979948),(532,869295345544495252),(533,1917132),(536,74960411407617964070862950),(540,1058450378654703660),(548,14832738400),(557,175928370536465),(559,129207985537068),(563,1121522214786998420),(565,114912455172192),(566,125907840032812),(569,108863866314854),(570,16711753912),(579,1387138925356883993),(589,9445723876418527690848),(594,109961364316249),(595,9445732885817342558304),(597,14966571105),(598,1157563659343888481),(610,8523358249),(614,16711688345),(620,15906676780),(621,9482747978850074370150),(622,77379369959587935748825184),(623,14610114065644726231046),(626,15839568053),(634,139101174472748),(642,1058437182904361004),(645,139102986403884),(648,1135037413930541101),(651,828762947690102857),(657,262470491963644302907209203716),(659,66498889928031742979252372),(662,140754468773984),(666,12148031637),(673,15369576629),(674,13221798050),(678,103366643703852),(679,945841807353975290509101285478),(680,129757741097004),(683,1139547609687924924),(737,15369707701),(739,4612235516959917588512),(740,38388006895661207014055961),(742,126041880452183827153264681),(743,1860069663393112117),(746,572025876515315760),(747,563000534916046868),(752,208915733127217),(754,1076464776895717551),(778,1153058406758015072),(783,4612231018859996078168),(790,1860056471937966135),(832,1825580282690812405835944039596036),(837,1139541011543195688),(843,3547417),(868,3514649),(869,208915598884965),(884,3219755),(892,37783396389402547207905321),(896,3547445),(902,3383611),(913,3547457),(918,309521886043776935682948923472),(922,3383639),(926,10872717379),(928,13355991172),(933,208915598762029),(939,3514721),(940,10872717352),(946,125355198283876),(953,89070643478552),(977,1396149973036736534),(998,125352715067432),(1051,15705145384),(1103,109963646017594),(1109,12483231802),(1149,16643981413),(1175,12987079838376689066057),(1176,83571004678233),(1183,3416373),(1184,544983936980631572),(1189,208915598770235),(1190,3449141),(1194,169328482099220),(1201,3383607),(1206,140754199961753),(1207,3416445),(1210,169328750534676),(1211,3121461),(1213,1387164214258737193),(1217,208922041360492),(1221,119997251088368065889673222),(1222,1860053724232958002),(1232,1139547061073256568),(1240,3449209),(1241,3383679),(1248,16711614617),(1249,16711590041),(1253,15369707684),(1265,15839568073),(1270,15369576612),(1283,208915598639163),(1299,869297544769233046),(1303,12986944727088527310875),(1308,1031445275444060308),(1328,1387208744345378836),(1334,208915733127276),(1352,4612172442925231693872),(1364,1630311),(1378,169328482099236),(1389,2398355982999265525792),(1406,572025880273715288),(1407,125347882704933),(1410,103366643761215),(1427,12483076154),(1430,13904122818233013486354436),(1445,1139541012684046376),(1446,1638503),(1452,136903694672053),(1458,1139541013222031412),(1465,1261056275853246471),(1466,140754200043703),(1482,1720444884563222575),(1485,1441187618846269481),(1519,16711606425),(1525,4685909891718796730393),(1544,1387141124380139545),(1563,125907571744931),(1564,17181909193),(1568,99516875636776),(1573,12986944728738331959328),(1585,1067482317055287450),(1587,15839568089),(1613,208915733127269),(1626,25502392427),(1637,17181909145),(1645,208915598680155),(1660,1711437685778554909),(1664,10403119255),(1677,208915733127213),(1679,855785096552341656),(1695,1153058407294967991),(1698,1638599),(1709,136355146989688),(1721,1693423287000637465),(1722,1067482317055295675),(1732,119997251088368065554128902),(1748,16913072252),(1757,12214411318),(1765,16711737528),(1786,846777347407552660),(1796,4686035973816061370404),(1801,10604470301),(1805,52178243294709244506054344116218904602),(1811,1121522216062230676),(1827,15705350341),(1835,1867976),(1840,16711884896),(1853,175926222970927),(1859,572025876515373101),(1861,139104864895017),(1873,16980418761),(1914,1441187618846335017),(1915,109963243364404),(1921,10201538584),(1930,109961364168728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2467433 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x312c03ac0e90ea1 0x224448188df09ee 0xa443b8317095e 0x9e429380690926) (w 0xcfc09f813302a6 0xa4085824f07ba 0x6640108275007e 0x25c1d1814f0ff6)) (q (w 0x22f4006815502ae 0x9d418b808480d3 0x8401f8033013f 0x22f4006814f0ff6) (w 0x148a019c069114e 0x133c41e81f1196a 0x187c06680d512de 0x1ec4a0877715fa))) (q (q (w 0xcc48c8d730946 0x1fec03488a70592 0x23343e7800d029e 0x21dc0b2891b0202) (w 0x8445e803f0052 0x133405387fa801b 0x10ac12a807f117a 0x50c45e827500f2)) (q (w 0x10ac12a82431122 0x9d40fd80df0282 0xfc0b28125117a 0x2242019c00d0042) (w 0x13dc5138c4b00ea 0x12bc481810511be 0x9e42938493024a 0xcfc09f813302a6)))) (q (q (q (w 0x55c3fd8097049e 0xf641ea83db02aa 0x21dc0198199029e 0x9d401f81650052) (w 0xce0068021117a 0x6bc19b8a2f0d01 0x7c408e800b08d2 0x1d5c0be8b95107a)) (q (w 0x15e438689b30e02 0x1e4c3c880cd01aa 0x175c055842b0f0e 0x23343e784c7140e) (w 0x8430b803f0202 0x21dc01988a70592 0x1fec0b2891b0052 0x1ba005c8bd099a))) (q (q (w 0x34045f58891062e 0x23c0af80731206 0x9d401f80790016 0x1fec01988a70042) (w 0x142005c8bd099a 0xdec68f883d0576 0x22441d283170132 0x63c0be8b95196a)) (q (w 0x132438689b30f1a 0x1bfc4a684c7099e 0x3244ba85d70dee 0x1f3c26687fb0016) (w 0x9d401f8101119a 0x229c1648021117a 0x246c01488770066 0x494006400b82ca))))) (q (q (q (q (w 0x59401f80210016 0x2fac18488908017 0xf541ec87fb1206 0x229c005814f117a) (w 0x22f401f800d0066 0x3bc070400b8042 0xb1c58281d70536 0x246c18c8891107a)) (q (w 0x10ac12a823b02ca 0x21dc00580190ff6 0x10e2006c4c70052 0x34097825b0162) (w 0x7ec21580df04aa 0x12cc02d823b00f2 0x21dc00580190ff6 0x5e43d1400d8052))) (q (q (w 0x258c386859f19b6 0x8d438c8a910f26 0x20f41bc8ef50572 0xfc46683191122) (w 0xb2400580190ff6 0x246c30e802910ee 0x1ba470d402182ca 0x2e6c0f882590186)) (q (w 0x1c0b8845b01b2 0x1e4c2bc870d0e46 0x175c055842b0f0e 0x1f3c2638141140e) (w 0xb24005803f119a 0x229c30e802910ee 0x2702003c1651236 0x1fec00688a70042)))) (q (q (q (w 0xa443b800b0032 0x25c11d80ec801b 0x34019c15102b2 0x21dc00580190ff6) (w 0x87c0f640698052 0x9c56d81ef0eca 0x224401683790056 0x12140b2891b119a)) (q (w 0x2c00c87fb00b6 0x5a013c02910ee 0x12ac01380c50bca 0x229c01084b3000e) (w 0x5440ac809700d2 0x1fec01f800d0332 0xa443b800b0032 0x1e00580ff0252))) (q (q (w 0x1f3c2d08aff0011 0x246c0148877119a 0x5dc45e800702ca 0xc0c45e400b9122) (w 0x6c401488770032 0x482006c7fb107a 0x21dc46687fb05a2 0x59448d87cf0052)) (q (w 0x341688919012a 0x2c3fd8019117a 0x246c00388cd0f9e 0x2244014887702ca) (w 0x246c185883c8017 0x21dc44882c702ca 0x2e00580070052 0x1fec0d880f312d9)))))) (q (q (q (q (q (w 0xa443b88bd0032 0x6c2006c83d0016 0x20f400680f50c2a 0x2f7c005400d8016) (w 0xa443b80190ff6 0xc3c0801c802f 0x59448d80171232 0x21dc57f883d001a)) (q (w 0x2dd2001c0070052 0xc45e800b012a 0x22f2001c83d0362 0xe41e8003098a) (w 0x20f40058317009d 0xe41e81b10006 0x1c6c4c58e7b0589 0xae40c382c3129a))) (q (q (w 0x23343e78891000f 0xa443b81651236 0x2e45e883d0006 0x21dc00c80230ff5) (w 0x22f400581b10052 0x240a006c83d0017 0x237c00bc05302f6 0x1bfc36480d3107a)) (q (w 0x21dc4488003090e 0x13343fd8c390052 0x20f40d8800d01ea 0x8407a86148043) (w 0x3641e81b1001a 0x1782010c0b1060d 0x22f405285d50f26 0xa443b88cd0f9e)))) (q (q (q (w 0x5a011c1651236 0x133436287fb01a6 0xc46687cf0586 0x8c0b2891b10ee) (w 0x237c014800d1122 0x5e41e81b1107a 0x6c4006805d0045 0x66c448883d002e)) (q (w 0x2e41e81b10016 0x20f445e87cf03b9 0x59448d80030016 0x36466802910ee) (w 0x6940c24017899a 0x21dc46f80170ff6 0xc00584d30052 0x8e41e81651236))) (q (q (w 0x1b1426680e30ff5 0x23343e788910586 0xc005802910ee 0x3441e81651236) (w 0x3404a80231a7e 0x1fea006c83d0362 0x2c00680170166 0x5e00181651236)) (q (w 0x26c400b801d1231 0x2c0068cf90f1a 0xe0b2891b0006 0xc47d82d70375) (w 0x54460400b873e 0x5e2b58002801b 0x20a40c085671081 0x5c41787e50032))))) (q (q (q (q (w 0xd0a005c0030016 0x384c0ca80b1036e 0x18f4141868a803b 0x9e1cf88408047) (w 0x1611d80050275 0xa600f80470ffd 0x2a016c3150109 0x2e00188fb0606)) (q (w 0xf7c0b380cf0039 0x75418a80b907c6 0x11ac26e401d81ea 0x2e1cf800a807f) (w 0x1fca023c0ef021d 0x1e1a027c56908ea 0x18c41bb812d0b9e 0x4c263833b00b2))) (q (q (w 0x1cc41b808f04aa 0x16c019800500f2 0x12cc3e6882903f6 0x2340608954800b) (w 0x6cc4b18701165a 0x7d43c387930342 0x171c15682bd0406 0xde4548802b1296)) (q (w 0x4043d488310c3a 0x20b411d80048057 0x2c001882b0056 0x945ef87cd1052) (w 0x5c42087e51086 0x20c4004882a800b 0x8045ef88290f52 0x20a40128003000a)))) (q (q (q (w 0x210c42087cd0fca 0x98c0334005802e 0x1426986310f26 0x20c400188410f9a) (w 0x2c42187e50f52 0x159c00b8829004a 0xc1441c40058006 0x39c62082f28057)) (q (w 0x2104415802b05ba 0xb740c080e71bea 0x1ea442187e5000a 0x2c01280171062) (w 0xbbc03282aa800b 0xb740c0800f1082 0x20bc42180191052 0x2c0028109002e))) (q (q (w 0x18f45a5863e800b 0x26c66587e48017 0xe7c00b8841000a 0x20a40c08026800b) (w 0x5c41780050032 0x3e2668840800b 0x2102019c1811081 0x30e472b40538642)) (q (w 0x164208005012a 0x166255832502e5 0x161cf80170009 0xb202dc0a102dd) (w 0x284020402d84ea 0x14e02987e48083 0x2102032c3171081 0x1944154067803e))))))) (q (q (q (q (q (q (w 0x30e4337830e80d3 0x1340068293099a 0x11d2037c0050816 0x15ac4154075863a) (w 0x1c0418b8ac500f3 0x804365879308ea 0x1ec03a81be80f7 0xc026800d0526)) (q (w 0x395c002806f0c2e 0x23a037c0030ace 0x66c42040758322 0x121c4bb8c9a80f7) (w 0x3203fc003000a 0x69c011400d809a 0x224028402389ea 0x73c24d84a7006e))) (q (q (w 0x20ac03f80fb04ea 0x19c14a8e610292 0x141cf884100f6 0x1f9403780231086) (w 0xe7c02e88408047 0x133401340238046 0x46c41740238046 0x15ac00280030046)) (q (w 0x4c440040238006 0x3c02787fe806f 0x3e00b800300a6 0x20ac002827b0045) (w 0x142a007c00f002e 0x1360a5806f04ea 0x1401684cd0249 0x1d2027c06f0046)))) (q (q (q (w 0x145c24a872d098e 0x1430b806f09ee 0x8c23280030b36 0xf54117830680a3) (w 0x1fdc028815702aa 0x1fcc037809f04ea 0x1463ff831708ea 0x14406482df0431)) (q (w 0x1bc01481bf03fa 0x7843f280030b36 0x134007804f1002 0x1462af8840809f) (w 0x13c022804f099a 0xc5c23a8f14808b 0x13c02281e10ffe 0x1bc0ce400f801e))) (q (q (w 0x1e1c0748838808b 0x9d402284c70c52 0x8c002861700de 0x116001859b001e) (w 0x1bc13a854d0eb1 0x395a022c04501d6 0x4fc13c8527095e 0x93c19f81530266)) (q (w 0x5541d1810b012e 0x1bc13a804502ae 0x1c0401d8112808b 0x1e4c4b1870d1366) (w 0x114086894b0f0e 0x14001859b1082 0x1bc00b8067037e 0xc23a83ba8077))))) (q (q (q (q (w 0x5c01d889500d2 0xee1cf80171086 0x29b4022c59b0005 0x3c6b9877712de) (w 0x15b442180050046 0x11d472b400f8006 0x1764208065009f 0xc2b5800f0076)) (q (w 0x15b4418400f809a 0x99a01dc00f0006 0xfa41f388d30c2e 0x4043f880050046) (w 0x7c0a48885058e 0x52c2ab404d80de 0xc5c027406584ea 0x23442668065009a))) (q (q (w 0x3e037800f0076 0xee00280af1185 0x2a2022c00f008a 0x344001404f82ba) (w 0x29b43c689b10046 0x3c002803b008a 0x1bc0028605009e 0x3c006800f0046)) (q (w 0x274483400f800a 0x2104011800f0fae 0x1bc1cf8029003e 0x9546ad403b800a) (w 0x22ac1bb833b016e 0x24944838beb006a 0x3417c80230076 0x7c44a8029000a)))) (q (q (q (w 0x1fda014c39f00de 0x133423a87f3125e 0x1400680530046 0x25ec2438841073e) (w 0x1e4c3c887010eae 0x3c01184d319f2 0xd60018005073e 0x242413580e90d85)) (q (w 0xee002800f0046 0x1bc0e0866f0015 0x2e002839f001a 0x1334005803b1001) (w 0x1401a800d004e 0x2e1cf8029037e 0x140118beb1071 0x14c00080368077))) (q (q (w 0x2c59380270076 0x1401a800d0006 0x5c1cf8029037e 0x1082000c00300f2) (w 0x34037837509ce 0x3742158005073e 0x174006400b8cde 0x5c013c005073e)) (q (w 0x172400240018002 0xc0fe800f0046 0x524469804d004e 0x13343f8806f003e) (w 0x141cf800d11a2 0x4468800b0002 0x14037839f001a 0x20a2001c5330003)))))) (q (q (q (q (q (w 0x1607880010a86 0x2e29e83f702c5 0x15cc002c0051081 0x2002c0050146) (w 0x56c492400b8016 0x5e1fc8000801f 0x1fca011c53b0001 0x15cc07840278316)) (q (w 0xd62b9882a8053 0x4a01bc5430001 0x1dc039837b0812 0x73c0af808f1a02) (w 0x48c137403b84ea 0x1841d140458a0a 0x13e1f88000809b 0x2029c5390001))) (q (q (w 0xfdc000405d87fa 0x1962d7800080c3 0x2033c3990001 0x84c00040698416) (w 0x1ce29e800080df 0x203ac3eb0001 0x2684000407796ca 0x1ee4f6800080f3)) (q (w 0x203fc46d0001 0x391c00040859d46 0x2364e580008113 0x2047c4030001) (w 0x319c000409988be 0x27e07e8000813b 0x2052ca390001 0x389c00040a78622)))) (q (q (q (w 0x2ae2e180008153 0x2057c25f0001 0x278c00040b389ca 0x3062338000816f) (w 0x2061c21b0001 0x4d400040c5822e 0x33e26c8000819b 0x2068c5510001)) (q (w 0x82400040d58716 0x376108800081b3 0x2031c0630001 0xc03640df824e) (w 0x1ae03580008007 0x2036c2450001 0x6c00040e1986e 0x38e0b580008037))) (q (q (w 0x4a000c52d0001 0x29c214806980d2 0x1bc03940a781ce 0x1414215406f80ba) (w 0x39e051884081cb 0x18346e580e30129 0x36404740e3863a 0x1840d483ee81b3)) (q (w 0x7c06c80730046 0x1bc03489c301c6 0x7c0558b58803f 0x160028149003f) (w 0x1a604c808900e5 0x12940f2406f802e 0x263204cc07b0b42 0x1841f785790006))))) (q (q (q (q (w 0x8c3808073080e 0x7cc0ff87870f26 0x4042d0805514da 0xb1c3ff87d70c2e) (w 0x140378099112a 0x185c16380548007 0x168409e81e480ab 0x225204cc0550fd6)) (q (w 0xc0f7809900aa 0xe007806f000a 0x5e0f78e09002d 0xb1c00b807b0051) (w 0x3c0738035000a 0x3343a08472802f 0x64460405581ba 0x187c083406f8ffe))) (q (q (w 0x1ddc4b787810e02 0x2a04cc1010c0e 0x2e034801700f6 0x1ddc2b982a50c0d) (w 0x4040f78ac5127e 0x6e00d814880d3 0x1a401a4015802a 0x2ba005c0050016)) (q (w 0xd614486430186 0xa2034c0b70051 0x39c00180af810a 0x2dc0568ef68007) (w 0x15c01a40ad8512 0x6402088b3105e 0xd614480b7015a 0xa401b8077016d)))) (q (q (q (w 0x22cc111805a8083 0x6406980f9110e 0x1e04380808514c2 0xd402081010c0e) (w 0x201acf031262 0xc00580350122 0x7940ad400181ce 0xe05b858f0946)) (q (w 0xc400893103c9 0xdba001c0b70b1e 0x8b4022400b819a 0x3514005801300c6) (w 0x33c001800101a2 0x1ea42bb87c08017 0x25bc3c087010022 0x2c6d48d730eee))) (q (q (w 0xc01380050006 0x4c035889e8007 0x3ec01d80c912ea 0x181c3c0870101a2) (w 0x2e080806d05d6 0xb0c416806b0025 0x2c0698c1116e6 0x1a5c380877701a2)) (q (w 0x1b417586070f02 0x401280cf0202 0xe00280190006 0x1fc11680cd01c9) (w 0xe001815a8017 0x4605b82eb018d 0x442c7816103c9 0x39c781800302b6)))))))) (q (q (q (q (q (q (w 0x2102008c0af0007 0xc00880279d16 0xc10388d08007 0x462bb88c68007) (w 0x33c068800b0025 0x5b201ac0010017 0x1cd44b784cf0e96 0x1ea43ba87770df2)) (q (w 0xf403e80810106 0x264303861f0072 0x140ad84a30202 0x2240294039806a) (w 0xc05c80f5008e 0x73c24d403b8002 0x29421e802f010e 0x1ec0ba842b0a22))) (q (q (w 0x3d4023803b0052 0xb5400080030172 0xd40028039005f 0x3c0c0028019004a) (w 0x3bc08f8c62806b 0x1ddc38085cc8073 0xd4073403b8f02 0xde01b8028806b)) (q (w 0x1ec06f80dd0e79 0xd446888310022 0x128c01d8606807b 0x2dc2c7803d005e) (w 0x6445888310022 0x234c01b886b0202 0x4601a88d10fe2 0x1e4059402f8082)))) (q (q (q (w 0xbe008802f037e 0x405c80470855 0x19400180110142 0x94013801100d2) (w 0x4417a802f0032 0x14c06685448003 0x37403940038046 0x1d041de401180ba)) (q (w 0x4600881c10a9a 0x163c0da8dbb110d 0xc6d486051156 0x7c00a806d0022) (w 0x35c01140118002 0x3240544019816e 0x7bc239805f1a8a 0xfbc288806100e6))) (q (q (w 0x35d2013c01f0292 0x22c6e583d707a6 0x7c00a80270b0e 0x210c2ba8330805f) (w 0x20aa01ac01f002a 0x22aa01bc62d03a6 0x22c01b8139005e 0x1e1c3c985870e02)) (q (w 0xd430b862b004e 0x181400880190b1e 0x46000801f0292 0x182c09c84730119) (w 0x44013c0950033 0x46000801f002a 0x22c26d85870139 0xc5c5ba8dcb0c22))))) (q (q (q (q (w 0x440668772805f 0xc400f8015005e 0x382400080530046 0x1fac163802303de) (w 0xbc00888010292 0x8e000801f002a 0x8c3f2830d019d 0x1fac16388010c2e)) (q (w 0x52400a802f0022 0xbc0138001003e 0x46000801f002a 0x4017866f0031) (w 0x2ac30540198022 0x6400680150136 0x600086050022 0x49401680bd0195))) (q (q (w 0x37c1b7400d8be6 0xe240ea82f70052 0x163c00b8001001a 0x125c063400d80d2) (w 0x4a008c5731072 0x29b43c389b30a9e 0x75417b80690b1e 0x418a80110712)) (q (w 0x5c00686170be6 0x20da006c0e702b6 0x2dc03380750ae6 0x3406d80138052) (w 0x7bc6c484de802f 0x1c04027807b0312 0x20c43c983870052 0x346c0a68e870f52)))) (q (q (q (w 0x400883890ae6 0x5c0ad8005004a 0x1ea006c00d01b6 0xa008c02900aa) (w 0x312001c01101aa 0x1c40f7809f0072 0x13c25880b700f6 0x2ec00280290002)) (q (w 0x25dc1d64011801a 0x1c42c781ef0c62 0x13c25880b700f6 0x4400280290002) (w 0x20c4015401182b6 0x15cc01287a91056 0x39c001801102b6 0x25c22482388023))) (q (q (w 0x45405a80f70856 0x3d40ea80bb008e 0x2b1200bc0010712 0x6240f78187129a) (w 0x15c4419804f00f6 0x15cc41887a91056 0x56c00cc0010712 0x2200fc017004a)) (q (w 0x21042d081f7000e 0x1f5c4688925112a 0x3400b8025003e 0x1e00280110006) (w 0x129c02480f7017d 0x75407a8389007e 0x25343c689830002 0x1ec2c781ef075a)))))) (q (q (q (q (w 0x39c0ad8029016e 0x340088007000a 0x5e00c80248013 0x9400b83af1129) (w 0x140038009001e 0x10c2001c0030022 0x3540684007862a 0x2e40008013000e)) (q (w 0x632003c003001a 0x84513810300b2 0x2605c8001062a 0x1684416804b1071) (w 0x1407381010ae6 0x3400180070012 0x1b40264007801e 0x72004c001062a))) (q (q (w 0x2240c48009014e 0x3d40ea804707c6 0xc5405c80070712 0x1e001800d0002) (w 0x1022004c00b0005 0x45425580930206 0x405884ad008e 0x240038003001a)) (q (w 0x4440f7807a8017 0x56c2b9882d0052 0x22ac0fb8110801f 0x2c00789251082) (w 0x10a005c009000a 0x51419d8d7503d2 0x13c05b807b0312 0x2c400083890052)))) (q (q (q (w 0x2c07382d5001e 0xc0038009000a 0xe07380af001a 0x1334002c9c30029) (w 0x156c000c0010006 0x1e00080510007 0x40038aa9011d 0x45a68007099a)) (q (w 0x2e00081930013 0x2c00d806f037d 0xca005c0030012 0xe001800b0146) (w 0x2c06080e10a69 0x140008003169a 0x70012 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h52 h56 h58 h64 h73 h84 h105 h107 h109
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2467433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3958,(R u1 Z3 1),(R u1 Z3 1)⟩,Z882,Z1765,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z311 7),Z4034,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1128,(R u106 (R u105 Z2152 105) 106),Z3321⟩,⟨⟨Z519,(R Z4140 u107 107),Z519,Z519⟩,(R Z1366 u28 28),Z2406,Z3570⟩,⟨(R u7 Z723 7),Z1558,(R u37 Z2716 37),Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3977,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R u37 Z1874 37),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z340 7),Z4054,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),Z2241,Z3372⟩,⟨⟨Z582,Z4160,Z582,Z582⟩,Z1439,Z2475,Z3618⟩,⟨Z768,Z1583,(R u56 Z2768 56),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3996 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u101 Z1936 101),(R Z3208 u125 125)⟩,⟨⟨(R u1 Z389 1),Z4076,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R u37 Z2284 37),Z3427⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R Z1498 u89 89) u125 125),(R (R Z2593 u116 116) u122 122),Z3727⟩,⟨Z791,Z1614,Z2806,Z3915⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4015,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1076,(R u56 Z2025 56),Z3291⟩,⟨⟨(R u106 Z479 106),Z4109,(R u106 Z479 106),(R u106 Z479 106)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2369,Z3501⟩,⟨Z694,Z1541,(R u52 Z2655 52),Z3780⟩,⟨(R u1 Z821 1),Z1656,(R u56 (R u52 Z2872 52) 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3962,(R u1 Z17 1),(R u1 Z17 1)⟩,Z897,(R (R Z1817 u97 97) u107 107),Z3097⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4039,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),(R Z2191 u41 41),Z3325⟩,⟨⟨Z546,(R Z4145 u107 107),Z546,Z546⟩,(R (R Z1390 u89 89) u123 123),(R (R Z2434 u107 107) u109 109),Z3578⟩,⟨(R u71 Z739 71),Z1563,(R u101 Z2736 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3981 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,(R u106 Z2260 106),Z3382⟩,⟨⟨Z591,Z4167,Z591,Z591⟩,(R Z1444 u84 84),Z2487,Z3645⟩,⟨Z773,Z1588,Z2784,(R Z3899 u84 84)⟩⟩,⟨⟨⟨Z153,Z4000,Z153,Z153⟩,(R Z1046 u5 5),(R u101 Z1941 101),Z3231⟩,⟨⟨Z440,(R Z4087 u107 107),Z440,Z440⟩,(R u57 Z1242 57),Z2332,Z3437⟩,⟨Z665,Z1529,Z2639,Z3749⟩,⟨Z797,(R (R Z1630 u30 30) u64 64),Z2817,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z261,Z4019,Z261,Z261⟩,(R Z1098 u30 30),(R u56 Z2031 56),Z3297⟩,⟨⟨Z483,(R Z4116 u107 107),Z483,Z483⟩,Z1331,(R u106 Z2373 106),Z3519⟩,⟨Z702,Z1545,(R u56 (R u52 Z2659 52) 56),Z3829⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,Z1831,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z327 71),Z4044,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R Z2196 u41 41),Z3333⟩,⟨⟨(R Z567 u28 28),Z4150,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1423,Z2448,Z3596⟩,⟨(R u71 Z746 71),Z1569,(R u56 Z2754 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3985 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z964 u84 84),(R u37 Z1908 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4065,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1195 56),(R u106 Z2264 106),Z3388⟩,⟨Z596,Z1461,Z2511,Z3666⟩,⟨Z777,Z1592,Z2797,Z3903⟩⟩,⟨⟨⟨Z159,Z4005,Z159,Z159⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R Z3235 u64 64)⟩,⟨⟨Z451,Z4097,Z451,Z451⟩,(R u57 Z1250 57),Z2344,Z3446⟩,⟨(R Z678 u30 30),Z1533,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3758⟩,⟨Z801,Z1638,(R Z2855 u120 120),Z3928⟩⟩,⟨⟨⟨Z284,Z4024,Z284,Z284⟩,Z1112,(R Z2058 u120 120),Z3306⟩,⟨⟨(R Z487 u73 73),Z4122,(R Z487 u73 73),(R Z487 u73 73)⟩,(R (R Z1338 u89 89) u122 122),Z2382,Z3530⟩,⟨(R u7 Z707 7),Z1550,(R u56 (R u52 Z2664 52) 56),Z3840⟩,⟨Z866,(R u106 Z1752 106),(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3972 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z913 u84 84),(R Z1868 u116 116),(R u57 Z3110 57)⟩,⟨⟨Z334,Z4049,Z334,Z334⟩,(R u71 Z1163 71),Z2230,Z3341⟩,⟨⟨(R Z572 u28 28),Z4155,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1430,(R Z2459 u64 64),Z3614⟩,⟨Z758,Z1579,Z2762,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3991 u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u52 Z974 52),(R u37 Z1915 37),Z3204⟩,⟨⟨(R u71 Z368 71),(R Z4071 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1200 56),Z2268,Z3412⟩,⟨Z609,Z1487,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3719⟩,⟨Z785,Z1598,(R Z2801 u120 120),Z3908⟩⟩,⟨⟨⟨Z178,Z4010,Z178,Z178⟩,Z1067,(R u101 (R u71 Z1999 71) 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z462 u42 42),Z4104,(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2354 u42 42),Z3458⟩,⟨Z684,Z1537,(R u52 Z2651 52),Z3763⟩,⟨Z809,Z1651,(R u56 Z2863 56),Z3934⟩⟩,⟨⟨⟨Z293,Z4029,Z293,Z293⟩,Z1123,(R u106 (R u105 Z2145 105) 106),(R Z3315 u120 120)⟩,⟨⟨Z503,Z4128,Z503,Z503⟩,(R Z1362 u28 28),Z2389,Z3564⟩,⟨(R u7 Z716 7),Z1554,Z2700,Z3860⟩,⟨Z877,(R u106 Z1756 106),(R u57 Z3010 57),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,Z884,Z1773,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z312 7),Z4035,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1132 7),(R u106 Z2154 106),Z3322⟩,⟨⟨Z525,(R Z4141 u107 107),Z525,Z525⟩,Z1372,Z2408,Z3572⟩,⟨(R u7 Z725 7),Z1559,(R u37 Z2719 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u37 Z1879 37),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z341 7),(R Z4057 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2242,Z3373⟩,⟨⟨Z583,Z4161,Z583,Z583⟩,(R Z1441 u84 84),Z2483,Z3619⟩,⟨Z770,Z1584,Z2770,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3997 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1025,(R u101 Z1937 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z392 1),Z4077,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1231 u84 84) u120 120),(R u37 Z2285 37),Z3432⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R Z1499 u89 89) u125 125),Z2594,Z3743⟩,⟨Z794,(R (R Z1627 u28 28) u30 30),(R u56 Z2808 56),Z3916⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4016,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1088,Z2026,Z3293⟩,⟨⟨Z480,Z4111,Z480,Z480⟩,Z1325,Z2370,Z3510⟩,⟨Z699,Z1542,(R u52 Z2656 52),Z3805⟩,⟨(R u1 Z823 1),Z1657,(R u56 Z2875 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1818,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z319 71),Z4040,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1141 7),(R Z2193 u41 41),Z3327⟩,⟨⟨Z547,(R Z4146 u107 107),Z547,Z547⟩,(R (R Z1391 u89 89) u123 123),Z2435,Z3579⟩,⟨(R u71 Z740 71),Z1564,(R u101 Z2742 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,Z1187,(R u106 Z2261 106),Z3384⟩,⟨Z593,(R Z1445 u84 84),(R u57 Z2493 57),Z3661⟩,⟨Z774,Z1589,Z2786,(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,(R Z1049 u5 5),Z1957,(R Z3232 u64 64)⟩,⟨⟨Z441,Z4089,Z441,Z441⟩,(R u57 Z1244 57),Z2333,Z3439⟩,⟨(R Z673 u30 30),Z1530,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3752⟩,⟨Z798,(R (R Z1631 u28 28) u64 64),Z2824,Z3925⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4020,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1100 u30 30),Z2048,Z3300⟩,⟨⟨(R u106 Z484 106),Z4118,(R u106 Z484 106),(R u106 Z484 106)⟩,(R Z1335 u89 89),(R u106 Z2374 106),Z3521⟩,⟨Z703,Z1546,(R u56 (R u52 Z2660 52) 56),Z3830⟩,⟨(R u65 Z849 65),Z1712,(R u57 Z2922 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3968,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z910,Z1848,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u71 Z330 71),Z4045,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2223,Z3335⟩,⟨⟨(R Z569 u28 28),Z4151,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1424,Z2450,Z3609⟩,⟨(R u71 Z748 71),Z1571,(R u56 Z2755 56),Z3879⟩⟩,⟨⟨⟨Z87,(R Z3987 u84 84),Z87,Z87⟩,(R Z966 u84 84),(R u37 Z1909 37),Z3198⟩,⟨⟨(R u71 Z365 71),Z4067,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1196,(R u106 Z2265 106),Z3390⟩,⟨Z597,(R Z1469 u30 30),Z2541,Z3670⟩,⟨Z778,Z1594,Z2798,Z3904⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,Z1056,(R u37 (R u7 Z1974 7) 37),(R Z3236 u64 64)⟩,⟨⟨Z452,Z4099,Z452,Z452⟩,(R u57 Z1251 57),Z2345,Z3449⟩,⟨Z679,Z1534,(R (R Z2646 u113 113) u123 123),Z3759⟩,⟨Z802,Z1639,(R Z2856 u120 120),Z3929⟩⟩,⟨⟨⟨Z287,(R Z4026 u107 107),Z287,Z287⟩,Z1115,(R Z2060 u120 120),Z3309⟩,⟨⟨Z493,Z4123,Z493,Z493⟩,(R (R Z1339 u89 89) u122 122),Z2383,Z3531⟩,⟨(R u7 Z710 7),Z1551,(R u56 (R u52 Z2665 52) 56),Z3854⟩,⟨Z869,(R u106 Z1753 106),(R u57 Z3000 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3973,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z914 u84 84),(R Z1869 u116 116),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z336 7),Z4050,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),Z2231,Z3351⟩,⟨⟨Z576,Z4156,Z576,Z576⟩,Z1432,(R Z2460 u64 64),Z3615⟩,⟨Z761,Z1580,(R u56 Z2764 56),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3992 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u52 Z977 52),(R u101 Z1933 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4072,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1201 56),Z2269,Z3415⟩,⟨(R Z621 u5 5),(R (R Z1495 u89 89) u125 125),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3721⟩,⟨Z787,Z1603,(R Z2802 u120 120),Z3909⟩⟩,⟨⟨⟨Z180,Z4011,Z180,Z180⟩,(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z465 u42 42),(R Z4106 u107 107),(R Z465 u42 42),(R Z465 u42 42)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u106 Z2366 106),Z3469⟩,⟨Z685,Z1538,(R u56 (R u52 Z2652 52) 56),Z3764⟩,⟨Z811,Z1652,(R u56 (R u52 Z2865 52) 56),Z3935⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4031,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1124,(R u106 (R u105 Z2147 105) 106),(R Z3316 u120 120)⟩,⟨⟨Z509,Z4129,Z509,Z509⟩,(R Z1363 u28 28),Z2392,Z3566⟩,⟨(R u7 Z719 7),Z1555,(R u37 Z2703 37),Z3861⟩,⟨Z878,Z1757,(R u57 Z3011 57),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3960 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,Z887,Z1788,Z3052⟩,⟨⟨(R u7 Z315 7),Z4036,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1135 7),(R (R u106 Z2169 106) u122 122),Z3323⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R Z4142 u107 107),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1373,Z2418,Z3574⟩,⟨(R u71 Z733 71),Z1560,Z2722,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u37 Z1880 37),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z342 7),Z4058,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),Z2243,Z3375⟩,⟨⟨Z584,Z4165,Z584,Z584⟩,(R Z1442 u84 84),Z2484,Z3620⟩,⟨Z771,Z1585,Z2771,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3998 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,(R u101 Z1938 101),Z3211⟩,⟨⟨(R u1 Z398 1),Z4078,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1233 u84 84) u120 120),(R u37 Z2291 37),Z3433⟩,⟨Z652,Z1527,Z2607,Z3745⟩,⟨Z795,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2811 56),Z3919⟩⟩,⟨⟨⟨Z247,Z4017,Z247,Z247⟩,Z1089,(R u56 Z2028 56),Z3294⟩,⟨⟨(R u106 Z481 106),Z4112,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1326,Z2371,Z3512⟩,⟨Z700,Z1543,(R u52 Z2657 52),Z3823⟩,⟨(R u1 Z830 1),Z1658,(R u56 (R u52 Z2878 52) 56),(R Z3940 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,(R u52 Z1824 52),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z320 71),(R Z4042 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R Z2194 u41 41),Z3328⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R (R Z1393 u89 89) u123 123),Z2437,Z3589⟩,⟨(R u71 Z742 71),Z1566,(R (R Z2748 u113 113) u125 125),Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z1905,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4063,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1191 56),(R u106 Z2262 106),Z3385⟩,⟨Z594,(R Z1446 u84 84),(R u57 Z2497 57),Z3663⟩,⟨Z775,Z1590,Z2788,Z3901⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R Z3233 u64 64)⟩,⟨⟨Z443,Z4091,Z443,Z443⟩,(R u57 Z1245 57),Z2339,Z3443⟩,⟨(R Z675 u30 30),Z1531,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3754⟩,⟨Z799,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2843,Z3926⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4022,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1102 u30 30),Z2052,Z3302⟩,⟨⟨(R u106 Z485 106),Z4120,(R u106 Z485 106),(R u106 Z485 106)⟩,(R (R Z1336 u89 89) u122 122),Z2375,Z3524⟩,⟨Z704,Z1547,(R u52 Z2662 52),Z3832⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 Z1749 106),(R u57 Z2925 57),Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3969,Z35,Z35⟩,(R Z911 u84 84),(R Z1865 u116 116),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u71 Z331 71),Z4047,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),Z2228,Z3337⟩,⟨⟨(R Z570 u28 28),Z4152,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1426,(R Z2456 u64 64),Z3610⟩,⟨(R u71 Z749 71),Z1572,Z2758,Z3880⟩⟩,⟨⟨⟨Z88,(R Z3988 u84 84),Z88,Z88⟩,Z971,(R u37 Z1913 37),Z3199⟩,⟨⟨(R u71 Z366 71),Z4068,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1197 56),Z2266,Z3395⟩,⟨Z598,(R Z1470 u30 30),Z2548,Z3716⟩,⟨Z779,Z1595,Z2799,Z3905⟩⟩,⟨⟨⟨Z163,Z4007,Z163,Z163⟩,Z1058,(R u101 (R u71 Z1988 71) 101),Z3245⟩,⟨⟨Z454,Z4101,Z454,Z454⟩,Z1288,Z2349,Z3452⟩,⟨Z680,Z1535,(R u56 (R u52 Z2648 52) 56),Z3760⟩,⟨Z803,Z1642,(R u56 (R u52 Z2860 52) 56),Z3930⟩⟩,⟨⟨⟨Z288,Z4027,Z288,Z288⟩,Z1120,(R Z2061 u120 120),(R Z3311 u120 120)⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,Z1341,Z2385,Z3534⟩,⟨(R u7 Z713 7),Z1552,(R u56 (R u52 Z2666 52) 56),Z3858⟩,⟨Z873,Z1754,(R u57 Z3002 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3974,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z916 u84 84),(R Z1870 u116 116),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z337 7),Z4051,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1169 71),Z2232,Z3352⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1433,(R Z2461 u64 64),Z3616⟩,⟨Z764,Z1581,(R u56 Z2766 56),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3993 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u52 Z980 52),(R u101 Z1934 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4073,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u56 Z1202 56),(R Z2274 u107 107),Z3424⟩,⟨(R Z625 u5 5),(R (R Z1496 u89 89) u125 125),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3722⟩,⟨Z788,Z1604,(R Z2803 u120 120),Z3910⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,(R Z1072 u69 69),Z2011,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z477,Z4107,Z477,Z477⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2367 106),Z3488⟩,⟨Z688,Z1539,(R u56 (R u52 Z2653 52) 56),Z3774⟩,⟨(R u1 Z814 1),Z1654,(R u56 (R u52 Z2866 52) 56),Z3936⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4032,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1126,(R u106 (R u105 Z2148 105) 106),Z3317⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,(R Z1364 u28 28),Z2394,Z3568⟩,⟨(R u7 Z720 7),Z1556,(R u37 Z2706 37),Z3862⟩,⟨Z879,(R u106 Z1758 106),(R u57 Z3012 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,Z895,(R (R Z1813 u97 97) u107 107),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1137 7),Z2189,Z3324⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4144 u107 107),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2430 u107 107) u109 109),Z3575⟩,⟨(R u71 Z736 71),Z1562,(R u101 Z2729 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3980 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,Z940,(R u37 (R Z1888 u5 5) 37),Z3158⟩,⟨⟨(R u7 Z343 7),Z4059,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R Z2244 u42 42),Z3380⟩,⟨⟨Z588,Z4166,Z588,Z588⟩,Z1443,Z2486,Z3644⟩,⟨Z772,Z1586,Z2773,Z3898⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,Z1032,(R u101 Z1939 101),Z3226⟩,⟨⟨(R u1 Z401 1),Z4079,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1239 57),Z2329,Z3434⟩,⟨Z653,Z1528,Z2613,Z3746⟩,⟨Z796,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2815 56),(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z258,Z4018,Z258,Z258⟩,(R Z1097 u30 30),Z2029,Z3296⟩,⟨⟨(R u106 Z482 106),Z4113,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1328,(R u106 Z2372 106),Z3515⟩,⟨Z701,Z1544,(R u56 (R u52 Z2658 52) 56),Z3827⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),(R (R u56 Z2883 56) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1825,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),Z2195,Z3331⟩,⟨⟨Z559,Z4148,Z559,Z559⟩,Z1421,Z2439,Z3591⟩,⟨(R u71 Z745 71),Z1568,Z2753,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R u37 Z1907 37),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4064,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1193,(R u106 Z2263 106),Z3386⟩,⟨Z595,Z1447,(R u57 Z2499 57),Z3665⟩,⟨Z776,Z1591,Z2796,Z3902⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R Z3234 u64 64)⟩,⟨⟨Z446,Z4093,Z446,Z446⟩,(R u57 Z1248 57),Z2343,Z3445⟩,⟨(R Z676 u30 30),Z1532,(R (R Z2643 u113 113) u116 116),Z3756⟩,⟨Z800,Z1637,Z2850,Z3927⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4023,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1109,Z2055,Z3303⟩,⟨⟨(R u106 Z486 106),Z4121,(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R Z1337 u89 89) u122 122),(R Z2379 u109 109),Z3528⟩,⟨Z705,Z1548,(R u52 Z2663 52),Z3833⟩,⟨Z864,Z1750,(R u57 Z2927 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3970,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z912 u84 84),(R Z1867 u116 116),(R u57 Z3106 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4048,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2229,Z3339⟩,⟨⟨(R Z571 u28 28),Z4153,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1427,(R Z2458 u64 64),Z3613⟩,⟨(R u71 Z751 71),Z1574,Z2760,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3989 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,(R u37 Z1914 37),Z3200⟩,⟨⟨(R u71 Z367 71),Z4069,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,Z2267,Z3397⟩,⟨Z599,(R Z1472 u30 30),(R Z2566 u58 58),Z3718⟩,⟨Z780,Z1597,(R Z2800 u120 120),Z3907⟩⟩,⟨⟨⟨Z164,(R Z4009 u107 107),Z164,Z164⟩,Z1060,(R u101 (R u71 Z1997 71) 101),Z3246⟩,⟨⟨Z457,Z4103,Z457,Z457⟩,Z1296,(R Z2351 u42 42),Z3456⟩,⟨Z682,Z1536,(R u52 Z2649 52),Z3762⟩,⟨Z804,Z1645,(R u56 Z2862 56),Z3933⟩⟩,⟨⟨⟨Z290,Z4028,Z290,Z290⟩,Z1121,(R u106 (R u105 Z2144 105) 106),(R Z3314 u120 120)⟩,⟨⟨Z500,Z4127,Z500,Z500⟩,Z1358,Z2388,Z3563⟩,⟨(R u7 Z714 7),Z1553,(R u52 Z2667 52),Z3859⟩,⟨Z875,(R u106 Z1755 106),(R u57 Z3003 57),(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3975,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,(R u37 Z1873 37),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z339 7),Z4053,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),Z2233,Z3353⟩,⟨⟨Z581,Z4159,Z581,Z581⟩,Z1436,Z2463,Z3617⟩,⟨Z765,Z1582,(R u56 Z2767 56),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3994 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z991 u28 28),(R u101 Z1935 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z386,Z4074,Z386,Z386⟩,Z1210,(R u37 Z2278 37),Z3425⟩,⟨Z628,(R Z1497 u125 125),(R (R Z2592 u113 113) u122 122),Z3724⟩,⟨Z790,Z1606,(R Z2805 u120 120),Z3913⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4014,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1073 u69 69),Z2022,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z478,Z4108,Z478,Z478⟩,(R (R Z1313 u30 30) u58 58),(R u106 Z2368 106),Z3491⟩,⟨Z692,Z1540,(R u56 (R u52 Z2654 52) 56),Z3776⟩,⟨(R u1 Z817 1),Z1655,(R u56 (R u52 Z2871 52) 56),Z3937⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4033,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1127,(R u106 (R u105 Z2150 105) 106),Z3319⟩,⟨⟨Z514,Z4131,Z514,Z514⟩,(R Z1365 u28 28),Z2401,Z3569⟩,⟨(R u7 Z722 7),Z1557,(R u37 Z2710 37),Z3863⟩,⟨Z881,(R Z1761 u97 97),(R u57 Z3013 57),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
