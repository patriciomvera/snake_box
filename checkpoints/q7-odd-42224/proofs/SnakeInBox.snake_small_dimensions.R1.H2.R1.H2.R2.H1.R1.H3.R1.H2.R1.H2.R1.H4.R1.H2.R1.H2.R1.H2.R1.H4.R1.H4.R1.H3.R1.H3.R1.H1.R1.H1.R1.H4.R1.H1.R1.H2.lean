import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2304844 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 14430150867) (lf 140203773485287)) (node (node (lf 927837191354318982) (lf 15302230116) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499191) (lf 14967087323) (lf 8523833435)) (node (node (lf 1677910025) (lf 17047347326) (lf 1677910025) (lf 1677910025)) (lf 140200551866551) (lf 123710025113761) (lf 1157564759124345056)) (node (lf 10805829785) (lf 110514274869385) (lf 7047028777) (lf 3375457))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 97318390292645) (lf 972894631594852500) (lf 9445818464107210014928)) (node (node (lf 7674638256168252833928) (lf 139650191573046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 335897) (lf 68725987057693) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 140750240579760) (lf 15369789603) (lf 3227927)) (node (lf 15235080355) (lf 1925325) (lf 16040960235) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 13892812828) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 9076798001593970114710) (lf 2056439)) (node (node (lf 14295408787) (lf 14362001475) (lf 14295408787) (lf 14295408787)) (lf 12685107357) (lf 8265136760400524181660) (lf 115457138711704186097745982)) (node (lf 85837127663781805736230924) (lf 55531042086981) (lf 1044961022799544484) (lf 3326269)) (node (lf 11611185285) (lf 15906480325) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 5973385241) (lf 7986798647)) (node (node (lf 87421443301523) (lf 138551887888456) (lf 87421443301523) (lf 87421443301523)) (lf 1564735) (lf 140202833862815) (lf 8658083937)) (node (lf 10805829783) (lf 1630279) (lf 9076870067985174806694) (lf 3293515)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 9298240007368015970476) (lf 11275395112)))) (node (node (node (node (lf 1597573) (lf 17046683655) (lf 1597573) (lf 1597573)) (lf 1044931881915941000) (lf 14430134419) (lf 9372026984762365821102)) (node (node (lf 5436088337) (lf 17047060606) (lf 5436088337) (lf 5436088337)) (lf 3691307031) (lf 14967070931) (lf 16980599003)) (node (node (lf 119307280507029) (lf 131955623329876) (lf 119307280507029) (lf 119307280507029)) (lf 140200551833759) (lf 8302034753247350751392) (lf 3252619)) (node (lf 10805813393) (lf 7969930299079227113608) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 97318390243469) (lf 103367511432038939215151174) (lf 9445818464106941382832)) (node (node (lf 14161191059) (lf 13893058618) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550600218) (lf 123709890978005) (lf 139105067180221)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (lf 565315) (lf 1876069) (lf 3211553)) (node (lf 55528088969251) (lf 1925315) (lf 16040943843) (lf 3457393))) (node (node (node (lf 110511187370117) (lf 131951865233436) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 5973401685) (lf 2056403)) (node (node (lf 10268876933) (lf 15302418532) (lf 10268876933) (lf 10268876933)) (lf 16980091067) (lf 1826911) (lf 140204310388959)) (node (lf 103914386137229) (lf 117111747322053) (lf 57731273482311) (lf 3195205)) (node (lf 1368103) (lf 15906480269) (lf 139104396091621) (lf 3359103))) (node (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 16174686377) (lf 123709622509781) (lf 16577781975)) (node (node (lf 118208171548823) (lf 14362001487) (lf 118208171548823) (lf 118208171548823)) (lf 69823216672815) (lf 9371954918371161129118) (lf 70926889525345)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 57731273498697) (lf 3375445)) (node (lf 2751782949) (lf 132505178579145) (lf 69826572574827) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 11543969816) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 51133264076869) (lf 62129722695761)) (node (node (lf 11879456909) (lf 12214460470) (lf 11879456909) (lf 11879456909)) (lf 135801968320663) (lf 1810525) (lf 17114816699)) (node (node (lf 88520954912905) (lf 126458199326806) (lf 88520954912905) (lf 88520954912905)) (lf 17248542909) (lf 9445746396616225063072) (lf 3547567)) (node (lf 15100813465) (lf 8560262142083443753096) (lf 132506789388457) (lf 3457381))) (node (node (node (lf 188423) (lf 92369446043676) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 103367511432038389123694614) (lf 974931)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 1126004373065261226) (lf 121510733455517) (lf 1153060609606779068)) (node (lf 981871590655615122) (lf 1614019) (lf 13134568226422340206628) (lf 3195179)) (node (lf 125905424130211) (lf 5436448837) (lf 9224444023324234498218) (lf 3506547))) (node (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 1369121227842846736) (lf 53332287348761) (lf 1040503)) (node (node (lf 14295474325) (lf 17046683715) (lf 14295474325) (lf 14295474325)) (lf 1548461) (lf 69825364451359) (lf 9445881521099197104318)) (node (lf 8117414155484147122316) (lf 125907571875973) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 96218610196643) (lf 778319) (lf 139104396091565) (lf 3473791))) (node (node (node (lf 9961593105864873607174) (lf 1409091) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 123709622509721) (lf 974937)) (node (node (lf 118209782210711) (lf 15302516836) (lf 118209782210711) (lf 118209782210711)) (lf 12819325087) (lf 106390194929471084095537232) (lf 17249067261)) (node (lf 8191210140627843104918) (lf 44535120453701) (lf 7047274537) (lf 3359063)) (node (lf 97318121824421) (lf 123709085524113) (lf 69826438324327) (lf 1105999)))) (node (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 837765199746654370) (lf 12544200348022960848916) (lf 111225898279994892218925104)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (lf 135252212498582) (lf 68725718605853) (lf 70926889492573)) (node (node (lf 972861642219094152) (lf 138553498501216) (lf 972861642219094152) (lf 972861642219094152)) (lf 17248526513) (lf 6778806307) (lf 3211535)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 1080992018976014504) (lf 3457383))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 8191327264458147414166) (lf 811091)) (node (node (lf 86321931657363) (lf 1597519) (lf 86321931657363) (lf 86321931657363)) (lf 68723570860061) (lf 139103322218701) (lf 69827243663423)) (node (lf 33537319477269) (lf 1613893) (lf 128108474425541) (lf 3359031)) (node (lf 125905692598437) (lf 14832771277) (lf 62129722662989) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 11274936360) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849705) (lf 6510288981) (lf 8523800679)) (node (node (lf 47832447000599) (lf 116561655005256) (lf 47832447000599) (lf 47832447000599)) (lf 16980091053) (lf 140202833862875) (lf 8658083965)) (node (lf 6375596059) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 3490121)) (node (lf 127005338443943) (lf 1827023) (lf 130307497500845) (lf 10201653272))) (node (node (node (lf 1302663) (lf 1695916) (lf 1302663) (lf 1302663)) (lf 1540244) (lf 119311307448473) (lf 8389615723)) (node (node (lf 7896026205551422750854) (lf 16107823216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17114325175) (lf 123710025212121) (lf 141304224686305)) (node (lf 10625473221738958618640) (lf 99135754527527676485877828) (lf 7047258185) (lf 3490135)) (node (lf 128104984289447) (lf 8855378520966094717072) (lf 140203907735787) (lf 14362001415))))) (node (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 14698586323) (lf 140203773485231)) (node (node (lf 1187857) (lf 15436447846) (lf 1187857) (lf 1187857)) (lf 4228309043) (lf 14832853203) (lf 8523833403)) (node (node (lf 2214797333) (lf 117661971955796) (lf 2214797333) (lf 2214797333)) (lf 140200551866543) (lf 141302345474265) (lf 3187075)) (node (lf 15100813471) (lf 119311039013063) (lf 132506789404901) (lf 3408225))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 130304007577771) (lf 990909030104334484) (lf 9445818464107210014896)) (node (node (lf 1812127763) (lf 13087752250) (lf 1812127763) (lf 1812127763)) (lf 94902964506261946789871642) (lf 68725718556749) (lf 14020102025498287898684)) (node (node (lf 32437539397651) (lf 139653278580836) (lf 32437539397651) (lf 32437539397651)) (lf 140750240579744) (lf 15772475619) (lf 3195163)) (node (lf 15235113123) (lf 1794255) (lf 15906726115) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 116558702215196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 1777753) (lf 2023651)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (lf 16980091067) (lf 9298167940976811344028) (lf 115457138711701987074490430)) (node (lf 86322065875085) (lf 55531042021381) (lf 1062975421309026468) (lf 3350935)) (node (lf 15369347237) (lf 13758931085) (lf 139104127639781) (lf 3473789))) (node (node (node (lf 774704907479523460) (lf 125355600674856) (lf 774704907479523460) (lf 774704907479523460)) (lf 16174686381) (lf 6510288969) (lf 17114783975)) (node (node (lf 100615582834835) (lf 139651399532616) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705591) (lf 140202699612375) (lf 70927023743073)) (node (lf 12819112095) (lf 56630687899719) (lf 1908841) (lf 3342667)) (node (lf 8486285992611741450374) (lf 101553310987325458780586000) (lf 9298226494919463764140) (lf 1409031)))) (node (node (node (node (lf 1204359) (lf 17046757502) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 8043744303020015894674) (lf 9372022478413690945710)) (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (lf 93696104730988573316399126) (lf 16846151899) (lf 16980598971)) (node (node (lf 88520954929289) (lf 138552693194836) (lf 88520954929289) (lf 88520954929289)) (lf 9371806279240076607646) (lf 9445746397716005191840) (lf 3416479)) (node (lf 15100813469) (lf 8560226109437932765320) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (lf 130304007577765) (lf 103367511432038939215151126) (lf 9445818463007429755056)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 94905178124557991190806554) (lf 139103322218715) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 581699) (lf 57731139264581) (lf 3277089)) (node (lf 55528088969221) (lf 1925339) (lf 16846282987) (lf 3482023))) (node (node (node (lf 110512261111941) (lf 138548935098396) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 48934106603545) (lf 1859795)) (node (node (lf 117108257235077) (lf 15436636262) (lf 117108257235077) (lf 117108257235077)) (lf 103916399599773) (lf 69825498701915) (lf 9445881521099734106334)) (node (lf 121506572181645) (lf 125907840344261) (lf 61029942616135) (lf 3227973)) (node (lf 56628540137507) (lf 8707854109071898083468) (lf 132507057823949) (lf 3383707))) (node (node (node (lf 647185) (lf 139649252048936) (lf 647185) (lf 647185)) (lf 132503030800529) (lf 119311441764553) (lf 16577781943)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 69823216672799) (lf 9371950412022486253726) (lf 8657969249)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 7584161895) (lf 3391829)) (node (lf 3288670247) (lf 114912724066449) (lf 69826572574823) (lf 12483354682)))) (node (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 12544200349672429731908) (lf 111225898279995991999184976)) (node (node (lf 14026940557) (lf 13893025846) (lf 14026940557) (lf 14026940557)) (lf 104465886920854) (lf 53332555817045) (lf 16846250171)) (node (node (lf 119307280490633) (lf 131955757547606) (lf 119307280490633) (lf 119307280490633)) (lf 17248542897) (lf 1859683) (lf 3383707)) (node (lf 15100813457) (lf 647245) (lf 128108474212521) (lf 3359079))) (node (node (node (lf 319495) (lf 11544002588) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 122610110881991) (lf 1007715)) (node (node (lf 46731190509587) (lf 131953878499386) (lf 46731190509587) (lf 46731190509587)) (lf 1126004373065261210) (lf 123709890928845) (lf 1139548160517701820)) (node (lf 981886983818403986) (lf 1630403) (lf 13134550210374361710628) (lf 3309867)) (node (lf 11611185315) (lf 7315529805) (lf 1941613) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 11879702701) (lf 5973401673) (lf 974951)) (node (node (lf 14295408773) (lf 17047249022) (lf 14295408773) (lf 14295408773)) (lf 1548445) (lf 69825364418591) (lf 9445881518900173848766)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 108203214782563847118569510) (lf 3293511)) (node (lf 100616656707747) (lf 909391) (lf 132507057627309) (lf 3506559))) (node (node (node (lf 1302673) (lf 1597612) (lf 1302673) (lf 1302673)) (lf 3959840787) (lf 119311441666201) (lf 70376663875672)) (node (node (lf 6715326495144419672198) (lf 15435874383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 17114325179) (lf 106390194929471084095537184) (lf 141304358904033)) (node (lf 1318945) (lf 57729796874311) (lf 57731273269289) (lf 3408215)) (node (lf 92919941079177) (lf 132505178546321) (lf 69826438291503) (lf 1695879)))) (node (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (lf 1053937981860438178) (lf 12544200349672429617172) (lf 132507192107241)) (node (node (lf 11879587985) (lf 125356540198966) (lf 11879587985) (lf 11879587985)) (lf 1107989974220062870) (lf 53332555767885) (lf 14020102025499227553884)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 17248526497) (lf 7181492323) (lf 3244303)) (node (lf 11476967587) (lf 1695949) (lf 7449976939) (lf 3506535))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 9076798002144061571222) (lf 811059)) (node (node (lf 10268876947) (lf 1695939) (lf 10268876947) (lf 10268876947)) (lf 173726931304476) (lf 123709890863261) (lf 115457138711704186634747998)) (node (lf 51131384602653) (lf 46734412161093) (lf 128108474179749) (lf 3522871)) (node (lf 11342749829) (lf 15906513101) (lf 13429734148749317144652) (lf 3375485))) (node (node (node (lf 1155085) (lf 13892911144) (lf 1155085) (lf 1155085)) (lf 16174686383) (lf 53332287332377) (lf 8523800663)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 12684992669) (lf 123710025195679) (lf 70927023841393)) (node (lf 4228112407) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 3162443)) (node (lf 127005875314855) (lf 1958095) (lf 139104127393965) (lf 10469212167))) (node (node (node (lf 1433759) (lf 14228488276) (lf 1433759) (lf 1433759)) (lf 1343636) (lf 123709622395033) (lf 8389615707)) (node (node (lf 1253401) (lf 16912449615) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 123710025212113) (lf 17249050865)) (node (lf 10625756950164884619280) (lf 99135754527527676485877768) (lf 7047258153) (lf 3211615)) (node (lf 128104447402121) (lf 1728595) (lf 140203907735783) (lf 14362402902))))) (node (node (node (node (node (lf 1204357) (lf 16107233392) (lf 1204357) (lf 1204357)) (lf 1044928033423917192) (lf 14295916691) (lf 140203773452463)) (node (node (lf 3288473609) (lf 16107536496) (lf 3288473609) (lf 3288473609)) (lf 3691405335) (lf 16846135515) (lf 17114833147)) (node (node (lf 88520954929301) (lf 125358553464916) (lf 88520954929301) (lf 88520954929301)) (lf 140200551866527) (lf 123709622460577) (lf 3195139)) (node (lf 88521223381137) (lf 128107668906181) (lf 128108608659657) (lf 3440993))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 130303739125925) (lf 990910679573102740) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665770) (lf 68725718556701) (lf 141304224768237)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (lf 140750240481440) (lf 15504007331) (lf 3522845)) (node (lf 1017906985415508131) (lf 1925327) (lf 16846266603) (lf 3375473))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 53332287348821) (lf 2023635)) (node (node (lf 10537345173) (lf 15033983072) (lf 10537345173) (lf 10537345173)) (lf 12685107373) (lf 9298154428528259072156) (lf 141304358887647)) (node (lf 121506572230805) (lf 97926090784102505085681668) (lf 1062977070777794724) (lf 3547567)) (node (lf 15369281669) (lf 15906611405) (lf 130307900350637) (lf 3506557))) (node (node (node (lf 918820095555379332) (lf 126455112319016) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030833297) (lf 6510288921) (lf 17114783959)) (node (node (lf 118207768879251) (lf 14227767375) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705583) (lf 140202699579551) (lf 8658067569)) (node (lf 14966595743) (lf 98531217785703672605851654) (lf 62129454243941) (lf 3178833)) (node (lf 8486322024707295297670) (lf 101553901283135817486237712) (lf 9298240007367613317292) (lf 1409159)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 1342130966160039970) (lf 1744981) (lf 1974385)) (node (node (lf 9731940489) (lf 13087719478) (lf 9731940489) (lf 9731940489)) (lf 105015642742935) (lf 14698569883) (lf 17114816747)) (node (node (lf 119307817394327) (lf 139652204838996) (lf 119307817394327) (lf 119307817394327)) (lf 12819341489) (lf 9445746397716005126304) (lf 3449251)) (node (lf 10805780625) (lf 8560262138234951729288) (lf 128108608430249) (lf 3391845))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 130304812884133) (lf 103367511405016791359471638) (lf 1007735)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 123709890977949) (lf 1153060609606910172)) (node (node (lf 120409073868947) (lf 139654083887216) (lf 120409073868947) (lf 120409073868947)) (lf 680003) (lf 59930430971973) (lf 3227943)) (node (lf 95119098552483) (lf 1053962173398220994) (lf 16040943787) (lf 3359091))) (node (node (node (lf 92919001391241) (lf 139648446742556) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 53332287348809) (lf 137455464104146)) (node (node (lf 14295441557) (lf 16107724912) (lf 14295441557) (lf 14295441557)) (lf 139100906021037) (lf 69825498701911) (lf 9445881521099734106302)) (node (lf 8117414157133615939732) (lf 125908377215173) (lf 108203214782563847118798918) (lf 3162439)) (node (lf 56628540203047) (lf 663631) (lf 132507057823917) (lf 3408255))) (node (node (node (lf 647199) (lf 12215222326) (lf 647199) (lf 647199)) (lf 16174686353) (lf 119311441764505) (lf 16577650871)) (node (node (lf 100615985488019) (lf 15034081376) (lf 100615985488019) (lf 100615985488019)) (lf 12819325111) (lf 1843297) (lf 141304359002353)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 62129454243913) (lf 3424597)) (node (lf 3288670245) (lf 132506252353741) (lf 62129856897071) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 12544200349672429731860) (lf 111225898279995991999184944)) (node (node (lf 10805715081) (lf 116560447045686) (lf 10805715081) (lf 10805715081)) (lf 135252682399910) (lf 68725718605909) (lf 16846119099)) (node (node (lf 720660063086346376) (lf 138552827412566) (lf 720660063086346376) (lf 720660063086346376)) (lf 17248542881) (lf 6913040483) (lf 3211529)) (node (lf 8264866511433774596240) (lf 745551) (lf 132506789159081) (lf 3408231))) (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 122609976533143) (lf 1007699)) (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 1126003273486385306) (lf 139103322218709) (lf 1153060608667254972)) (node (lf 981886983952621714) (lf 1728707) (lf 13134568226422339960868) (lf 3326251)) (node (lf 15369281699) (lf 7315497029) (lf 68726792478821) (lf 3449251))) (node (node (node (lf 6198790635083801870468) (lf 13087604776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849709) (lf 5973401625) (lf 974935)) (node (node (lf 7822122132367603810436) (lf 13422420040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 2072765) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (lf 4228128799) (lf 125908377182341) (lf 131407143297191) (lf 3375433)) (node (lf 127004935774371) (lf 1712335) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 1433745) (lf 13423181896) (lf 1433745) (lf 1433745)) (lf 12684927125) (lf 123709622493385) (lf 2056315)) (node (node (lf 7895918115861830975622) (lf 15436734566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819292335) (lf 106390194929471083827036192) (lf 17249067249)) (node (lf 53328528793629) (lf 48933166948361) (lf 7584161893) (lf 3424599)) (node (lf 128104447402149) (lf 132506252353681) (lf 110620845065368920025317422) (lf 14227767303)))) (node (node (node (node (lf 10000343173) (lf 10201194520) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430763) (lf 990910679573217476) (lf 141303419347177)) (node (node (lf 14027071633) (lf 131953610063926) (lf 14027071633) (lf 14027071633)) (lf 450601) (lf 68725987057749) (lf 14020102025499227553852)) (node (node (lf 972865490711117960) (lf 126459138850916) (lf 972865490711117960) (lf 972865490711117960)) (lf 17248428193) (lf 15504023779) (lf 3260687)) (node (lf 15235063971) (lf 1679555) (lf 7449960491) (lf 3309933))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 9076770979996205891734) (lf 679987)) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (lf 1548475) (lf 139103322218653) (lf 115457138711704186634747966)) (node (lf 51131384569877) (lf 55530505183301) (lf 1062977070778040516) (lf 3359035)) (node (lf 15369314469) (lf 14027432077) (lf 132507057873125) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 116559507521576) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 5973385289) (lf 8523800631)) (node (node (lf 47832447049751) (lf 125357748158536) (lf 47832447049751) (lf 47832447049751)) (lf 16980091053) (lf 140202833862871) (lf 70927023841377)) (node (lf 6375858207) (lf 8412670170696942895236) (lf 9076843046387410583718) (lf 3195211)) (node (lf 127005875298467) (lf 1712209) (lf 9298240007368016167084) (lf 10470088732))) (node (node (node (lf 1695903) (lf 14362706006) (lf 1695903) (lf 1695903)) (lf 12617810068) (lf 1008925627905638600) (lf 8389615675)) (node (node (lf 1677910037) (lf 16913129596) (lf 1677910037) (lf 1677910037)) (lf 17114325151) (lf 141302345490653) (lf 17249050849)) (node (lf 88521357631641) (lf 114912455614661) (lf 7584161865) (lf 3244383)) (node (lf 97318121808009) (lf 5839167571) (lf 132507192058031) (lf 15033491552))))) (node (node (node (node (node (lf 1335429) (lf 16912539772) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 5435957257) (lf 16912842876) (lf 5435957257) (lf 5435957257)) (lf 4228309015) (lf 14832853147) (lf 16980599019)) (node (node (lf 84122774184073) (lf 126458065109076) (lf 84122774184073) (lf 84122774184073)) (lf 140200551833775) (lf 9445746397716005191888) (lf 3227907)) (node (lf 10805813401) (lf 8560262142083443769540) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 130304812884139) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 12482895930) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550665754) (lf 68725718491165) (lf 141304224768189)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140750106263712) (lf 8634112179769926238370) (lf 3178785)) (node (lf 1351717) (lf 1794243) (lf 15906726059) (lf 3408241))) (node (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 16040452267) (lf 48934106603593) (lf 2056419)) (node (node (lf 117108525703317) (lf 15301640259) (lf 117108525703317) (lf 117108525703317)) (lf 12685107357) (lf 9298167940976408625308) (lf 141304358756543)) (node (lf 88521223348365) (lf 97926681079912863791333380) (lf 1892455) (lf 3178821)) (node (lf 8412490009117514285188) (lf 14832738445) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 918828891648401540) (lf 131952670539816) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879653521) (lf 5973286937) (lf 17114783927)) (node (node (lf 100615985504407) (lf 14228774996) (lf 100615985504407) (lf 100615985504407)) (lf 69823216705567) (lf 8265145767599913156766) (lf 8658067553)) (node (lf 10671579287) (lf 127008023060679) (lf 7047274597) (lf 3244369)) (node (lf 1384489) (lf 123709085556937) (lf 1957999) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 96218878664867) (lf 46734814781461) (lf 62129856946281)) (node (node (lf 10805715085) (lf 109963377180726) (lf 10805715085) (lf 10805715085)) (lf 135802505322663) (lf 9224371956933029675162) (lf 17114816731)) (node (node (lf 119307280507017) (lf 125358687682646) (lf 119307280507017) (lf 119307280507017)) (lf 12819341473) (lf 9445746397715736690848) (lf 3482023)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 132506789388489) (lf 3424613))) (node (node (node (lf 73735) (lf 139648178307096) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 103367511432038939215052822) (lf 974947)) (node (node (lf 945840594210685075) (lf 125356808634426) (lf 945840594210685075) (lf 945840594210685075)) (lf 855787295844155546) (lf 139103053766869) (lf 1153060609606910140)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 811075) (lf 13134568226422340206660) (lf 3522857)) (node (lf 11342749859) (lf 1679437) (lf 15772442795) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 11544100904) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 6510288983) (lf 2023543)) (node (node (lf 10537312389) (lf 16913031292) (lf 10537312389) (lf 10537312389)) (lf 139100906021021) (lf 69825498701855) (lf 9445881521099733975230)) (node (lf 8117414157133615939724) (lf 117111478853765) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 647239) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 647215) (lf 12483657786) (lf 647215) (lf 647215)) (lf 8855234388183685070992) (lf 123709622509769) (lf 1144050110474928310)) (node (node (lf 118209782145171) (lf 15301640271) (lf 118209782145171) (lf 118209782145171)) (lf 12819325103) (lf 53332690018385) (lf 141304359002337)) (node (lf 14966841503) (lf 1646665) (lf 7047274569) (lf 3473749)) (node (lf 89464347790445215167578120) (lf 132506252353737) (lf 69826572574767) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 129204361715875) (lf 12544182333624451366932) (lf 111225898279995991730552880)) (node (node (lf 11879456905) (lf 117659958689846) (lf 11879456905) (lf 11879456905)) (lf 135252682399894) (lf 51133398294557) (lf 2072701)) (node (node (lf 972865490711134356) (lf 139652339056726) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685025441) (lf 7181475939) (lf 3162383)) (node (lf 2886000675) (lf 876623) (lf 1080992019110461640) (lf 3424615))) (node (node (node (lf 1122439) (lf 102265050841116) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 9076798002144061571270) (lf 1007667)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 1548349) (lf 123709890928797) (lf 2089087)) (node (lf 1286173) (lf 1859779) (lf 130307766132963) (lf 3178801)) (node (lf 11611218085) (lf 14027432133) (lf 68727060930661) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702697) (lf 53332287332425) (lf 974903)) (node (node (lf 1237015) (lf 13893173320) (lf 1237015) (lf 1237015)) (lf 12684992669) (lf 123710025195735) (lf 2105473)) (node (lf 6375612447) (lf 8412670172896167502018) (lf 9076870068535266394310) (lf 3408201)) (node (lf 100617059377319) (lf 1695943) (lf 139104127590573) (lf 10200743943))) (node (node (node (lf 1695889) (lf 1409103) (lf 1695889) (lf 1695889)) (lf 1540260) (lf 123709622493337) (lf 8523849851)) (node (node (lf 7896026202252887867526) (lf 16107044943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819292319) (lf 106390194929469984315408416) (lf 17249067233)) (node (lf 53328528777241) (lf 48933703852041) (lf 62129454227529) (lf 3473751)) (node (lf 97318121824393) (lf 8855446076609906966728) (lf 132507192090855) (lf 14228185172)))) (node (node (node (node (lf 11074084997) (lf 13892780056) (lf 11074084997) (lf 11074084997)) (lf 1053944579064422562) (lf 990910679573217428) (lf 132507057660081)) (node (node (lf 14027202705) (lf 138550679928886) (lf 14027202705) (lf 14027202705)) (lf 450585) (lf 53332555767837) (lf 14020102025499227422780)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (lf 104466222547104) (lf 15772459235) (lf 3211543)) (node (lf 11476983971) (lf 1794253) (lf 7181459499) (lf 3244399))) (node (node (node (lf 1122313) (lf 10469629980) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 9076798002144061472918) (lf 13651140118577370775602)) (node (node (lf 10537312403) (lf 14228676692) (lf 10537312403) (lf 10537312403)) (lf 12685107373) (lf 139103053717709) (lf 115457138711704186634616894)) (node (lf 85837127663780156267462668) (lf 55531042054213) (lf 1062977070778040484) (lf 3522875)) (node (lf 125905424130181) (lf 14832738501) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833321) (lf 48933972287513) (lf 7986798679)) (node (node (lf 84023517438318590189256710) (lf 131954818023496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16980091037) (lf 123710025162911) (lf 8658083953)) (node (lf 10805829787) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 3244363)) (node (lf 127005875364007) (lf 62127843418185) (lf 8855504637150434525356) (lf 11274616839))) (node (node (node (lf 1695919) (lf 15033794656) (lf 1695919) (lf 1695919)) (lf 12617810068) (lf 1008925627771322520) (lf 8523833451)) (node (node (lf 2214797335) (lf 17046683727) (lf 2214797335) (lf 2214797335)) (lf 105015911309487) (lf 123710025212065) (lf 17248952545)) (node (lf 10805829789) (lf 119310502125765) (lf 7584161833) (lf 3318163)) (node (lf 128104447385737) (lf 6107603027) (lf 140203907735727) (lf 15301640199))))))
set_option maxRecDepth 524288 in
private def p2304844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2e3428a850e151dae2c1853e8e171a144698901143202cc49185d50c8e1ad41df85998a86070c44440b38af2166419f836f0d0a240440588d30c8e190422e80b310d60a7415088a1105e0b5413b8279034e02c401480bb1506005438581990ee629bc14c891706d2035c32a83fd0aba10b41b189288e1306dc444470781de0a62059c68511a6202c50e884d08ba0cfc1b7840d120228641d788d1101223fc324864105aa270c13c8277105e069c49d829f01660294450870b053227143ca81c903b607c4494836b0ca614542a8867306c61b5c48b8327087a256c23f4599867e0dbc342845d150a166224bc657114102ce3c6876b150614cc05b80b30c72145c28c800108261c1c24b87090ebf1d7c1cc459984f21a1440588d30c8216643878275127607d449880a5105e0a6414f88a08e1f0b5413b45998d0a158c294886b0b321c3c3428277150b0b74444470f8d0a234c4808a190b9e02c44058641034e09d40148a850ede1c3c3c885330c5e19cc14e82a10dae228441780bb002a066414c80e7020a28f41934a85882e106c31884910ce61b5c35a4a838ed61e3453f49578a2a14ba3d6c51507fa197c20b89570ed21f2c3d64a8181d610f253fc5330c72105a53ec653125129ee075829694f3161c29f4a778bb62222085c10b0401286e2ca862a9287250c0c8847b143529d6121819f043d29ce1a8854094e3293c0df82050a7e15041e0802106b129be14e82a1114220bc536c0eb053129ae28e866906ce16142ae49078cd619b448384491221285e50b86af077e286252bc4af14ad29a63e5877094cf0bb41594a65814e298e243813094c30634133832494bf0af413b4a5d837e081252dc16514b3026c0404a578806108a52ac2d51305294e16a86b094a314741a685850a81293e0df83550a81293618786b0949716fc3104a4981ce0202523c259010129162de851f0a79290e0658420809301241a7838c948317ec0ed8558947f191c36649f38d0a27ca21ac435071128f6136825b010128ee1f980808eb7026c12080808e071c0c3ad839894730db42c68368946f19dc34e4a178d6a1ac42df85cf142d1b0e1fe842a8d831b0c31686c0946b1a0c1524a338bfe096431447b58f821db63da876c946317ac3094a2f8c8e1aca516c66d052d260e37889829457148429f475d8eba0e6250ec2df143928a60de827a944f158c3394a258dd619ca182c303060a0202511c6ef09ba19943674a218e261cf415349cd85de273250fc4cd0d7d282e0af82b3056a058c5054a1d84f209dc05f893a94370f9c2884a198d0e285e34483ac942b1f243dd4a1385f60bf40404a11840e0664104498b8dd2127427b479393161e4a507c1d70101283612c82069417091404041b183620812504c51d0a79281e0d9827c940b070c501c5d70a7d28060d989f493ff097c2e8862a93fb06dc12f820893f7199c184829693f30f041df86ac93ef06dc4fac2dd04ed27ce2fd86cc93e3112433949ef8aea19ca4f6c3670cd210f24f5c5750caa19ca4f4c4050841279e33e869e93cb0a5c4f1c641056527863d587c293bf0d342a049dd83a60a624edc1d10401276628a85670a65275e17c86670d99275636b867293a700544e8c33106660e321e4c22f04620f2403249cf8ca619ca4e6c2f10101272e3c887ab0edd27160eb89c4939308fc4e3c1630101271617a82928e4b0f541eb838e8e231c4439249c385aa24c24e0c257010126fe3d389bd8f7e1e324ddc1af04ed26e617982b2936f174435749b58806107a4d9c38f071a0edc1af470d8e1a1e124d8c6af0d6a1a1c4a349998c9614844cc8420935f11241fe8416935b09dc13c80bb12e126ae1b3855c8e3f1c7c391c7b90e4526a605d8278934f09740db8200934b097413488849347175c35749a188f202f408c499f893e116420d47318f721cc24cec1b7110122fe45f80149337192c20e4999817a0052451c405015d1e3e3da878e8fd7228c3f58014932f033423c8118932b164c0de820493271994365499184d218a24c7c6bb0f921e024c6c0cd04f1262e3e587a493130b8c35f498780e20e6438c87b90eb9261614a829902d603d24c1c6850d5d1e263c58788930313cc3dec7bd0f7e1e0a4bfc401087925f64a987a692f71f243d24979818209e23cbc7b50f2d25de07182968e771c4439d47c98f961f224bac68b0c9925ce26684f292e306d40e2801492df076c14a855d0abe148c126860892db1f3c4b5c7b50ee925a6200843692cf02f4202841e92cb129434f493f85f224fa4b1c26903020c924b0c0cd04fd257e25084f292bb067c0f2495b8306064c040493f85fa09a4040804d127d25662e681c30a7d255e1fe863e92ab08d4119819b043d254e3df87bc929b06f44a649518f961e4a39cc7cb0e71253e00a81e3014a0a624a6c59104d6082404c862a9297001400781c692931eac3c84947895e12fc1d649458f7e1daa4a1c4ab09720eb24a0c00107321c1c3d9875e927f081c104819903c924f633e869c8e6f1c5c3db8736859706dc13b42ad85960ab4119493b835e06ec00a49398b16076c1034937914a22bc455833f082517b60cd821b07530ea400a41cd839a17b42a74935889e119441149338ad62272492c34d08392476492891d0ad6247a492c5750ace2492498c27704f202ec06481af0029) (q (ReplayFast.packedGroup 6 0x223602280a090e71a444dc4695890e1a5415a455f8c9210822adc55b0c86157a096c12d074d215600887dc90770bec49f48198cd625ba084c00b0211200e37289ee80f301e44d94015900a00523fbc7fd10751fc640388188f7f1f643df47b98fce1ee23eec7f7117d1ede3fd87b68f67200c3d947b18fba1ec23d7c8010f5d1eae40587aa8f531f843d4478b8fca1e2a3bfc7ef0efd17d61eb85f4875b1fcc1d647438fe21d0a199c03d06651fb601d895c86db0f5c1b6436987ae0da21b5c3d706d51d763f9875c86cb0f3c1958364875b1fb41d6401380260eb2004c0090759004600883ac802b233400a483b918a005240cc8cf00291efe40c80148f73223400a47b7918600523d9c8cb00291ec641d80148f5f232400a47ab91a600523d4c85500291e2e43980148eff22dc00a475d917600523a1c8b900290e9e1d3801486670ccc00a4335866a00521cec39d00290cc61988014866f0cdc00a47418e861d0239ac7430e690e663bf83988ea71dfc3a9472d8f661cb2390c7b30e411d463d987508e9b1ee43ae40018f7200023a4c7b90e9101c63db80708e8b1edc3a6472f8e8a1cba38bc7bf0e2d1de63c587788eb31e2c3ac47998f561ea23b0c7ab0f3118fe3d8863e8e2f1ebc31f43998ec20e62038c71700e11c6e38d807086e311341b84a1795462aa2084c0110211282e0048a7093a30cc450b49b380fa282a4ccc337133126564e889b28cc3113c54641cd8cc20732382c5951525012623c80488beb0ccc51c41cf80a62652019c033039d0f961e683e4868f0ca41a344d587a617d21a2c3d109a9010e1948344805f00bc0214365806a0d921f1c3cd07c5037e01880de86030c04382475b87b61d6a52dc3d914b50d66198835880b300dc02c4055806e015202bc03700ad0fe61ea83f887ef0f541fb40f5807203d207cc03901f103ce01c80f292bb090c4ae41e38076078a303c3db0c0d078601d81e083cb00ec0f244e987b213a2205c33508150d5e198835686b70cc41ad435d86620d72304c3db0c11149e19b852689d70f6427544e787b2139a1b6c33306d90da619983688c170f6c305436b86660daa07bc03901ed044601b8110828b05145324aed87b20f545764af985f21bd41924af78bd614542a74af58ade2292579c95b0d3d2b660268ad895e319a41b3855692fb0d9c4be471d8e3a01c2382c6670d221b52000c70500012bbe54388d695db142447647cb8af615fc48f473f8e8a1cfa39ec7cb0e79272604d89c88c7718ec298426581de0a5a12ac26504aa0202575c04d0da604741e3802300d12ba6264843695cf1124230882295cb19b407882968267029c0994ae3890a12043674ae1878a0f1c1194adf88ba2a1a56ec6e50db224b256dc9470d3d2b66513820895af03ac21c4ad5807200ec1494ad380a60472568c3b9078a189a567c653159b15ac33947278b9a15121b8c4f106e210a20bcc07102f21c5c3db8726959701d4039830a95931804366443f87b20f5428744398872191421f4ac78cee1a7a562c66906ce10fa561c39b074613123d0c0d7022d1c763d0871c947f17ec51f8a82892f194424b4ac188b211844124abf890a121c1594ab18cee1afa554caa915610d7e198835e957b16242fd8628957704dc2624ab98bf21704313440f8c72103c2994ab787fa105255ac0b1022d2ace2b78672941f0a5c14a80e7141d2ac6314862b078a16841d644838906120421b4a7d8ca229f2557c2f705ea0202556c449121d2aae32486ca95530cc419983869383099c4e045ab8cce1b4436783db0b560a540ed8606954f0c1c1848080954b03ac08d46d3809a0282368c6d30c821b42551c3db07aa18a2550c575153f14c43178672953b1a7c31a841295370d841fe842c953314742ab44c78b1e14f2261c4c7073e130a52ec04b14b92a5e28e8a82952b084c0d24a9384d62a460288206951f19dc36e86be951b1954545c6e70ce51d2e3d9874a9513014c1034a878afa19ca394c1790e921ee43944a85889e27aa541c6630bf6155a3bac4430ce51c36386877494ef09741904111812a0074088805694df19f450ec4a10d3d1d8e3b18398938f0b1413e424985320a5c12489c694330a4c0f9827a93c325c43da869e9387164449149b185a609fa4d6c6370c761a843c8853092fb014c1c64971893a10524adc6350829255e19f8956929f1a844a3c7b50829250e34e897d0c311cde130825301010946128873700e124ee297879193c21e42498c2d104ed246e2db869c91a3114c33947718e261a9434289010d0e234c059890d128e286440586490c8e0d4c2a18423018225c238cc71900e11c4e342890111a602cc4868a190e2629dc4d847138d0a2a12385c5150a991c2616a898c8d4f034413c459981d604621f5c1db052902ce34282d5016621ac38482768213190400780a5129e0a64124829681670b5413b8279005202c43428599124615ec05988e311a6240450c880b0d0e190414e82a1114220bc06280bb109a00540cc8a6f05320a5448b80d701ce042408382f50caa11241fe808107d61a9c48d849f082a1da43898771085a19cc1b086d70dd60e2449683c1142d1a9e37e89428b331a1405988e311a6240450c86470baa0d2c2cc40b38d0a202c46980b312461c2c3538277135a06f44178809854221aa3c6c1bd04ed) (ReplayFast.packedGroup 6 0x2eee29785ef8c661a6a2f4c5ef0bd2261a4f0c3fd093a27824c0c9810d3d2ee600e80290409257e0bb895e976f06f429f4bb58f120dc420946c781d610e4363829697671a6c3de84f08e1b1c34214470b8aca19642f5870a95ef159457b4bb1819a09ea5d7c3390a5d2eb639b8320975710f421b816d014a03ca5d4cb030c6615325cfc67f173d2e9e1fe8428974b0de42a68ba392a21d525d0c401083926fe4df852e973f1a044c34b9d818a09e230bc7a50c2d2e6e291864c973312bc20f47938f2615325cbc63516d928c63718a30972b06245c9c267064d22964a288a497230ff420a8429139725143b949379396104a452c3fd081a22942238936971f0b543c649d18b921abc4e886470a792e360dd81af0fd52e2e28e855c971306f413f4b8788f210825c2c88b0cfa227a5c1c0b5094a251c4794b81837a15025bfc3e907952df6121819f0435291e1358a4696f706dc162827696f300a406a4a4982c203ca38ac41f0abf00ac1ad43758abe0efc4b7402f955e0a5414b81df149100661ba801908ca116401780430e921c524e3c0cd138d2dde1a685410c9610825bac2d3106d2dce35d897b92f6184a5b8c6030d992dbe4a487c30d392db632d84cd0d752c5605a84a5162a23ca5b5c26305a20c9a5b4c2d304f1078612581e096cf14bc31c841296270b44589498f931e13c25aac1c3038a06d44c54ab7838a1e2a463cb5f118d262e4198a930f15117e41a80cf0f710f8647987bd07c1112e2258ab687c3117c1f0817713152d0622d8970962b1f043b6841a886b10d42bf85710af6158c1508827105220ac28e895910212c4e191832704c2284a21ac4350542207c3ec881105a22c4c4b2c29d102523ce33e82b912c920e62fc868d0d951a961e983cf0a2614745aa88f28ce31f6c41c8986886b2d0435282a1104219f45b4882b162a10d42db8827102214260e18930886b0a74409843505a2204221ac69d0f861e643e0878f0eda1eec3e48b691056207c3ec8b6708861174560867115ce206c37b866d105e142418f8297052a2d84127823d01de250c30a826f07ba17ac04b8829086a0774198802b005a09fa5b3cb69105619cc327862f0c62194432a882f10461bdc17c8b67104a0a5c4b880ef01621efc13f81a7038a14c44134b698dfe1bd45608b59105d2c5615b829d1026204415c880d0fb2207c58a8afb167514261708aaf0d7e0fc4264850896cf1bdc17c8ac1052a2b3c0ee88288f3b0b8c35e45bb8b760e643ce4b1582a601745578b1496cb119c46c4b638bd21af25b0c31f15ca1cda5afc2d305a220ca58ac9b104520c7a463c27904ee07140e181b50f1602fc419486b879a0f442784519879a0f4c30941a98a3206a23ffc8ef118e1ffc4c346a5962a203c434886b053e214416a82770d4a2d7452986b510ce1a1c3448575164e175443146a585aa09e401486fb10ce15f42ba856b10ae218c4328b17036a147433587a90152193434486a516362c9a5adc4070c9921ae434886b16b52d7616a8a530d6a173c2df8689164d2d6e16a8a530d6a1a1c3448b270bb6213a435c85d101e118443486f110d62d663288672962b2c54150882c96470c9c591832296af14842a14b558ca615325a9c66716a30be414a4b4f8cce0be414b4b4d91fa004c00480110fe12c5658a8b3d8542208242ac8e710a92c5659e82a105aa207c3ec86b5053a204c1938323164a09e417b8aaf0d6209dc048868914e200a42ea81c7001e2c52538c6890d0e207c0048a70969717243564aa9968e2aa257ecafd169317442ed8b44968f17242ea8b4591f2004c004801100292aa648f88f10b9e004c0048aa8968719543614b41854220520d4c1a90a612cf61508b3d0ca21bf437d8ac110562cfe2bf867294e3207c343868914e12cf6378882e967702fc06787be9673124c2794b37879a0f4c30b4b3585ba0b7c4194b33866a0cdc32643b5876a106a598c6f111fd04ee09d8414965f0b8458141578bae1aca0aac15502ae1afa596c3d307a21aea58ec683099e2c72595c68305ca17bc35e4a2f945e150a593c85b164d2ca60e0827e964f002400980110f512c9616c8b1296470bdc51e4b218f0213ca58fc5eb0cb21aea58ec2e70d7d131e1a584c696370d2c2c2853c9633017c4aa4b178d0e170c3594b15826a053c06a485580122152589c32706460bdc39b4a39801228e2381c3e50e061d92588c9bd0ead2c3e2d08606961b029407a4b0b9126004c00480110f712c2622d80b5093e1052583c683143d2c162ab855d049618224b6c6bb12da10a250fc65b143d2c0e32c85eb0d792c0638d875106c929960048a6495ff0b642e886b495fb21e444285cf0e3f002438f4aa980221eba362c439087a1b145544afb836609da554c64b0aad2a4e05f82788e3f0044009878a8147028c093871f01bd2a361b385570c9610da538c01300221efa532c01300221faa51cc01300221ec242ac01310a926e62a0853f07820d624d9c07304dd25be324841e92bb0bb415f893f063e094c39b80e711a524fe12e831e91a70a4c14b86410cd60ac410981e2919f23b4232881e918b231447648cd91ae118c47648cb8f7e11543db48c99132119440948c5889e23aa461c439087619a41b548bf8a3e193221ac4350a1122ee1e283c1084522e63288a7d03ba1eaa45bc6910561))) (q (ReplayFast.packedGroup 6 0x51c11741438c520eec311412b90da098c18f814310da098c0cf87e71126273402e814f055a04ac2e985c1161518f62b38672828721b413187e71126222c31e8a95172e0c7c565816904f202040a1845b048a08ba31ec88b023e21b4131863d05c20c7a445c86d033e053c0a6802308b609da31ec19f10da2efc44f8b8511161f9c4498b9716d6228436b86ff113209e405880d1018a2254464849d158e2b6c3dd863d1441301622c86729797127420d4bad8dea17e43684b978dea30b4561817f1479067e0cf8278968315ec33942398d7e08e435d4aed85422142561c327064609b45094695928a254c4ad419f833e21b2258c5bd0a7d067e0a58263019e1a5456185d1170a067c117845b817e06cc3dc419f878a170458584ad113212c444a85d1113e16cc13180b10922089406280bf10261ee422d819f0dce1a6c3e0876d168218c433982a10ac6080c4284ac3819e098c0a58233046a066c5614695819e098c0a5869515da08ca34ac3c50b822c2c34a8aed84262b0e05f87b8952b0adc0038005026e21b40e0845f04fd272e5618aec8e3703144e541ad8a4a06b454a46e38ba617045a646c3809a04522f2c6e3172d13be32c84ee86e31b6c60243098cce0c220adc3d707b6156a018c49d0dba19dc34f87bb0f922db42228a6907fa196c26684290f821db420987c50f120dc450f82390d86056c1e9803109e613c4044871b0ea20d941d880710eca17ac1f245dd8bba0e842f24b978cbe2e5a277c6e309dd29762228c0685af0b5c5d645e987a617a24b6c65b12d903b600580ec93c311144f046c58cc61b12043c6ed010d19c641f867084930a641244a0b94ba282a5dec6db179529be15c8a6e86130c245de4a3f8cc628fa5aec6fb16b90426002810897f32fe4392404b8b26012a60cc59318312fee32e8bfa860f199c1834a818cda2a023b5c51d0ed52c6e28e8b1a898f172c2634b4388922d0a45cc8b9092d01e603980788e0f19b43834c1b8cda30ba5ebc58917ad2f662e48bd89677031459d4b498b8e2d225a3c5c3168d2efe37d8afe8e3f21e438f4a65915229922fac03d0be90db601e836c86d700f41b54957894a306a49bc2d513a1154624084ea888f0cfc32086af0d6216cc248893712ad105e28a83fd06c6111c19f8551177e105a626c6431371312e06481bb04f5312604c8054988f171c3574c4581f2046a177c2ef056a066c10d4c438c8614fa5c5c1db0cd62e2a620c26717e930fe2eb8234981f0bb414a497b92f61b025d7c5b3175d02ae33680aa935719ac4d5826704ae30e24d5c1db0b1a303c4d54a5d8b262972607c64303b616346074c3d84ba303261dc6e3159d2e2e2c38b8a930b0a644c24369807a0da261ccaaf15ca020261bcbed00ae081217fc1d705fe0a5253bc2d914ed01161338045041130d6190832304ae1862619c52503aa1562618c3390a8130be20480ef08810a2614485508c7f19dc36e86ba885b10b43bc863e985b0c9c19082fb0c310f8637483e0985704042174b678d421f043b6878f16cd1e4e3c986129853101413d8c27835e06ec19a4a9d928a254c54e4c258842107c19c84910a5e1e443514c238842107c1df835a853300e401d8298984302fc13d47bd82ee128427b87bd0d450c1e0eb83070529307e0d3827a96df16dc5b78c0a983b080c00f8206983719f44a740fd88a21b7407e404b80960d441c5416783b60a62055c0ab02cd303e6078295040e01445574c198096305e0df820881fb196c26680fc982b0b8c58349cb858e09e2225c0b5094a2b6a07fc68b05920aca07ec3fd01fa040c07f89cb12e103f6228849d09e61e043c18a69128a1b0c07e844a98270f041af4bcb8b6e2f2c60549cb93961b0a608c41f083a03041984c0f806e00ec1034c0d85da0c82605c5b7181314542b28530980f196c2668a690f921b0c1438a1e980b16dc33b8c0495ef196457b4c058d362ff632c8bfc81db2abc0764c0385b609fa076c0ed010130061ed83d90d952ffe2d0860a97fb17ac3dd89510a9d2e5e26685eb0a9e1e6c3cb87790f9e2e5c2154bfb84e20b8c145454f8a2a15942a74bf987360f541eb8021070d03b6076829697ef014c1044bf580a208220b3c16701e928c60638479084913be3e187990f761f242b285eb146213bc35d4bf383ba0a625f8c117003a046a010c02106bd2fbe252844a97db080c04b8204943b19dc50e4a39908228e252cc15f14b12d6e347866516b52aae1eb83d907b61994555844097d706d413b495b92b61a6a5f4c6f505f20c825f3c6390a5d2f960e482008537099c12b8aaf0102039c14d497f81d619b4236897e97c7118c3394be188ba19ca4f9c5790ce518163318604805f19ac01740878d0a2f3c33189f3147a0bec04346058c0a0bec3664bdf81ce046a5eec11d02c204625edc665086d2f662c18a088c33062430c4bd78bee148c5784bd584d2080a51dc1f3071518660bf8080810f2af45e78a3a810b0214043861897a7061c1934bd185f2199c1918321177a1d6a54bc583152d2f3e2fd86630d9605bc3664bcd83ae0a525e5c791146d2f2626e84370872192420480f302d61b3a362c3670d892f1e22d849d09e52f163e689bd0a5d2c462978b1106f12f0e322842097832514209470d8e1a13c25dfc7610edd2ef60b08296975b06240bf8aaf1759) (q (ReplayFast.packedGroup 6 0x23b2180c563074a1aca025c077120e007402582d3089623b442d88f1037a2fac1808b8890b71944420c6e50aea3012225c04b05a601dc0c5885b064d012e483881f08c201dc20686510cee007437283d707b2210414f889310f2200c22588f107fa06f4475827b0ce6306c02580d490f301dc15b82b9115230f443c49af87aa0f640c8850c920f239c5bc807690b7097443c415b80ee161c0ad83d707aa0d3451d8a508dc71b9456746d5884e1b8a1d2c077037a1a5c00e860d074a0e6c62185090bc101de03b885a8d6700741eb83db0ac615ac54c88f4870b01dc42d81db02b5012e2b1807710b600741eb83d500962ee446b81db0ada23d2180cc21180d0bbe1b1842882a3033c0308150833b0be436a407786020e6c1d183a50542207c35980c51472033447384a505de03243ae80b1053a224c03b801d0dca1a5c306819d11e206d45f585090a420adc2f0869f0a7e150c3e0833906b21db44d7838518a223aa0cec19d126221e20cec01d06021b941cd83a3074a0a8440f86b3018a28e406688e7094a0a7444980770b6e1a6c3e0878f05de03243ae83d707b6069c0ce819918122a8447a89070ac11ace5e486b2919311244f546b385de300413f42ef97920a844d4881e827b0bbc1594139827a04e4279430195da23f418082d910f10c0647e83010c921904342890111921acc4758a9514ca23b254ac8c911fa0c0434289010ca2007436f8c5494cb194400e86df0afe233622786728d670f5c1ec8b9686031acc18088c98542207a180c01d0cce240436f866b11ea23241808ace9193007433389010dbe193c62a46b391fa00742bf83a3074a0f541ec839b1192240436f86510d6628e454a8a648d670a8440f88fd11922404328801d0dbe18341d183a5073604dc62a8277135209e44668029019a1d7426081b50bbe1aca62ac8fd003a15fc37e8775042502ae14a80ab0525314e0c3831e827704e409d4c5187ae0f6456b4c358802033421048c5918a199461a4c4f836a0714617c405066923e6064827e8f6b0cfc2db84130f6a1a6a312c0c51361087653480d7085d007600e88f907aa0f6c10e8625185e207c150826910b530d647683d707b230d2617c8f9043a00741ea83db0c4a30bc3104c358886231422c896911cd30be18c827904ee02ec600c8cd10f129ee3368a7a8b9b0b2413c43018602233a10ec01d11f20f541ed85cd10b6162c2ca826911ea189c32986d70dfe08725cbc0eb08812de65e48b7912f226ec5cb4bc985a221e25bcc97904fe26ec0dd875c95d306dc13f443f8886118421f4aab87ae0f6c32386410ac12a8e0688b68919b06cc0e0875c83eb0f5c1ec844308aa11840fa47ed85aa09dc5bc82788b9b158c47c829d0542224c40f85cd0dae1bd437f89010ca219cc180c3d707b2110c180461d818a2da22e6c01d11f20f541ed88cd0c4d088e1eb83d907b6193c32886530cae195448088f5112623ac36882231556191c1468560803b0e8c1d28afd11f2173430e801d11fa1fb4576496191d619945e447ed8ac61fb403f89010ca22584532c3d711da30144738673118a25fc467407f87b20f6c03f49618ce60a84221843e8b9b007447c83d707b21734478857b14ca258437a86ff120223b43288c0511ce2a8c47a8aed0cd619cc2218969118925861ea83db12c12a8e478857b07ae194c14e82a11126207c3398bf912fe2312532c3d507b61b5c4b0c629119b098c43c45cd91f2173443c46e388861154462843f8426207a180cad71189084e0c8843e803b23e443c885b003a0b440db8ae880ef0e8c1d283d907360f6c33e867714ca0c04480401d91f221e41d18b490dc6216c109801d00ed1fb61ec83db0db2240403fc2f90da101de12f83db07aa18a42ca88d70ac6178c1eb83d900ee01fc339844308a611740fac8eb11ce19b44b4407f8db224041688be880ef097c1ed83d50c5207d42c5807f00ee079400382d104fe2dac11781470791007642d85e311f221e42e688f10dae187400e88930fda19cc2bc829f11ae27f4029881e8fdb224c5fc81b7053e207c1688960803b06dc2f188f103b6074c47a89fd0ace19cc5fc827b003a03043ae45e38ca6195c2f1472580a61c922f1c8f503b6224a113c591037a2f52112c34d070d088e3338c0084270e8c1d28afd042621e210ec8d7119a2aca109c5e311f21fb41118aa3044e089410e8213185e173436b88f10ca6159c5fc86728fdb23e410e85e30a8e1fb2617c27d01822e5e069875c8fdb18741138223186a303411382250fda2ba22f1c8f9074a0e6c47a8c2f0bc608945cb4c3590b60a746068892985f0e942e6858316fa056a603c0cf0eb92fe6473844308ba2fe446b421d80fe0e9410f821d03362e5e113827695db0a744494ae997aa09fc4d385950c3a04445b54a958dfa062c25e850c94431bc436848c98de23002160c2c1172a273461a48b78f96219a450c85d0af6241244cc7cd0d791c2e4a887c90e162c7c1b08ae8835b07540d645d98cee287a2e2c5c50bb2004a445c5b70a69170635783c50d61117e316869c88b712bc25f8b0a855b18b4339419f84ee09e4067845b10d9053e17988b6825704ac44987e70c3204dc0a7819f04fe02fc22f820f10d9067e0958187102621b40db8aec829f04ac0c387e7112605fc51e88130542214443681b704fe) (ReplayFast.packedGroup 6 0x1d641bd442d819626621b1c5eb12a21f245d4428986c615a428a8717085a1e541444b99817609ea589c40317312c060668b1316021014521c27b037a290a5cfc053132e039458047158e2a2e825cbc0b104fd23e64dd89a90fba2abc47c4b79893e1ec25b2c3d307a21b020b4c2b102d20ad258bc71f162e22022f4c5e9173e1af2594c0c9002905a60b48130956f0324594406780e6019a4cac995005a0e32502c1ab16c923ae0da8ab68c6712bc47545578b0a147450241e18aba155c0cc81e081e71dbc31980f296cb0d0c2994b6191020cfc43a4b39838a06d43d44b25867e2762591cc23005a1082589c053008e00dc066827b035e06f46178c229603033408c827b189600e40d78c27066210824d0c9a101960cca246c053069a164c1c64351806e04620d8c59509190276029859303620e3c1c6835113a6038c08d809d049112361f9838e881712342054aef858a221a576c2c904ed2b9615b8278959319b40758119022e025412444f787ba13da561c4cb16712abe0d781bb0fb92aae0de8185816209ea0bec0c904f5030e02380c3030a04540be8080830b01340c2811491eb2b5447a8292930b1b0444cc54b0ce504ee09d84f28be31b84339451b8a3617c438b889884ab095411a432d8d162612195c32b065a230426684288e8f00dc3a34aa790a629bc4184a99899a2e9a54ac3cf16010d661df835894d713a4220476b8cd62fca1accbd90b920d64016876a80b301cc0b18115003e0162532c9f5038206cc52cc27901761f72526c3fd0f9a1f4c4a287791769291e05c80c30f6d290e13d81bb184522a600788a8947b03040698b3293a327443674a3b80561502510c2d91345284e16c8810920f0be456a8906935f002400989ae941f1a34347801294070d5452149fb81622b6a4fcc0e713f50a6e0ed829a93af1a3456449d189ca02024e6c18d030202024e5c92d0cb6244a4e4c04f0239270634784e30d951b160dc8a028097161c239836700a629ac362838d03aa039402549af80221efa4d5c0090022004c3d74985859a1aba4b0c621013e188a4aec08107462b9249bc29907460c020d8c1d303611d1e02780808e8b0d943a28746922318c419f84570825206640c86590cb62442494c1db16a117d62308b648ab315842fa8558920f1bc4342881e86ff107c1bf842292031bb435848eb897e23aa47ec8fd123e15e446f48fd8afa15d446e48f583ae0202478c68f11ae1502300c68d0c0123b6008801491d7004400480130fed239e2c0857b11b9235e1aa8353119f0eb4462c01100260cc2300c60113ad22a60ee8984912717ec2c4862090f31624541485b8b0215fc46f483b8dda2d2a40fcbd113ad2066494865f122d0b062fd855880ef100403b401d803a0b023f9c01d13551d7600e89c08e6f007449b45c5803a1712392c01d18591b5600e8ac28d67007452c429b803a0a6a076c01d01d9186600e8c3885af007416b45e3803a1862043c01d010d157e00e8b12898b00744e8402f803a00ba225c01d148d10fe00e8b608873007459143db803a2c92004c01d0011004600e801087b3007439b4013803a004a1ebc01d12b90f5600e8aae874b00744e443a3803a2a9a182c01d06090e1600e8a12860300745074255803a0952124c01d0491089600e8a3c844700744e64213803a20ea0fac01d1031020600e8080833b1074015841e82b7107420f89f90abd03ce4a4852e80ff026404f820680ef11ac492404b86a20cc200ec01d009623f411186510de2240200ec01d02b6239c03b88ed0dd611643398acf0afa23d446b81f511260a7c079881e80ef01dc00e807f0ac615ac2be88f511ae07d4449829f103e11ec392407f82b6239c00e80f3103e118433986d70dbe0a7c480807f1125056e02588fd02b61bf40ce415b803a23b437580f3119e056c10988d682b703cc467801d11da1bac0ad8672833b012c47e801d07aa0f6425a850d0a0e110c23a88d704261b7c4808713149a0672109ca87003907fe16f8b9c82b700742b5857511ea056c47841f580ee16341c2419d809623f41ec83db144103ce03b804b11fa0b544dd89a90eba01f60dd88f8809701f4025890100ee0f641ed864f0bc6194c32b88f511262aac0ce407d81e6012c480801d0dca2b3c33988f50aea198c03e88f081e7012c48083d70886231437b821300fe1b544b0407d80ee0f5c1ed81f4809701dc079807d037a012c5d888e6809701dc079807d037a1894180801d0c1a1adc34b804b0e02064427686510dca10343ba89ca81e7207c07988e708c201f4328801d0dca0c0433941f58a3a161c2ab40f3903e01f400e80f303fe235c2be81f483ff01dc1eb83d50b2608920fac01d0ca21b94233867281e7007430686b70d2e012c38086510dca110c23a8aee80fb0074478860d0d6e1a5c025870109da01dc3f983a3088601f4079881f03ea033408e804700a6308c13d8405035e0cd20fac44300ee1a5c5fc89cb018a18940ff811c81e707d414f889280fb110c00e860d0d6e1a5c025870107ae01f41ec81910636207c230845503ea239c475897901e610e21d1c01d0aea19441cdc6e50ce5012e3288677003a1b94483804b073623c442d88ed042610fc4d7847108f6124447588d707fa1ed21cdc077081a0074372869707460e6c0de86250602131433989af08b2)))) (q (q (ReplayFast.packedGroup 6 0xd3423c842c84271a0c4c4414584d2084c37a896314c20c94040817309ee28ca09ec5cd15da0bc40a28b770279025e03980971889220e33286cc90cb034c13f417582ea13ca10dc2210476086a414c32706460bdc3ae44518eda11423d9c4a5181117164d085c50f6621922e2c9a1054220a444182d1135217124d0c93111051ece0db88828b8b07040d987b2868f17145ab401b80360d1a21ec66317350f0e029858d040906fe28e8a788233014c236866d01d625fc4ee89a10231009e01383c306bd01160df804488131024072843c95070be453d4a498dea319a4bbc2f912ed290e1938321031a088a520c18d064d24ee0608a4281ef029407b4105820a029452448c5869e0d24462479d8d1a2dc23b3c6830f3910ce2198368898b163c262474b812e0e2a228c78508a119e649d869a85cf19e42da869a85cb1d2c3b34255928a254c57941f582ce0fac0b581db0b1a07d42ad870518a1056617382a702b21afa0a8c5751115018616d825500c205440af8152846f0b9415282370d790b0633182c08bbf0e7c1d585de82d31a4c0b449ab81c202ec08a435192a21f2457b8b0303920b8414a41e18cce162c520414d98e609da09ac03906a1019e33181e0804b05340a98135004a019a476c563173600445718009002626ac32383330aea2a0c4764c8399061a7a642c0e3022d320e33e886e990329440da81c5066531fe0b080f498fb27644574b9b8d1a2e6a247c68f091d31ee3c88534826b1014201813498f306f42c8820898ef066414a4c758dbe11844f74c7392f2300a638c5b712091c9e2ca81b9069a1c9a613c3c50bc123c632388f090771a1441d40cf819e262a5a4c27d036e2d24613444b8896097c5a4c00b000600343c54afd96922bf42df888498df1bb44db4bef891613aa5a3c0b517dd286e1f98a1a95532d1c55485bf123d2e76028838a9447300c13b460794461ac22abc56b0afe15f42ba886510ae218c2ab884e848f16b4123860695c70eb45ce43ff87fe1052511ca230cca170457184c0973b00445ce4919909612ec48c4a0f87a228b2460c8e9118123b6346868f0012283c4764c6d80f603d25f3c1c3046128b61e78ba711d1261e2258be681df03bc51648c191821fe44c34b2d965a19dc47d4c678b921aba5f3c05101412dde3498c6684ab000c03081c104a92b5656a888493fb16544fe48b18af22342167c9a913762ddc16780c511612dde41b8c2115d92b560db82dd140227d64d48b2904fd17b644282dd13ea07044d48c6c8593002c00187be83ff2b540ff82c90b9a03fc2f689a9137603240968be701ce04c24fec05313f925ce2298ab288a311444b949758cda25d2467c34d0b2606f42a08b770c86191c2908a3c833b067420e8349119d31b600a81b3110931ae3258525182131a633b891a978b15945e24c678b4e0ad2632c49507fe2b6a1fcc09907f1318e4bc80d30fe130460ce8c10858f0b1c3534c6181a6030400a44b18a3e12c2216c9df085a2dda62fc5950896284262ec02d0661309628a8c2498b7034c06087be98b303240e2827a98af15bc2b388dc987306ec61c45278b5e068c2934be78d160b2415880ff17ce09dc13c89bb15aa00a405383a897cf27dc5be8292881702b42054b9d8012004c5994aef81761dfa362c6c510dd22c65c6827e859f0b3c5ce45b9868216e45f346c58ac615ac2ba88b10d8a22ba50ec9bb1841111e2b484468a3719fc28d465b88a628720b3c66b02cd1116222865a926f199c49b48a98cd622a236ac58d0da91cde37d8736949b0ee41dd86b48bd32d942f442898cbe0a22226c44d1499146e32c851a95331b9c602443f95aa10fa54ac6df159d0d8e32c8362943b197c559405982d60162363c66d0d8d10d60f384348187000c061497d8dba287232dc65b15310a6e335829a9253199c49446d588e625f220bc65f082d0b3637a86d4842b0b3410a4035806a2a520d8c05103612406342890082a30b6c0a8419f85a6067a2ecc6dd0bb11b0e0c686c2887719b421d4ac189da2b02319c4b50c65270633289c093af198c4eb4ae985aa26ea493c2d115d10b7e16f85cc8d8b147436248d38afe203a20cc639083117b60ff868b059203fc13c82b113522b5457680c903360e9c098807b01ce234c2f640f1807203c404041ad924e221c0db8aef035a09fc06480bb0fe131564018880978b2c0c28a8bc494db19b4536432d8ba20cb261bc5b30c4114be2ea871e865f1a1c3448a38832f23a41fe83cf07a60f444b64033832e00ca194c329065e14ba5fac59508962fd40404bb9977230da628c5fd01012a363348a8c97cf2f9c20c456d8ada2f82627c04d0239310e2bc8be0987b0b2457689a9167130e60d787f0985f190c2d84bb5836e2ed2616c1b5038a0052611c1a7172d105e2b48416984320c40dd87b0967306f459c4c0987fa112420a43eb8cd60faa601cc03180f06dc0d781bb0f15300e42781c103661ea2515c1b514552bbe1648aee88771024077843a95c3285434d4ad195c20f1c5688c01848e25525fcc1bb035e005205fc0bf019e0052305c2470c150b7e16f89bb16752fce2e786b497b306bc0dd87be97a31ad453885db10212f260e4837086b32d2c1ac8bd8842b171c10a8230958311945608820976b03146014ba98192071413f4ba1869a294462784209333) (q (ReplayFast.packedGroup 6 0x10c17283e296ff158c2b581db07d62fb41ea4b33831a313a166c2cd064206341c245cb857a275a048c5cb06960fa42a28b7f0c560714048806294332714361892907aa286408a470583b61c141ea83ea96371b645634b0f96b6235a366c55d05321b32137c9dd08410906120826e900f201c06087e6960b05bc1914ae395c606060c08224931300e439b440986ce1022236c46d15911ace16a82788c671a2c161898905da299c19182570d650676319819c95e3013408d4119823200f44bf4ae388720c8417a8928958b0fac02683d4957b0f541924a9786261d74546c0e7052529f618f82b302521d72535c0e7010108f606684f681370c8c11e81610136020252dc9ed13ae06041ec4a5193520052521c2670da528fe1fd8422947b314c055482991fa19ca001c003105128260018bfe821b000c08649ed80062b8a4e8c00313a110b6001842c828b000c0a248c5800623120fac00303e927760018c5c93af000c52148cf8006233a4c3c003130d1ff600187fc93a7000c62f49cd80062fd24dbc00318211f9e00187e692bb000c614409d8006027214dc0030535012e001804a9273000c4ae49298006273240fc003103d24760018a3c803b000c00e4641800619023aec0030eb91c960018724859b000c16646b380061aca30cc0030c310b5e00182d68bc7000c2f140878006021a2afc0030abd00be001802e91db000c5994439800610e21edc00307b504b6001812c87b3000c1ec433180060cc219bc003066d0e9e00183a69197000c4e943a980060ea219ac00306690e76001839c9187000c46143d780060f5a1eac00307a90e9600183a48747000c1d1430580060c121c2c00307090c0600183008eb7000c3ad422580060892454c00314b5088e00182228103000c0404893853e20aa43cc29d10cd133e6388908825720d4095889c82ab133c0aa84f290e719b454080eb08e229aa40cc59507e62e72374c523090a076c1b6467985aa0c9a2bbc5ff05f61b42006c49d0dd215dc19f85b7001a18d431c86788c171b9456f45478a8e27722e2c5470c1505162a381448a4f151c29342478a8e091a033c0670b89202e47685c4837f06fc2e2443d887a17121e1c3c30b89201e64085c483eb07d42e241e183c21712402cb9b0b890b0616085c49003151c58747fd98d617123fdca8d0b891fce61985c487d70fac2e247ef971617123f3cba10b890d661ac85c48ed71dac2e2429b853617123f2c8a90b89012e02585c48fc3151c53e47d98a8e20623dac9d70b891b5649485c48c0318042e246ab94121712337c8930b8919ae43c85c48cd31b542e2416782ce17122acc5590b89198e56285c48c831fcc2e246058c0a171230dcaf10b8917f651f85c48bf72c142e245f797ae17122cbcbcf0b89021e04385c48b1b2a5c2e2402f805e17122c5cb1b0b89162655e85c48213151c084458794a217122c2c9ed0b89077e0ef85c483b307642e245558aaa17120eac1d50b8907760ee85c486cf0d9c2e245838bfa17122b0c5f70b89149629285c483b7076c2e2455d8cc617122adc6690b89148e2c585c48a3b161c2e244958b1a1712242c66b0b89115e2c285c4888f16242e241e38a8e078a0f2c54703c90ffe2b085c4875b156c2e2436d8aba17121b5c54712390a662fd85c4840f148c2e241c78a3a171209ac54706d903ce2a38596807b151c1b5403b9272171201cc5830b8900de2a3866e801b0cfc22b86e9093a1ed4079841280170af44394003826a000c40386e5100a1b9c3fe86d7038e00dc01c829f053a1f643f0819104d20a6408a8275064d000e0018687026a1b5c57b87e4800704d4006800300160ffc01e87f70dd600ec402403d895612e41d6403b801a002c00183ff092a1f7409a86d7038e00ec01b87e7075a12ac24284810fee1b8422c87ab007a190435585c910020a743f08269040e186c2c585950d96171422387ee8c830034005800307fe04d425586408fcf0034005800307fe04d41e284b90c831fdc3708a550f5512562578c4687ff04d41ff880b0dbe311440243ff826a1b5c3428a52853300ec01b82690401081624a83fe807b00f401c83fb07fa19043fd4135826a071c32b8673038e0a743f0803b006e002c2b18207040a09a459c82988c83199422042c98de2294a09ac443038e00dc00680030072002c14f87d9023604d40c887dd08b21fda14cc8010aea20120e3c03b006e071c3f089a70fc9071e3f382990cce202c33687fb0cd617140e388050592305c54a42c9801a0a8416441c7838e14243f241c783ce000c00687e70532199c4058c51038e0b4432088070db2232a320c6410df626da465c0030016003414c87e70cd617142b8866d0c9e3194465867298cb1f9c14c866d0ff6193c60b867298a324c43f24c47897e0eb2622cbbf0fc9305e01b80390886113c08d81910ff930362648a8e85330a643f34135819a04d25ffc05301d62a944e289cc96ef118c5434b718cce1a1417c86f10d9d2d5e17682b095ef0b6462349e7893a279a579c18700a611cc08e410d939a04344e2448d88f212320abc2d902ad05d624f8174954b11cc5524ae3864e0c8c130822294f319ec6324a1b8d5e12bc57e49d18cca0e144e849dd87e601d42ca862917fe286a4d0c6f514c224da4c4c2c31819258e0238c1689ef1004236841e885b) (ReplayFast.packedGroup 6 0xe5c1ca839300de01b4035854d06b314543ff82ef8dde1a14177410189c21bbc342808711d2197c1cb8395072601bc036806b02021ddc3b085730ffe0bbe16a8a550b86317a080c3cd010e15bc4748453079e13e43aa837906720dec32f83d1085e0bbc080881c85df021c474865f07a20f3c1778ba707f62394066835889f3197c1e88a6912a22fd417744e789ba23021acca570842139c23b408789f2021c32b88910f0e23fc3428b31103d021e3c388ff0d0a021c46a835915be170435786b1096a12bc00985bf14952b7e3c388ff010e235437686ef149730a447b435994961e1c47f808711aa23941ac86ed15be23da1acc39700d601bc1c9839500da021c46a8a4b11ca310c3ff878711fe1a141ac86ae94971e1c47f8685010e23541e783cd0dae170435786b10b66124452188e508ba292c4778579067e0de458887570c722f02525c08711aa1e1c47f86850dae170435786b114860d661ac85c311ee30a462f4a43896a12bc37580130b7e23da3c3c2d504ee1e1c04388d5148623dc52586d70dc22fce16a858b8b1606440c18193103a089414f832107aa22422c5c327087209a42c54b65853a2162559c44308ce117440e88e5032212d42454a4b810e23543c38651072e0e541c9806f00da01ac5598859168222c45258467053a23040cc881d14da2242559c08711aa1e1c32881af149715e41cb8395072601bc036806b17c219cc45888e50886118c4608401096a26da521ca4310b206dc43b4a438dbe15e43288397072a0e4c037806d00d630a45a08be11162119c47288c1103a12d411e497b8dbe23da3c3c39700d601bc1c9839500da1b2e3ff86018a1221da2c5c859053a224228cc19d09f30b7443b4097918a1082043c2d5010e1b5c622819d11ca025c36f88f7088e0fbc5258c5f0d12004c25c8bf2812f0b541cb8395072601bc036806b07a20f3c47f80b313060b242ae8c5f092212f42d087b50c0219c43658385112213e426e84ff0cae23a42248b91016a20744d48097064d021e1cb8395072601bc036806b010e290c5b288f713121ffa043c2d5156625ec623858b0d620f441e6849109e21e1c3cc86af0b66146433988f70ca2021c47f4b6587a2311c1e6897b05aa2acc2c586b1092213c43c087c90aea15ec47b8859010e09a447f832105c22d922c5c3d107a60f3433a86870d121c4c00986510b16263c47784910d6a19cc2e7857511ed311e4bd8ab305aa0f4c1e6819d11ca317462f86750d121c4c0cb80130ca20d9c23783e70972311c35a87d10b660f042e78799070e23dc2b1861298bf1ac42e084ab002531764bd8ab305aa1a1c35785b30b7e170c47b88ef148614643d389bd1542069c13b497b95660b541cb8395072601bc036806b07a20f4c1e68443189e067447284610892207446081910ab60c8c170848b097212ac00985f70d0e23dc3578a430b6616844bd88ff09ba1b2a245c2d514a61444285848b0d0e2934009419d833a314625a86b095671bf45598c4f88ca116440e870911c92ace37d88f714862d645984a4385aa0e5c1ca839300de01b4035857f0aea21643c687fe93cb196455940918b1e024211bc683046d0566341815885df197c17742cf83ce0b3a4c3c073130d1c9e2ca87268fef058c4f2440988e610223b3c18d1485197632e87668427197410946db8db631a20cec475033915de37a85768e0301d449444ed89da1c0223ec4ed08f911fe276847e832b13b40ca44c189da13021fbc4ed07ed13a627684e889cf13b427344c389da130a287c50f0fed143628687f68a17142c3fb45078a0e1fda288c5110fed063e0c787f68327064c3fb418383061fda26bc4d70fed12b625687f6895712ac3fb44a989521fda0c8c1910fed11a623487f688e311c43fb446f88de1fda23dc47b0fed141628287f687eb0fd43fb45018a021fda1f8c3f10fed0fbe1f787f689ff13fc3fb44fb89f61fda26fc4df0fed138627087f689b7136c3fb44d989b21fda26ec4dd0fed13f627e87f687db0fb43fb44b389661fda25dc4bb0fed12e625c87f687cf0f9c3fb46f38de61fda25bc4b70fed12f625e87f689f313e43fb46ff8dfe1fda281c5030fed11de23b87f6896b12d43fb46f98df21fda377c6ef0fed1bde37b87f68317062c3fb46fd8dfa1fda23ac4750fed292e2b08a4a988f0f441e986750d0a1aec47f458b8baa162a009c013002200243a14c458dc21bac47f808711ed30ce16186fb04d2275a0cec6490d0e1a240ce436d8ab60d9c1b64c2988c61bac54341e183c2224260bc49d0dce21aa5d2c3d107a60f3433b86db16e51e4e28a87928ad30f4c1e783cd0a2a15a419f8ba48ae714542b4854c80830f441e783cd008215cc1bd8755182329a44a8842917eb18e42a64a5b91f61b64596487f84be21da393c269151115361e783d30a990e0e393881086fb0e0c1be842090c30afc52d482584c60b3637a82cc8fef2fd443082a1104a21fc1688c11019202ec57d87f6982321fc4e2c2d104f1042e49481d702162712607cac500752ffe329856717ad2fd643f8bed85a20b2a5ebc6d90ce52f5612e82d106412f3e168814c97570b4457d49e582c2057c4f24ba18ab60d9c5d54b9d8b2a2fda5cdc68f0c992e2e2428c0e96a3163c4ef43e3835e07542918bd483bb15740ee8b5085cb06bc13d40438762))) (q (q (ReplayFast.packedGroup 6 0x2ec440e42ef810e0e6c47d404184320bbc02088d485df11d41a6858f148a068400984b31336131a0d0c48109121072020c2190082068442c82a1103a033414e827b112207140da8191190a1d0a123c397072a0e4c037806d00d6194432a84e711fd06862c881a080830dbc221846908ee10cc4748041103906860de836f07a60f3c1e6827b01a603340608bb9103a1d0c0e481a103aa119c2a086530ade154c19c8ba306f10866123835908620bbc1bd82190026100c254850b0a0e26dc20f80cd0222207415088590b2231e430f8a2a84330d64177824706f60c1404388fb043223fc36c86510ce6158c1aa84b1037a2162182c8d5072e0e541c9806f00da01ac22984671182207420088c314062ec407281b50e85086628f85bd107217e434686670da216c444882190b222d9210cc623145625844ac823f060a08621bdc2ef048e0d6421883ef069a163c2838a450952004a1aac5710b020fe446a42ef91de0d5428a8359010e0e5c1ca839300de01b403586530ace15343cb87cf14b623fc2b988d505de00f4460840117b50bbe2b385150ca615343cd87790eb20f441e783cd08a610bc1bd82ef01ae00fc40e8191023515ce04383550ca623bc2b385150a9a1e5c3e78a5b11fe091c1ac843107de141c28784a9002617e436883a5157221da1aac08711f6091c1ac843106aa111c1f785070a1e12442548013142e17dc2b083a511d2188436886550b6623fc36c867715c22cb21aac24706b210c41cb8395072601bc036806b06aa193c328865511fe230441c84f985322704009435591aa23bc1ac824708620e5c1ca839300de01b403583551182156c27c84010e2913e612383590862021c47d84910952004c41c88ff0db22cb43e68953158e0adc2c5443187da12cc283435586b2091c04388fb11620d5436c881d11fe064414c850f0da20fd41c24359848e110c234847708ea23a440e88d506d2010447782ef06ab195404388fb11621b6414f82a106b223fa177c5790caa0f441e783cd09f215cc3aa879b06f61de461540418caa0f3c1e682ef0ade13e4020875510b20dec2c881bd007e09a410442ef8caa021c47d83d1079e071c2c688ff0db22cb43e98779085e19cc06c858111221ba442c4247810e23ec47b835511d2122c32a86e50eea021c47d88f706aa169437288e90caa122c12388ff05de2cb45d287d10cb616cc3b088d510ee1a941a681c30a85091e04388fb11ee0d542d286e511d21954245824707f2234446a43f988ae0fe2123c08711f623dc1aa85a50dca23a432a848b07a20f3c12387a514d2254427c854d08aa18e440e8431032203343d0424791ee0f4c1e68613166e16cc127887703860b441188235048e1b441c281930126143a2d2c8ef010e23ec47b85b709160d5447486550dca2e9447f89eb0a33115440e81910abe21da245c48b0aea23ba245c56b0ac60fe42be88d487f311d4403834d0b0e1f9c1c68387037a07140668c4886ab23dc04388fb072e0e541c9806f00da01ac37283550c9e156c2b583630d950d5604388fb11ee1b942348401072e0e541c9806f00da01ac4b4819d06aa00f432983630ffe01dc1a684b30952108400980d30182147c3a181b5117e16942a14363810e23ec1e983cf079a16dc3c9435591ee06741b382ef11fe11a41aa881d05420a7c1acc8590daa22421aac191019a142c287811d09660fe2177c08711f61b941cb8395072601bc036806b07a20f4c1e686770ca22dcc2d985b710ee1ffc16881c70386150c1aa897915f61d0a0cec56b0afa0d9c46a4101839e2162043c359010e0b5437e81010a3223dc17786df09162acc46a819d11ca118440e819107a60f3c1e68323064e0b8412783630c2d122e043851911ee040436f8659091514661ac86fd17e510a625c86b482030d6437e82d5020223fc3898a5509ba317c2d0899286b30b5421488f70df60d6437088ff0e2631bc43b4359989e0d62214cc4f0dd60d660438653091504061ac88e511d2040422780870cbe10a424542ef810e15ac177448b810e2b3c33982ef85de23da214c2d50dae1b8437588ff0e2623dc52a89010b82290a1acc8e90202113c043835911ee0fee3758ace86b30f3c1e8808711d2197c080844f174e1ddc3b08397072a0e4c037806d00d60b5437d82ef0ce61534370851511fe1c4c52487fe85df021c1cb8395072601bc036806b0851040604388e90cbe0f441e7810105aa1bf4177881d08aa0fec4728ba70eee1d841ac858b11ed10a62b185670e6e1ffa1acc087072e0e541c9806f00da01ac2b58acf0dbe15341ac88fe87f71bf416a84b507f6294c35a86870d121c4c00986df0b9e23da177c6fd010e0b5432f8397072a0e4c037806d00d610a4221847b08ee2354472856f0ad21ffc177858b0ce625ec47f4429810e0b5437e819106460c9c11f865f07a20f3c245850f092212d404f88e5010211240b58ab51721040637e810087f7021c0ce865b11a9040608082d507f61ac45f7816516090fee25584ff160a13aa080c4d909c21bbc474810111aa1e1c21483fa89f3197c1e883cf182110a637784490a3223921fdc6ef0d0a021c32f83d1079e13e43ca879b137a1de45d3842911ca0fec31c8475096a2494356841d175e23ba3c3c0870ac615c42b5856710b223dc554844b0b7f0fbc31544f9810e) (ReplayFast.packedGroup 6 0x1d5c4a289bd14fe14d4299840f0c5e104c34c8c42820314740de878d07d6076c186820281b306f45cc404b872e01ac0378393072a01b436b804111ca012c22c86ff11ee021c22e88d504321bdc47f8a5b0fa21e640b287ff0ec2118440e83d3079e03642b58553166e07240f5810081b30104472845d11aa118440e839700d601bc0368393072a1124460855b06ce115c0e384090bf6186c2d08a2b0a7e07143a1404b8dae021c47d804111ca0e5c1ca839300de01b403580d911aa078402586ff11ee27bc3ff86f711fe19dc0cb8673159e158c2bf819d0ab6071c42c85fb0c3616845db404b810e078402088e511f6305c3c087c914b623fc36b867314d2283c06c88d5072e0e541c9806f00da01ac37a88f713de2b3c2bf87ff10b2012c320881d053e22420f0c6d7010e23ec02088e50c5a18c410c849d182e1e0c4a2895312e21a7c0588ae481b303640f082198ca21bdc47f41e181b21bfc47b81b18afa0bba06cc6d7010e23ec02088e5182e1e043e480d914b6182c47f86f511ed036606c88590082239404388fb182e1e0c4a2849d072e0e541c9806f00da01ac1e883cd0c5a194c4888bb30ffe16cc0e381bd0a3a14fa06cc08711f60e5c1ca839300de01b40358581054219cc330881d053a1944460807791222a0c47f4041872e0e541c9806f00da01ac02086510ca6195432b88ff1182224454182f9103a0fac15088588083021c47d80410dce01dc47780d911aa068623189f281b3068403b88ef010e23ec02086e703c223a422781b1069e08744a882590a4a081c3a188c50432036210ec04103c223a4227808711f61b9c1e883cd0f02092c278421980820f441e78479017a259c248848710d6228c10e8780836301040f088e9089e068432586470c8601dc477808711f61b9c0d885670a4a092c48e886b08421e0423c80d981b220720f0c1a10c96191c321807711de11ac0f08421043206c448e85670a4907860d0807711de021c47d80410dce078440e846513de23dc31e846b060a1ff20f0c33908d60684325851300ee23bc04388fb00821b9c0668b9f083e21642bd81e111ee0d1c18241e1810e23ec2db89bf02c9068603b88ef010e23ec02086e7072e0e541c9806f00da01ac0d081e111ee16dc2ba89ef18522e941b1844f11aa23fc460855d16b6100440288c483c301041cb8395072601bc036806b03c2110c231844f08ca2354460881d06f62e7c42c437b872e01ac037806d07260e5402081e1089e230420081a108c62354232881d08860ce403b88ef0af6033420f83050a2a0d1e12c8795137a307c29943058ab60d9c2fb8483118907860d0807711de021c47d80410dce0f441e981b10ac615ec2bc856710b223541a481e1049621ac3c087c90c7e23fc2ae8b9b1015092e020808711f612841bd41e1869e19142028403066a23142b087f2834301dc477804103c223dc0d088d508c615e40d841e180ee23bc04388fb00821b9c10c89ee834308640f0881d034211e412588ff00ee23bc04388fb00821b9c435878112a209645a084470cd621640298391019a25741be41e180ee23bc04388fb00821b9c23289ef11ee07842b381b083c3010412588ff00ee23bc232808711f61b9c5a08859053e0782125c07711de021c47d80410dce0f441e9863f0fa61f443c487610f32059447b825904962074232895f06f5092e04388fb00821b9c1cb8395072601bc036806b08f20684435844f1182100412542598ace0d1a125c44706da186c1b3858504960e3407487468343010404388fb09221284518883e80ef021c47d80410dce068410c81b104b2235403b88ff04b223542b18219010e23ec02086e7079a0c1406981c504fa151421682b70b6620743de837b954620fa03bc041010e23ec1e883d3079e0f3433b898f0922128403b883f11d2034451f896c860b096446a8563060a15ac2b888f710b229140de8b5111e2190c290891d04f50c162ae81c70d56161c0da87430182101445d843d0c9a1a3c00942598ac615bc2c081c71702216210cc041072e0e541c9806f00da01ac221844f08ca230461a881c8363021c47d8a8b0081068604388fb00821b9c1a688d508c606c447f8673069a23542be856f11ee06841b4858c836301041a688d508c60ce404388fb0dce0f441e983cf079a19dc31f898f0fa612843ac883f06f203442c08a2910b1010604388fb072e0e541c9806f00da01ac1e883d3079a010436b86f70dfe23fc47b86770ca2122c5b985b70d950686200843d038e2c3a0b2c08711f60f4c1e685b70aea184a020c04111de0c142b1848b0af615e42b388f710b223541f781650ac221fc314416583620fbc23a8219034218a4225825909b605944628390834306c41f784750432160c0b28391118a120424484db13a626da0b2c475043201441c080810342059400984b30a2106c61f78475043206c41c3838f06920d642c185610102136c00943598c5207dc1d64305860a23dc2c582d110ed0d560c88116868f14542a640d988aa021c1e883cf14d21f242178a5b01ae036447f8b4f11210c1610c8247010e23ec02088ef0b6e1b945d288ff09ba23a428c86728083086402088f709160c1446a8475069a068443b81c305a209ec1a3897901a61d0a182c305038621da182c24706aa2164150830486ab06f41778467060b)) (q (ReplayFast.packedGroup 6 0xfe020803f0ca611644ea845906420b5454c8a251255010601f86530dea09a45f48bd505aa2a64443403f860e158c2b7856b0ace00fc46d890f122606f41348af90612273201fc667052a074c183893901de099c0108af9012a31e410481bb0f5d008648f80450029004e1e683d100d601b40378393072a0e5c04388fb0082239400986530042127422c86e7043a13c42b185670ae21e0c3ff8859128a254c0de81f1067215142d9827b0162256a010c0130ca60104472808707a20f4c1e7802111d211245d3877712d61d843e78a5b11fe00fc42c8571053a154c44881c916a500fe009839700d601bc1c9839500da194c1e783d10082239401088e908922e9c3bb876104b21ffc043896b0f9e296c47f804b11f606f401f8a5f11aa229c2c98c41070a059437288f704d20fbc1928a33032f060c0404165879e0f4400986530082239401088e908922e9c3b989530096021c47d8acf11e623dc41f82d30b1500860098653010e23ec01084dd11fe1b6452d87cd0fa2254c3b08013072e01ac0378393072a01b432982590ffe0104472808711f6059442c81bd14be229c479878d05a620fa0b2c0130ca60f4c1e78571053a154c44882a1039229b440e40218026008446a803d007e2164150829d103a22442388ad6807f0e5c035806f07260e54036804111ca004c329845d0ad21ffc2b783d3079e0f340d888f7044e09a40e48c790aa600fc4cc879a80430084448846f0026194c025804111ca021c47d8397072a0e4c037806d00d600b414e885902ca0e1411188ff114e1b6452d87cd0fa2254c3b088f304b220fc3ff82d30f1905960258bd510ed041623780530322046c19280e90eb901de30c83d5179900b61f881930a1d0086237843b004224c443b402190ee06cc0e087428027021c47d860111de00b400988f70dca05942db87a712a600844f7845f056e09da010c01311ee18044778575010e23ec2db802d009601044728397072a0e4c037806d00d6110c224845908c21174460881d11aa156c1b380210cc62b5c21b88910c92018432b850f174a0fc447f860513a10186082827a80430e5c035806f00da0e4c1ca804111ca112446084590c0223bc00988f70aea021c47d85b7048e13745d288fe80271804025804111ca0e5c1ca839300de01b403580130886112422c845d118223541b3844707de07841c78021077e0f0428385110c4218ac26f875a80271804477804111ca021c1e783cd00ee23542bc833f06f21d543e4801311fe194452d4013879a1804477807711aa15e402088e5067e0f3c1bc875514d2065c2ad8061005a07c41f682990025065e02088e507a223a432a8a2c8027012c26e89c11072004a03bc061005a012c02088e5010e23ec1e883d307d20fbc60b81f10f020ce453487c90496283c31f85f709f223fa030c60111de0104472808711f601840ce81f500ee235410c857b10b207f447f86d90cee296c0cb87d303d61e2460b41fd809621fc2c4407783ea067430088ef00960104472808711f60f3c1e68579067e0de462187550db229a43e488ff00ee0a644c8885883eb0674030860111de012c02088e5079e0f343178651049623fc46a82990af20cfc61b8b10833b00b430088ef0096010447283cf079a158c223852311aa216419f837903e21d543ab8a690f92251403b862f0c6219441238b11082623fc2d984910532143431383a50da101de043804111ca0a845078a5b103a0a7403b4061805a1804025808711f601044728397072a0e4c037806d00d60f3c1e6833903e206742b1844711aa0d5c1ae8379077e0f0401587550eae21dc53487c9128a018433884a50826106c31880b5141e296c40e88ff08e2137428341f1810e23ec02088e5093a1b9c60b8783128a2a7420d82b7172d0676300804b008206741ab81f503e218a4131887683e30104472808711f60a642d081f083eb012c02088e5010e23ec310866f0ac207c647f80130db219dc0cb84d7080e156c1b3846f086d067630088ef00960104472808711f60efc1e086210c560a642c188ff0db219dc32881971886235423782c0805b1804477804b0082239404388fb07a20f4c0d3819d11aa07d447b81f1088e00b41af8c13077e0edc33786210c5623fc2c186d90cee194435d87d30f120bbc0cb8c1716820d9c237885903fa2652177c04b00822394221845905831444454850683eb021c47d804111ca1b940b285b70aea1e9c4de8953111614c455084110bdd07c630088ef034e067446a804b0082239404388fb088e078412581f107de0fcc60b878114d21f245078a5b06ce23fc1c285fc83e3180447781a7033a23540f0824b043215ec42c844700960104472808707a207d4516896b0f9e296c47f858903e2112c16086470b2d07d630088ef034e067446a81e1049608642bd8859088e012c1b38669071620741ac829f053207d4448424b888e012c1cb8395072601bc036806b0ca2195432b88ff1182224414c83670bee27042fe801307460fa43a5814283c3111c02088e5072e0e541c9806f00da01ac224845903c2230210cc21d07de086210ec087151623ea10cc4470096021c02088e507a207ac516896b0f9e296c47f82990b12089417e84e10da107ae1b3846f070d07861b3846f07de0e1a0cec08711f6010447283cf079a11742bc833f06f2) (ReplayFast.packedGroup 6 0x21720a3c1b703b6148c12f820280cb2254168805f0b660a74032406b8db21af2032c85d036e2f5412e8163064d017e02f83d3121608ac168806b1212051c42e80650db224344128b3c80cb01ac484826305a20c9c119822b00be01ac484814704c60b441e9890b058a22ac33e884305721a743dd87c10e7a1e3c19082e102c607040e188a10416023c0324163846a08c40478162828f098c16881b7124e08d45b58023011e051c032406b87a6242c16882c51156087c12e83d910ba0a7444a806b007e14244218309120a0ae41e0421f87a6242c16882c511560c84193821f0572210c119c06b030e0e8a10fc2e104560b6c1e9890b0dca0b4416288ab0cfa1a743dd87c10e7a1e3c105808f070a058c1e08396841708d411981a70386082c482863b0549017e02f8843043e225414e829f0721087e02f806b1085017e115805f07a6242c1d082c511560ae4168821f10ba0a7444a8509048a00fc48283d906120f02122c3a106420bd458c83d482c7058c1b1421f85a206dc5ea825d046209145d5821e85b715fc2ba856b10ba24140db81be80bf0b4448483a107a6242c11582c50852158c207805f0c4e0f741f483bd07da236411a895504661b9c23181c1036609143ee82db16b2243216dc46307a6242c37382c5115619f436884c917661284549884280bf158c1d082c507a6242c115841d00be10b411882db0ca617141bc882515822a2a16dc52305b510b60db82db90ba0b6c14e8894885324241d0822b058a103c311862b077a10766008232881f098c48443d384560b7435780090d0e1a244828855149a0f4c2b188a10aea27fc48443d385ba08ac35787130d6a1a1c344885509721b8432883cf879e2b04339422b8456242c4fb885d167a0f4648583cf85ba2992115c50904550f361688ab714b108ae168822b079a20842af892905f6094c19043cd926206dc1e4c2a110b90e8e1d18894845724141cc8909058a22ac1e082b9108601ac44a83a305a218940c3822b064d0f06486865105a20b14455867d0db6200c3dd873d0782208455b83cd112a09c4171829d054a217410581b717aa09745e98acb07910f36168803f03220634277802e87832434372829f054211542fa889510ba240c1dfc64106a319b41a843998732225416d8bed10b90b6e150882105a2021a035c2db00d50e661cc829d10b90ede2ad836709050e8e14f882087330a7c41082d111f10e5e5f38904858b218441082c5053e2252162c2ed058a27b419087f707b10e560c1819301010e4e0048b4a872321745da8820871f1e14278438792160b5447c4381838e06f428e81cf141626e21bec2d50012319a1bdc3f50a0a2af21bcc3850dfe098c19282630dfe060c04085ff0aee13642808ab90c4e174c42a4363848a02021aec5950b7d0d6633284dd0d9d0d5e22a89028593193c32a82c9122e063c07582488593195448b847105910d2e075819102360d1e02783d514f50bbe066811685af0334591827a8593125c53680eb15922fc405d88b88583100c254892484b31d4c3d1425185a62a4a125c6850591091e0668a068027004c3814227802625020bcc01302f1087600982508433004c2dd41fd80260e620fac0130e9907c6009876283d7004c38e41e580261c62038c01300e10676009875e821316045f040ed8332078a01cca95110900263878771037a03b42b18009021219440ce803910ce078636f8be081231bf421440398e1e06f416a8b391352203c01c809103630a7c428419d85aa1c3c0e181b5038a1e2c4d48195854220420b2c19307a9042600480ed05aa1c3c0de877102122ce442b89a908ae163c407886708c22a52084c2d50e1e070c0da81c5021226a43c54109836a07140de82a10f7e206c22b829d1026042413c40098e1e00240e1887a81db0b5438781c3036a06f407680090ee21a2434386470a7a1cdc4ee801113520efc1a586b50dae21ec0b2865117c215f442d886682cb215c150881a80f701ec4d940f185aa09f2004c6890d0e191c46b80090a861aa413b40098d0e1a2446b8649001203c425f8423028b06d4060839c81e31a1c34480f080131a2434386490052002425f842281e3070c38f40ed8d121a1c2ea85d70e3d024613c81091671021e571843880df219c262885680d70b5c01fc323064e0bdc1ec40078dca001c1b78521037a10344dc8acf0a39008622c86e70ca6008417c83850ce6158c2b78567111e226c0de8c40804300fc010806a807f00fc17c802108b21b9c329878d00db0dac339403f8ca624cc54c4021807e0ff422c86e705a60af403686e30ca6227442488b30cce0a540e98b83105619cc49b89770ac6159c010406d857a0b4c16882b7007e0ff421384590dce1bd4134806f064a31e40b9809500da199c5a78307134203b463f406d857a0adc34b8b8500d901be24e84590dce194c6418a990f821f142b185670eda1e244238b09028a209a036c227093a2b6c4c080b109920b942bb81e480d71bd4025c269064101160de899c80830b543788a5506420c8c134825711522004368403f807e103444b819f0082227c16a86f10d0a181a020c19f081a1a5c26180410ac615bc2b38933111e226c37a8269037a2f541928bf7096231040488195161613940af8407091d01063738653180900fe5a78307007e099c12e80f110f9))))) (q (q (q (ReplayFast.packedGroup 6 0x159c2b5804901b621a2024c56b0ace01241b58921104e30cc4574049837a297c2b18af501122052007c013084e02bc14f829d089e1b8432b8a1f152a1f543e6865b0e7626f44a986730ac6159c02480db070e003c16a897881b7219c39b88628093159c09a8049101e217442b8863019a11e41a689e908d101262b380491042209c40d8383105501262b3804911b2237406680d908fd01262b3856300a602241b5890504d21c9c02480cd08f2265c5088b9d03921ebc4ae842101ae069c4bc833917f60af463e408980a606f4246820904d22422009c44f0dc2195c3398013053e0a7409383fd015e13343708657143e1f343e987791686111414285490e2d01be14f829d0dc2203c43483cd0cee00c452e82b70f7626a459c845e802702bc14e844f0dc2195c16a8013152a196c43386730df6159c03788628027195c370844f053e0b541fe80af099a109c06d87690f0219cc567856f0ace04f43e687d30ef20cac5a18445050a152428d87170d061a0406e849f082613c42798089002504f616a83fd099a305450f86c101ba1a0433f85f30a96127c0ba8b910e1a104c27980b101120ec45c487fe81b7195c370844f015e133453487c9130a1112057c29d053e07cc33b8683015e21a441681ad116902be0f986830cea036c0578657053a0a7c266844f0dc20b540ce8b8f01ba127c41482d504d21bec33c832114a61abc0b985d109e604f4452878283e7036c05783fd0cae0a7414f84cd089e1b8450f8a5d0f9a1f4c3b487810ef219cc5a18445050a1c5c16782b5055607ca167c3fd089a1d1400d42b5893a127c470884b116210ca155c2d5171e23f413486fb0cf205cc27a84f306e6127c40d8bd3107907ce227867310ae22c4226857d10c61274433898910d1036e05783fd0cae0a7414f84cd089e1b841b780db101e067450f8a5d0f9a1f4c3b487810ef219cc5a18445050a0d9438b874f0e92006c24f861d10610676407844f0dc219d4341812710a60b5438d8aed0b9a30f44d4802910c61ea40cd82b516ba19cc4f588b681b7195c370844f053a0a7c057836f081a1334213849501b629a43e48a5d0656111460a86c10d0219fc093836106ca179c16a8b8f0e9e0eb406e81f5093e0ebc13c8277016206ec0f98c0906be0e2c3b683dd071d036e32b86e1089e0a7414f80af06de0ff426684270ed21e0433980db024e287c3e687d30ef20cac5a18445050a0d9438b874f0ea21d2400d8493093a126c24f819d1096145c21941278cee1a0c41688b5086e0af44d440db8ed2113c14f80af07fa0b5406d868301ba127c20a80b104f10376167880d05be205206dc6570dc2113c14f80af05aa19cc3c0876906de0ff42668427143e1f543e687d30e7e1de41958b43088a037406d828506ca1c5c5c7874f0e921c8c00d84930936127c0fa81270b3e145c15582cf104d006e20a841309e214ac1d8801a879b0ff414e844f0dc2195c43188690cee127452e87690f76104c339852d0d350d8e02984790239038622786e1150d02be14e829f0dc21104057880f1352094415e82d5056e20c4429886912fa285460a40af88820a7c00780c104f606dc40880c104f606f44bc82b7080a195c266844f0dc20af416a83cd124222d43418271182a1f5439f82a70ce627ac458811f0ac624ac47080af00a611e40708362879b0adc55887cd12a625f45af400f801e20841e6887a8883195c14e829f089e1b8422087cd12a619cc2258469090620844858aaf11f2189415b897d1085120e3708483105a2f6452f881514de203406889b08907033423fcc0304f511a6370880f10d2300c22fca5f0c4a2a9a225c387088f203c384885c870f1a5c16a8ae9070e10f44ae8b8901e206ec5ec89dd0f5e10842bc84790efd0e1e1c38820888330542ec8437087610f4410838710b910f606680d30f7e2ba4407443b8b9a214c5c680f0886f21a461c8a5f116910ce434882d124203141698b8888630224278442d8dfe0644192434395f60d0a10fc6fd0006087c0c1875d06411076134841d0dfe0c82214c44917ad107637f821e88332fb4418440f8cae0a7c339880d0ac615e45fb883c868725e43d881c110c9067e0cf88348127076c5c5408d812602341c540b7816e0d0c20c8a0485e324a408e42b585620ad41788a62880f26a455b8afb0f550fa637381a086c70c3c1b143d380a6238a1e7c2ed147a299a1adc59313bd0016002800f018226dc211847506b50f065f6888880ef19b403b437b8dfe0dea1dec7e10ade2a2a1ccc1bd09610e5e0e3854087231bfc5b5437988b22b3a124caa501d61c041244363823a1c04040430f83b22832184c0bb01c6286216ec4b50d59065e237819685b70af445540138762004a0cbc3ef09ba00b42bb81970a1d09ae1358546847708fc11d8c2f0f390b162ca8269142d091633684ab0902101c241844101d611fa11ac4530dc2279210dc4c10321017e02f887a80f30c84191875d00f2057c34982af14be26ec10d4233857a0bcc032406181d201843ae832484570b84187830d0236047406b827517ca0a2a113c2fd070a1d740c98326843f0f540c980028417048c092822680cb0c8419181830eb9017e02f85b300ca242c16e86b50d5e1a1c344871310aa194425c86e10732242416d83ce80cb017c03282d10a12133c5f68087167a) (q (ReplayFast.packedGroup 6 0x14c02681fb07aa0c040ba877f017a236462684490c7a23720bac16f02e7038432986d712e505be0b7803d021a075c087892903a603840b9811b17be038c075875d010204d446d87b717ee032c015856312060e241f88459024d05ce029804d00ee236a0b7c0e10ca600f408681d7021e24a40e986d70ade05bc08d8bf1009a01dc3db80bd02d505be070856f0ca600f408681d7021e074c36b80e301d61edc065816b97c2240a087c929166629ac08b410d952e29b41008047009a0f5418082930c86038c0738081021a1edc0d2820f10f904360708a6d152e080c2b1820100a6011c026893707aa0c04321829301c6039c04087d9021a1dfc0d2820f10e9043636b88d080db132460d403d821a110c36b80e10ca6043c01e816f063d00f601e847708f61bfc08684430dae1d741338a970626039c18081f903ee0454321806d027328ec626406d81c2194c036403d821a03840b5803d0eba099c54b80e7126e01dc0e981f7022a036e23e80a9819604e201ec0db01c205ac01e810f021a0c7c1ea82f705f2013427682010412074c146828f01e60454004817311da02a432685370a7228bc05e847d048a21ca0b9c02b004622341fb83bb077228ba06dc10f01c2194c08684430dae09a406d816f95b20f5209cc03d12fe04e20b5c16b04d22e720b5c16b04ce24dc38784ec82d7038432984430dae289c5fb4139817a044e3db877f046a1eaa087c319027208240878113143104e62b1813901c104f654a89088277129412a41398886049e36b89ce81c3076c14d80e1158a0802070c29b181e076c242802f00ea0fac18481af037629b417c80e081ff1b7c56e892e81e31b7c49140e187520cdc304855881bb1bac370892c815f0804085804d157902b62528848814f0fc4040407995fa0b72038c18f07e2143a037c52503aa0db202cc39f07da14340b784ea800f001c024c29f1019001e00380130d6e0a0416a81910dfa26a41918327047e00740f3804901921ec450088328093173413f830b02d6016423d8116803b0b544d4883115d21ec461080c901e1001e009865710961b6414e8831003a210c2248049019202ec3d881af000e01bc0e7859303aa2fdc1348a95109101be42184490db2211c20789eb04d22122003c843089220f400388b1108d001e41e81af1086001c29089b90b222122024c927106500d623d8ad2803b064423b80cd12ba047417283631276011c3d8401b83e21d0415d40138026003c17582e305c2133422786e10d6e195c0248035011201c41fe829f05060a1c0378b430ee629a43c0867300360074416401b928a19dc24e8717006e13cc394801a803b22d44258187003901c601a800f05c601e414f807080f3022403c898d108501e638d86a7115501c64108815058e203201ac013001e0b8c17084cd089e1b8435b8287006a127c0378b4301c229a445a8781057a01e427984ed02e6036a01ac29f001e0a1c14e804900260ba417582e30cae00d445a886912160af40534035899a113c3708677094200d43c0878314d21f244a9842f0c7e1a6c339859b0c1e152c1b2825909a900d625084cd089e1b8401b84f100e229a43e4842f0c7e226401a40718cee1eec339869b0c220ecc1f2876500e21f8c3ef87f50fae1fa40db89c68093113c370804901ba038405780ac81c3128433b84cd07fa00c452e87690f0204ea06ec0490026003c17182e1099a113c3708657116a0af4056849f01c224ac143806f1686036c5348173164102be009800f05c6113c35b865705b60af445a83bd053a2a2c07083e910a6158c459829f115e0f8c40a81c701b2293c3f540ad8dc2195c056829d10ba1e344588904815b25e4053800f05c60a744298c0314bd029e0f3814c8093004c00782e30cae0224024884b106e0a7406e878d108e15e4214884312f2287452f4049801e0b8c04486a7001e029c05780ad0d720b8c04482e101fe036c0c38013001e0ba417584cd089e1b8414f87d7104220b41fe804881ff004c14e806f10b9037614e8830815f029c00782e301120b84266844f0dc2195c3e987790f1219cc14e8287168610bc1b984f502e602bc06dc269063d02be4298831058e2172056c00f05c6022400982e1099a1b8432b8b6d0c7e19d445a884b056604a41128c53053e20b2053c00f05c6029c45986b7002613b4053800f05c60224170807910f1029e32b80e081130af45ba404b84ae24a2024c03114ba12743b4878112e200dc279813902f1007600e831f04d213b2009c44f0dc2195c339829d053e004c00782e305c2195c14380ad0ed2012c02480ff0b9a111c053838680970b5422783fd0112012c34580ff15da1734158819b0162029c0148b3b16f23022025c85311661bec02540898aea022424f8415016217343628556815b158c266844f0dc229a43e48b43085610bc024863506c22db42f383ad0d160b5407f8aed0b9a0ac422381b7035e06ec05383a916f9022606e880f10a630f44314037886213ca009c29f053a1adc1408427006e003c17182e1089e1b8432b80ad0ce6158c2b3801311661cdc457401385aa004c3c68088815b113c61d40898d160b5407f82b10a4e1934056840b087a2d22024c8ab102a0b5406689790875004e43388630df60df2007c013084e02bc09a829f053a113c3708657001e19dc34186730ac6) (ReplayFast.packedGroup 6 0x21d40bc807710fa11543398acf0ace269444080451452046460c80c10f1505e60ba83eb0ca6069443a826700a205e4440804501b505e6133807510f6044c16a8887057a21bc33e817507d6194c15b80031022159c339844308ca115406180cb10fa222444284010cda06b20bac87b05f20bb41ea888910de1944341815b02ea0adc16a8311110e05e4427819d080219b40d2887508d602bc467826b110222140d6c91b0e161eea0d2c0031022119c33985790ade0404440419d800620440ad82f91112194443e84550ce6066c43a83690af215bc3f788808337158c1ea80af1882159c022417982ea0b54443887b07aa0be4444815b0ca20a8440880cd08da21f40bc858110ea11e407641798ce619842298023009e21d20bac87b02e72634089816f902205ae150884e82b70be444482f50dae1b8436f86d9072a221444382d5087102be0ed8495015d055637f835c82171004235810a8117022c10e414b8afe15ac1f5884e82931d74061413d889221f209cc4bf0e3d049e34288850dda286c480406f892a01ba08cc52106b5044e4dd810704f1043e4d48a22806f132c3408ac3047200dc0aa8178821b112422e881110fa0d2c43a410b86ce16144b4816d09d1041e4bc80d30f1503fe2e1852e819f20cc5af80cf16d103c625786890806056a076c57b0ae21f9c44040e188ee0d5206dc5930411030e37b80c281971bfc061c395064902f65fe86da81730b6461f40ab8156278a057c2f707aa1d7454840a984be1bfc20e822d0c5502762ba888080d32cd4425405988e22b22026c293052e03b4242402b831e0134050811d0056052c288404b854618dc15440038612301c001403d889e1bac4f5402b95d61442011c19108ee0472001c00301b6012c083811b08860384011802b007a282454a88de807b008c0708003013a012c06d81070236110c54a89128057008c07086530006027406d804b020e045405781d30ade00ac48986df02d602f406587b68057038401180030096036c083811b08860464238813d0dc215bc3298be0804703843298003013a012c06d8107023600ac01e8917125a0464238856b0045000e04e804b01b6041c08d802b007a038413482090ac61f840018917023211c4011c90d1532042c497400381c200f402580db020e046c13482090ac61f8422185f101c200f4015804b000602bc0e980db020e046c08a809d04d20c941ea82090ac61f84221847106f6291c369802300b22f5c03482d91229027602580db020e0454058811b088602bc0e4802b000600f407080a901ba11dc078830d0412027407f80b911c624b420b89c28173027402580af01b6041c08a81d301720c2459440b9817203fc083802b0096000c070803d015e036c08a811b088602a406e847701e20c34104856307aa197c21380b103920dec36980230186016420b806905b22f5c47040c3821a02e604e802b0096000c070803d015e036c08381150236110c05480dd08ee03c418683d503a6075c061814901721d9c1bd8014821b041c015804b0006038401e80af01b6045408d84430152037423b80f1061a08242b183d50cbe109c1bd859117ae1b4c490802307b601a402cc3c700b103fe083802b0096000c070803d015e036c08a811b088602a406e847701e20c3410485630cbe24345eb890b07b621ea04ec04b01b602a406e81070056000c070803d015e045408d844308ee03c418682090c1a158c54a809d01fe042e1ed888881e3197c05881c9064a0a5c134825d03f2042c086810f11ba2414078856c821f043443d85650cbe105c47186df0ce5043646f8909082e247a085c6430271041e057804b005601340fb8abc81bb014c23d811a8153038406d802b0096000c15b803d020e02a4029811b088611e406e832504d224b448480310e1e24aa06ec65f07aa0c342a38c4101ba289a054c42701b6012c054810b07aa013423e811a8217036c057804b0056298419288f503ee11f45ef40a9815202ba06dc0af03ae00ac08540af8056012c00180af0eba0c3454640a98056012c01e80e103ae074c05480db008e0454085c0e7051a298404040db884e041c06d804b007a00ac07082350226237c07182690d862af206dc04b007a00ac070892d04d202bc19281d307aa0a3402686c301b6046a083c04b007a00ac070810b015e0c941ea828d009a041c08d410b8056012c001803d01c21d7418680e7052607dc5ef8107888615ac30680dd013b197c339404b8096042a01ec02b126e0be4530402b81c200f408681d71252049c09a810f03a600ac04e8107122d049e0758af100ed041e07086530dea2d3c37b86f10d8e244c07189150ad61edc54c80cb1205027601e810d03ae043c494802b02e6027408380e70eba08242b180e301c2194c0e986d7024e233437b41278f56032c0cd890c813b2d3c1e9811a80570384329803d021a075c08786d702de05d407381070eba08242b188d1021a075c0ba80e7010200f408781070522038c06b816f03a60724070809d019600aa04ec427026a0cc41d483a7073a1dfc40c8389168a02741f887af089e1792015c03d021a075c0878175020e039c3ae82090ac6020407180e102de109c09a81d3033623643ee802b07120fc422781268337194c36b89f082eb05bc0708653007a04340eb810f1252074c36b811b17e2))) (q (ReplayFast.packedGroup 6 0x106c150876f109e252459281da80530be4026402381ea006401c888905f2199c63b8b4f005209e407a80190072222433382f918ee2d3c01486b3110e032c408801f10ea005c15e8b5f10de0f841508885109e09a401183ea8197007c43a803911120be406180ca819f199c4bb88ea8197000c427858117c61b5c37586e7110a221c16a80868187195453d887c813f0114427403980721b84328801f01d900e63708651003e21d400b8109109d007e06788110006213c00f887d013e00e407a8019018622243338977169e31dc475802911021acc2bd80ca8187033c4088003109e007c43e8655013e00e407a801901ce1b84001884f01ea038c06140e78dc2195414b848501ab15c433940cf802e007c43e83fd013e00e407a801901aa0a4c0cc8b4f1112033c3708177093e114458440d5803e21f404f803901ea00640b581e718060fac02280a50ace1acc065c661110d00a601480a50f15007e04f80f5003219b41328c770f1600a400f80d50196204206ac4730b31032e150809f0cda099407a8c030031027e01c80f500320bd417b809f019601c440882a1109e300c05781af021a1c1a038c92900e1032e17c88890dc21944176886f05c203d443e8b070f9a254c083867301aa0674408884f010e15fc442409f80720be444486e10ca203d400c8311013e03540ce8811109e26a4061cb410185027e18a82f9111200e4370865105ee0bd407a807102de066c33940718e8e2a9201cc0f500e2204404f82f9111200e437f80e7110900e604f82f911120f541f882f5072a00e42378071102203d401685110902032c54a8885058a05aa086c2f911120f5417a80f5152a078c1358884818723ac440409f807219b41328071102203d400c82a1180500e603888110072027c06a82b70ee6005c43e83fd01ea00645af810d05aa0af43b6888710de1f04252867d17062c6c35086d70dca22242d988850cce2d3c5a983ef18ee035c3378b43099215dc06189a503c5027e43e809f01ab06740b5409f80a2221404f86e50dbe221c4838888813f195407a814b0ce500e643e8071102203d400c81a7002e25144de8113013e02c40148c09092200e4028888501aa0c8c37e8887168e2d544c5888118161f9206ac01710fa02c4604849101ea00640148811081a064c0c581831066035458688f5168e252c44380090dfa294a01cc0f5002e103417c82f505da056c4448395086a213c057841d0071044e4a2810d802e2d7c16a8b47110d041e00b82ed10de2d7c16a815b11e6221a04fc071013d039e54a80cb815e05aa028c6ff06460144190409f9022027c443821f02d5027e4a2887d1022005c5a38b69106501c607a800308f60d2c0c8884f10fa1954073809b00e21bfc0654071832211ec1a58323064e0be417b83d5013e01c42a8851081371b5c19182f905ea0bdc04d888881cf11ec1a5887d0caa064407a8019020e039c02782750239039e36b80f500320f5419282d504ea221c08b86e501ce089444241078006213c07a801904ea0474339804f0ae200ba07ac0170886118422c810c8033005c00c82e105f20bb41ea888910de19443418277061a0c445af870f02b6221c47986730f761f2435e85e701ea22145bf857f109d03d62b1862907e6026443a82090b02213a076c1a510e9032e59f888481371b5c36f86e1110a0e541128326810b026c190407b82c20202028c1830449010e5ab831d0bc6090c1e7401984ee1c3c4438017056e2d7c15e84a510de19f400c881114f621f41fe80430db21b943738889110a013621689f90449010e3878887002e061456d401980320fac0b540198e1e221c3718885003209a40b540198e1e221c00b86e3110a0064444816b00470a0401081788033194c3878887057a21bc00b8b5f0db20a843398b83109e158c2b783fd041221d443e805100ed005e43d8113109e04640ba8019052a19b4089884f090a15c43278b5311120a4c00b887b0046010c07181948087069c47588810086263463f831e80870adc16a8887177a2a2c442842d18da032a011c1a702ea006414a866d10fa12145a988890526005c43d8455089e20442168709131a038c4428887056e23ac5de8880803305d443d80190086110c0d6819904ea013443e8455089e008c408404d880219b4132826e8087044c427887b0232044c427804310ea160400c8199032a09d416a888702ea21ec53d804d10f9010e00c82d5110e044c427817510f6010c40880cd14f611e413d80ed10fa0664026c6551516008e01180e1003e038c3c54043822605aa00cc87b04f209dc0cc8106802f044c427887b023205d400b8885044a096c089884f009a039c0ca4017849e044c42781750c1a15fc03d81d3110206b40d3894b01ea09e415b82d5057a221c43786e50b6e19f45b7869d128612143e387c10f860a5463b872f0f1e1e640e4878b154205440f780170762021400c8377008503d60ba887b019a09d40838c77033219b407a829283a7044c427887b03a621d41a681f311d604620f9c4050182108423c819483a7044c427857f02ea21ec0d688eb018225e416a88870542204453d80e310fa038432a8453151506b6089884f10f6046613d80cd0329044e08c887b02260b5444381750db21b943738889110a26940bcc3070195046643d817507d6194c0018811034a) (q (ReplayFast.packedGroup 6 0x20406180f1819a2722053c23b0649018e40884550dc5015623a80a70f3a180c32186450b62085c4db400588ea0154031839f0806136425489b5000a142c368848f01a2060c3ad812f057a0c82031c4750e3e231425983e7014e10941e5807501a2034c031405581e21c7c25983e700a9019e43e80ff110e1b942278acf10fa113c02280ff110e005c436865718aa0d3422b86aa808b03fc443860d002e1774294810b184e17841dd8055021a115c2c381c7038a01144758067028a10141bf410d90fa113c3714055869a11d41fc80a7084a04d403a80cd01a60e2446780548217183407f85dd110e005c43687b50ad6042c23a88cf0099042e330887c81ff0b541258a550d0a1704257871f0b4603fc084c6650802193207fc2d514aa092c257868501fe220462886eb150a21f2053c3950a16144427080a6820f156c08540f588b2007a078c475058103b609e801e81cf03341b140db80a6036a067c5750ad60fe444040258316033c43d847501a212dc212841f069209f41638024819f062c00b886d003e118440880c5019700d402640c78dfa1ad204ec0c716d1026e00b886d0057030c00cc08d002e21b432b802b110a15f400c80798736221a00cc079110200640668a57084603fc325840511d6150a00cc079110208f443e801710da0d4c16a8019162e026c00986f11111026e23b80cd162501e604d802b110a08f443e801710da195c36f88b0805708f443e802b013a01e4440409d802e21b41c9883b0df2004c4444079819a00ac11e887d06de005c436852900f2004c04dc24b111101e630684770df225bc0788078805700ac4408579110e08f443e866106de005c04d886c8057221c1b7823d06d221f4066809d11121634065847712ce00aa065c56f0cc1027600b886d0026026e23b8b0100990236233881108a621f4221836f0802005c43680cd053a213c49d82d7005723ac13d4027896612a438f402388ba007e00b886d009a005c43686570046220401589ef0056008c440801710da22144d2802710662d7c00f8bd30185007e419801f0162005c43686570dfe1bd4444801310fa068443a8af30185009e00f80b1004e0af413c4027803e02d4408802b0046005c436865710de23cc33987bb14d2009a015c0231102007c058801710da1b5c37386d90dca222444289a5019e08cc43782710cfa023405a8811032200ac01a809a811b20cc5af872480572224440801f0162005c4368191059a10b401a8b5f070a21d45b084a507ea2ccc5b384710b6621f431583fd0512148a011caab003f005c4368657003e027c01586e7093a1a543b98673053e158c4088027037a036401187c10eda106c19c85410a4205f43c540278ac6079c206801710da195c44085750af2159c44289a510ea014c5ce830f180624a405d89ab022a020406b80e507e6261c43e802715360232015c09f002e21b432b802b110a1b9406582b70ce61e3404e40cf856e1bdc119806510de0e1415c8b951065022e30a808b0c25032e01588850dca027c00f801710da195c06584a50d461f04339860b159e0a7c3b685630aea21d44088c0908362204029847b039e21f419c81c7071a155430d40cb813e00ac44280cb002e21b441986250185032e00b886d0cae200c022402b8056222433b86d9013e007c00b886d0cae21c413486ff01960c9419382e1056e0af45af8a3714f204ec43784a50f761f043e682710cba084c4a786730e7a1db42f383fd0ac628d40ac841b0c5216741a283ef0ef621d419d81f48197005c065886c8057005c436802b01970644061c29f102100ae04f8269005621f41fe86f3003e0c9419382f3056e2d7c4ab886e80571bcc26e809f002e21b41348577072a0a7c1928811070a11c41fa802a813f005c026886c803f005c436801f009b0a74427402394be189443788f31065007e00f85b711021b942d98acf0045007e01488110b66005c4368885003e16d4440829d109e16445158c59007303643c5401f80721b644428029102216cc00b886d0cae21c414e884f134a013437f819102aa172c193887510de0adc5af8a7911e61f04339876d0af2007c10c404d802e21b401c86d90052204432b8871009a005c436849d053a19dc36c876d0f821a7c15b810e813715e443a4039910a00a4408801710da222401c86e701361db43e0829d109e269437a82cd0b960adc4f3886e813700e4373801710da195c438804d840a007c5e582190a5a19ca01cc889110a1bcc01488110b66005c436829d109e2694119819102aa0c94437838504e219f41fa894d0c5600ac4408b610a4611c43d6887c8053005c14f886c804701140df401f89460ed200cc0090d61005e011815b003e21d407a8019002e16042bc809e802f00a44448651003e21d45f08016804700a44448651003e21d400b80391022000c427858117c200e44088023032200a444486d90186026a01cc029111200e402686d901870b54443404d803e03d400c801716be0af416a886f110e2c541508b61037a213a01cc02911121944011801f10ea005c02888850afa0782014c0230dee199c17c80f500320a545a7808505aa221c01c88110186033c01488811006221201cc2f9169e008c37b8667052a02145af801705aa221c25280f5003202d401c804502d500e600f887501ea00640d38017067e) (ReplayFast.packedGroup 6 0x1fc208ac407000902f60c886f70179044e0c880bc80cf247c033810d95ba24aa085c19102130e44002410785a2001207fc32d000903e614e880e81ef294c2e084c080cb1bdc03240f1800a03c44fb880e81eb176c16c86fb04c62b445df40f192ca03e406580f110561bac07b8ac1159e032c07a857d01c2206a07ac6eb01e903e606580f110561bac07b8ac10182234c33940f181ee03fc41380f1142603e4483882e81f3203c0658ac1018203e2078c0ff104e1bec06580c104d20b544838321105e0f5437080f10342206a07fc6fb0b92002450986ae81ef001416c80f681f31b845a040f78d662bec62d40f5818219ca078c6fb04d61c12076ca770009002e161800a80cb089c03240e9800a00fc0c1819307b20f5419040cb8dfa032c37e82d517a2294a070c0af07d5032e25c80cb14e2036a06ec5c70009036e57b8004819712ac06540cf977e0012065c4b9135d0306328882f05f20302061c9f70009030600286551046193c13286530ca220bc0ee87bf05a2070413b40bd8abe001205cc1c508ae29ca053c1c10009027e2ed8004813b2804002409b95fe001204bc5d10009024e0f5872b02f50236238840105ad01e60e1800480cf0b54031c9a917d630b44fa405580aa12e448c4055969a12f451c404d84e20b8c51a404587b60012021c49d0d3500d62708148805b098c002402b857e0012000c1e503560002014c41900090096493800480470b64002401d853e0074406401184ba0012005c68b0022002c00240118c661bec001868b120e024c3f0836b0dae087c5ab85270ce62b0449a840112e9002e0ab825d037202e41e389a305da299c0058215157e0c7c0af80110261007e105813e802f175c002400b80860bb453e4005801621d400282b7002e21b414f829d1022213c00f8887004621ec00cc0cd03ce31cc13f400b808a0064443800b01d9007e00282b70055002e005847300c5002e005803510f6006444380f5003e11844088191000a0adc00b886d004a20cc15c886f13ae0c8c11182670099009607a8005056e0092005c005056e00a401688890cca1bc444380f510f6100402a8833057221bc0a7800b0d22042c08485af03462474096809680ab00a401688890de2221c07a806710f500b6014802d110a1bec02a888680cf0274031405581ea011643d8035800a0adc0b9402d813e1adc014860d09da001415b801710da079c14f8811005726a4601870e8053005c43686fd0dee1bfc4438889110a00a40158495009900ae00b886d053a213c2c98881109e001415b801710da0a7c012881110660644029811b01ca03a40738c030eba21ec10084a5179100a600b886d053a213c14f88110322014c01a80dd017603a4601875d0411009e0ec8a88800b001443d8019110e008c00f80f510ea110c2308449102221f40c8802711121bdc0cb84dd005a0e14082832504821b42013c00510f6006444380f5003e11844088191089221f4221802310ea005c4368027110a1bfc1f785110a1e135c162804c804f001443d8019110e03d400f846110220644224887d004621d400b886d053a213c029803501ba02ec06480e918061e2c3ae820101b607240ea80bd1101006600b886d053e0b5400b886d102226a4387829d180500160028875003200a4443802b0dd6009a01cc65717c500ae16a802b095e026a015c8850df62bf435786b50d0e04e2014c019000a21d4046801710da195c01580291022033454583e90ac61604440884f05ca26944b180388057001443a80190dce009e00b886d0cae2dda00cc00510ea023400b886d0cae0064442857d004e01e416a86fd096a1a1c3584019800a21d4013800510ea005c436802b00320fd40028875008a221c27d805511120e145d64055800a21d4046801710da195c36c8673053a158c2bc884f0732220200cc005002e21b400c80c2804f009c04d4045896a026a00cc6ff10ea005c066801908ee064407084b30952143c38f816d044a011421082d704f616f429d862a808b101420080f8800b005c4368005005220440668044800b0154002888500ce21f40b98401002e21b45af82d5057a221c43786e714de1f043c7829f1022033427b827b0842069c19c834d060a2764440406780aa0014442801710da195c009844f1112019c4438a8b053e0a74408884f119e039c39388811252159c0ec406785aa049a02ac01700aa21b2002c01710da00140614063802e030c4364005802e21b40668005008b06440654005802e21b4002888908f2263415e886f05c61c244438677013a20cc06686df002625f443e87bb09ee1f2458183b7020d001600b886d000a00a4408898d0636039c0264005802e21b4002838505f6015400b886d0186033402782f0800b0014347868d0e3e005c436804500ab11e40614045802e21b41ba80cd0185001607f88870dca005c4368657000a1994200846b06b2220c08486cf0b52138c4628421019a20445d084651599001607f888710fa01140338475000a1ed40538603072a015432286cf09c20204078806280ab019c0228005014e180c1ca85a90b5a015425b87b50756033c23a80ff110e005c32686c9005a020408680cd018203dc0b88133057a05a2086c6e517860d3444085b71849042e1a780d30841029e0228067000a015423a801710da1b4427084ff014e)))) (q (q (ReplayFast.packedGroup 6 0x47c423404980922034230800910962ffc01040498b66002442580210db2194c01888470ace0544016804901761ec405680af01ee24a460281088093054413f80ad13521ec2018cbeb13522ea43d8402180422034426804908b2002442586e716be053c56780308043213402484590012212c3738653053e008406a883080931bdc011883505f22d4c5a781070109008e05e80488013008c00486fb0de21bf4424884d08b22a52011c8470ace194c01186d7180a1bf2011c0230051011614f88348047008c14e883480470a844068023008a24a417a80bf0641026e0b3816b012e008c35786870d12026c07a80f10c3a086c09141678542025c01186af0d0e1a2407a816682d7025c01186af0d0e1a2404d84bf0e1203c4150816781862c9a0b1c3c11011051e007886680f3159c2ba81470029005e00b816308e61edc32a807904f5058e199833502ce01e432a86570f6e2a043dc407980f21ebc60181630fe21b9c19a8331002e2e1c3ee816988b22d020b3c01704f5058e3598017873a0ea419883a706660cd406687dd08b2005c3db847315021ee40b187af02ce05a43f8829d164e04fc56a83fb0cd105a632b8a9882cf15ec2b38669164d058e198833700f215042c9829d0f51005e198833702c61ebc03c85410a86158c00b86610fe1058e06687dd018a195422c839d074e13041d4803d168a04fc3d4857b1682198436b809b0fe1058603c813d10c5034e0168320814f034c053827c8267033462d40db8d0e036a002c133000903d607a8004815302a4002415f95a200120adc343000905661e88004828f051c002415782c600120aac9c50009054655b8004807f00fc002414f904a00120a5cbd50009052657d8004828b0b2c002413f93fa001209dc9310009048e5b58004823f14240024113887e0012088c93f000904361ec8004820b0f5c0024101934e001207bc20f0009038e114800481bf088400240bf84a60012059c955000902be1188004815b06cc002407d84c2001200ac909001e219c03e882b014a00c400a844308ba112446f891306960a7444e4015806200544154063815e001200ac92b002a1b5c0898adc802b24ac0078867053a227400a876d0f8202b4031861d057a212447988b2802b003c433829d113a02cc00a80ad923e2d04328865505922a0c489401598b2187405680148167064400788670176038c02c8b4f022e272c23d885b0ce500c6495882b001e219c3738459093a02cc03182b705a60af442488b314de1f043b6829d113a316400a80e3169e24b432880310ce6244c2b8885b0cda102200acc2d04f6005405885210836105419c8631144e1502057c2d1015d02ce22c882b001e219c3e5891f0dce198414e8b41122622743288a83125902be4d48ab715f60052052c07d0bda20aa03ec00f0542219a007c00f00cf2dec002406592520c5c0134061979e0012007c00f020e04ea020c11113b5003e020889300c2003c020865712122b5401280bb01922fe400a81d507020f0c47e88df000a117416880650291018600788b30082195c48480bf1092018449586e711e61f0414f882b12121b9c22c86730eda019c058802480cf158c05f88490f66267c48983390cd223f40de839680c32b54449400f9166010413886570502242405f8849014a24b434182e300ce1164370800f12260a7c4158ad512560ae41de897d0ce6237c3dd856306d6014c23987390e7a1f240de878d04120a9c547822b0eba0c5c08f84c902e213b4030406780fa019c4598041014a24b4171868304e2195c48480bf10921b5c37e892b057223cc3dd87390e7a1f2402682a702b208dc32e86bf053e16740918125068a1df43bd87210e62037c5fd81cb041901f6020889300ce244c052807d015e158c1b5856f037a237c5fb830d020902be23888b3008209c432b8909017e212416a892b021a0524479845d0f76237c39c805304560412033c8b30082029449686830cae242422483fd053e20ac0a2806715aa0522033c0bf10920dac2b38b8f037a019c495827b094a27ea052c0410cae242445980bf1092029422c80af12561b9c5458a6f053e158c1b587c1105606f406c876d189609ec00a80b10a4230c44cf40af8d6e02cc3788b8f05aa29544fb85df01ed029608380648083029432980a512122274080813f015e0be4020892b153200d637b8034815f000c4158461125a052416a85f1043d029605f88b312122274001882b0202247c0ed83eb02ce2d4c05788df067e052c3f680a50d65052e23080bf109224ac0868b14820324240808b8f1255040644e814b1166051405f8849000620ac05a84610cfa1b9c5c189e10c6206f40808913153200841de80770ac6310446f414b916602fc4248003105611840a5814f12562e0c31883fd0ce6244c2b18077037a0404620856f11bd053e37e800882971b5c01a810d00130024002403585f20c1c01a85aa829304343394145817e212415c800513ee24aa09fc8fd06d6038209ec1b7000904ee4dd897918c204ea03ec07d027902fe169825113762fe405f89b080bb0174002413d9376294209dcbf904fd04e6072811680130024510413584220012099c0bb124d03ce100820300a603ca098c22f000904be33f8b62825b0334200842103220bbc13d80e5036a2772093c00505a22adc12381199352) (q (ReplayFast.packedGroup 6 0x26f45dd869b05ce0d0433d867d003500ae00182ed00560444055839480ab0c9c19180ff0219004e0098135104d004e009892105aa26a404d809d0f5d01061128a4080270154009891f026a209c0488c2911ba010448280cd00ca113c487803311360a74012886280cb01044828135104e024402a8013123e30a446e86e50ce62b3c2b187cb10c6025c03280e6808304d4413809100aa004c48f86e508b219cc3e5804080ab004c48f86e5026a209c0488155019a2414305805511ba226c07080af155a19ca02ac135104e0a74020c863020e025a009c135104e042c009804110c6015445782ed00fd01560b6804110c6004c17080d30db219dc09a882714de048c02a416d826a00dc4134161818a09e2091c7bb0f92287c487803300fd0156020886301a61b6409a8827012223744738be2808304d441380910136001409f87af11ba0f8c2318c571515004e0838135104e00b421680d3063e0634020889b000629ec009890e808304d4413802d063e010414e88628083026c4948005004a04f409f80410f5d004e09a88270026198444d8055005d034e09a882701a2048c07b810701a5048e0c6812281c30dac3e588fd01c2218a09ac13b0542058205fc0f7063d021606a80bf010904160c98b92817b02f4082813482d7195c001889e82cf031413f40b9817219cc14e86d70dbe227c0b2c0bf01aa041c04241578ca2195406a8a7b122904d609a82b081b31bac1bc40b98ad615fc43480b9105a055c06c40b98afa23842bf88690aea24842b581cf03aa02e206cc5751242158c2bf8869037a004410140b981b202e43f8415783b6055a013c027125102ae0eb80ab05fd058e4dd8c6282bf17d422e881a82bb00845af832681ef03fc07b808082b716541f786ff1321055e14f889e82a70e54084414f829e0a844288089820e02220a8cb27054226ba0a7c29d008d00a62f587bb0f8625443e48799039a2c7c0148b02826f04dc2604007897a001a0a1c4bb000d04e62568006826305fc003405d80ba001a096c189000d04a60c38006818b031400341258252001a08ac6b709d9008e37b8022820b0c0c01140ff85fa008a07bc2fb004503d6179802281ab0be401140d18dea008a067c6f1004502fe3338022817b1a4401140bb8d0a008a02bc48500ad01ae33b806a814b194463a408d827a0232026c04d014902e60e380b8815f11ec1a540a9874a055a04cc4ab0131028e2ad84088137041c0a8400f801e22da042c295010a0a5a04cc6fd0d12294a04bc151000a26ec3d740918ca2195432b8023121e2a0c44d408d820e0044098404f88f6013a045c153000d013e027818f0239022637f843902ca014200bc14912f2005a043caa3000d007637d801c80ff0a7444d407b8202004453a813080df17d41508060806b0a94153820d024a00d2034c46106ad015e14a829703be01ea02ac5670ae2218a026c6f90039011e14f880e808b0344003403b90ae118c42b845308ce217c407812d011900ce3368032806f1874003403583fa1cca019c347049100c6008867880530574045400988e6156c00440238046058c4174023820e0452010c18b000d007607f809a80170ae449e4007800e210c5af815a800f001c40682a10051001e0108835000e194432a884d15062112003c007004220d400188310afe007422c800b0736212a010c01d0016212c0038657053e21044068847020e00c200ec01d109a008401188348043007442680070c1a008440682a1006a20c2010c01d017a213200ec00b1096001c37286510c1620f40578835118e211c2ba8c750ce62034221844906962112004c49500a601bc20488ca800f002442480691062148c005884b04d2001c42682990dea050c314805505f20e1441a809907ea0fcc32b8a99107a15e40108208800f01a44188849001200ec41a8007108a0114406801d032211c41f180330f6202ec09c40338192011c08e401d80d220c4022880d007620d4003884500120074328800b10962124134852307c600cc044878d108e2a642bc883d00a62e7420484730376232a019c849001201a441883e308b2002c425849d008a203401d8835000e194433b86d90fb609c4171805713ce1eec3e287390e7a1f243c4804d054e00dc32e8b1d046e167405184d517f61e7c396803280af0adc0a880050f610116022803b80d220c442482690012148c00181db0e0a307441e803b0406015c03f80a90ca2002c42586d903420082034c8490016212c00482a1053a203441a802f04da063457c884d0db219440838031010e211c0b486fe80ab1b343da868f147101260c88104803b15742ad884d000e2112005c00b106a0a7400e400b8092002c41882a1101a0bb40ff400b8016012634b80690092212437d80cf01b600b404b815f065e1aba024c05500920cbc04f80908093015437e86970d62012435740558052015422c884d0dbe194459f4055881a1a1437889830d62170402a84c109022dc441a80af853a00a202ac697009312ac06e8054804306f44234009815e0124004884b004219dc36c865316be00c44238567153206440848849139e110c224845d108a20f41a58835053a20c40888011027a03cc17081c9178a10441b840af901a1184004884b00421b6432988c70c7a211a024c1070012212c02488490b6e02ba024c049015f) (ReplayFast.packedGroup 6 0xf1c05940338226064c02b402985da0c5421a40238022001401c4011820e001401f84a5008200a440780330022002436c8677020e194400985750b6e01fc34d8bd710461eec22187c900460b8418f819300ce205417180771025008e33b8b03092a008a014c041007e041c0028013012e051c014814e808300fc00486d9000a194400980411886206a020c03f00121b643288013053e025c0a380891886223a01fc0050012004c032829f014a051c0268089113d00ce0a3802980a2054c126815a803f041c04c80c701860202007c013014a0022002c0090ca2004c01e81910216041c04d8015001e1b7c00280290cee129403f85b70ce61a6c14e845d0f761f1c3e087c90e221db43c780b7065206a40198041007e1fe444b8049005e22b403a807300fa013c1f882b9063e02c402a82e10b72016c097801e80830024009837103d2302a01fc0af0136041c05181490f7100ce0048013111e236c075805906a21dac5774029800a002401e810b002a1b7c007809b020e19440098be1005200cc04d810703221bf404e803f13520a743dc4033853a227c01988c9122900a6470809d01410016004803d0216005436f800f0322194400980310cee129403f85b70ce61a6c22e87bb0f92001402087df10be010c28a8029015e2142021c09b020e028c0a487a88083041c0048011027a044459780ec800b026c0838857000a26ec3bf4031812a026c0838191013a00c4079403d80c20a840838155029204ca01dc2a112c900e6150806480631bf4018402d828e00b442e8009003a1944009813f07d22362016c009003a009632880250072203c0238851005a2a64004803b01fa217a01dc0130012194437081a110ae041c22c8367008200ec01e4041980604ea01ec0ef18360b84606403b801219dc00987cd0fa625144a98789008614b45e580b1020609fc5e3806d180500e6083810e805b002432880130ace2a62013c5e700d500760a38025003a21a2012c1070289008e33b8ab10d7a13242f387fa8033129c19e8c7b0d41005e37f826902b9003641088a110ba2364330829d120600cc44a400980120a840048107011a008c009800d029a005c0a3809708ca1b9c42e829f112a039c32989ee802f03440b2807b03610036011808d001211943738107002600b400781470b6e0034232829f159e067c03080e710b9003624e80268013004c04680230dce0114004800d002e2d0400681071582029c4bc81490f7d00362bd84a10dce041c00680630b6e009401389ef053a195400c40278dce301431686310d361f043b6878f082a308c54f4025820e1164227829d0033263448180c91129003606880408013023401186e7002600e40078147001200344f780178cae0242006c6e7020e003402e865713dd0036373800d180a00f43298657002204f400180ed111d002608380230012203c5608025137604ca004c02308b2110c01c8045011a1b9c083809b010a29bc3dd87390012006400b803a8013041c01184590136017432b8281089e110c007808d0dce017c013885d00a60024008813d000a0404065831f0fba07444944085820e263404788ab017a24a202ec98d01c100e608380d100f600e2022c023011a1b9c00980450af602142db80a900ba15ec373829d033e030460280871041017608380c5015604a40d382ad00ba022c248869b0f222a7a02ec05d01c602fa054c023006e021c5604085808a018c068829d0109018e031882a808b008c04686e7002600b40078147008a30143298657033e0304073803c808b02a44078821008a0092054c107016a02ac639885c805b2d7c068802d01ad023e42e88ab01ea0442046c08d054202ec009808d0af6008c41681271216116404786d7053a227c0ab8672812b026c08381490231023e41681271216116408381650082227c49586570171023605d8107004621a4012816312160334416807b01a224ac14f889f01b2039a03dc13d0022041c0a5832701ea03dc054808f012a02342d3807a819b008c05d8107004a058c485845902d6034c00881070296035419340bb81ba0a8406e80bb019e041c2e08a5302ca008c06680db026e0a7404e8813013626a41d340db81ba02ec0678a5301b6059414e845a81bb033c0b280dd053e030c42840dd813a03c408380dd013603ce4d487a881db12545fb40dd819e00c407680d5831a03da069c6d701a2003c33940cd819e2d7c06b807d01a60432042cb5f010a04aa01ec6e7180a00f432b885f10a2032606a8a7a807301044074027912a00e446c40098012009c481847300a6125406e811c8013033406480091205009e24a83631252095c01340e781aa0faa070c85d0006225206ecbdd0eba009a069c0f70262034a06bc321064e04b407b404180820c840c08322808303fc02080f681a7033c59a83228197000c44a82e101ea0c5418988ab023603cc13880d703920a2a050c9a90efd027e4f78012812303044094081813e024202ac0810e8e0282007c0130aea003a011c0cb00aa008c07b81070209032e02a80230295015602a80cb004605940d840cb85420156065802300aa059440940cb81f2015608380230322015205ac13d01572d7c0b340978dca15d42db84a5016a1184339862d0c62251c34d409181ba2c9a03fc4490caa0e6a032c0cb1059006e4a986a312a6))) (q (q (ReplayFast.packedGroup 4 0x1f340af8ae70cda0d443318113040e0d9c14682e1004e0ffa003cb5f02c20192002c001004200140848146800b002400286d9000200845af8651002615d400380b5018a059c6018be110ae11ec08b80e500fe217a003c00116be003c0a2880e800b0004002803d0012004c018806510d2005c0528014800b001c00f4001802600442bd803d000a22f43fa80090ca2017c08386d70dfa1bfc4858909099e19dc150829d104222540c8804911560ae400587bb0f8e1f0439e89510f921c443c78b2b035200a4017808300ea01cc03e831f05c22ac4015800100322364038804f07e2240c058805509a6016c0498140803300641ef81ed12850006015800900fa0c7c170812f1562020c59582b90cee004c011803509a209cc00089ac80570ae42538499004500a600480130bd6302c0f4854e80470024595808300fa0c7c170812f0bd207c40908735041a012a008c005007a2174083801111f22082008c03d000a0044485805f0dfe133c48480090db219dc42e865100260a7c44a802b1156002c40187bb00de0efc0344011807a001437e805e800b00f4002801100460054044803a8047008c25280090db219dc34b8013002215ec08380050ca200f42db869b17ae00ec3dd844302be2b9c074835100660bd4176831300520edc55d83a1078a) (ReplayFast.packedGroup 3 0x1401e8821000e030c1e44007800a00f40008ac11042001c00486510026242c150885d00f22f5a003c0050076041c0a683a2800b00040048013000a19443708459000e2d0400e40078002116400486e10ca2027a002c0050012009400040058002002436e80130ca205a2000c03d000200145af80070542208404d80ab015a2962003c03d000a21740008b5f02890016002800116be008414e819f0016001c176831f021a049415780df0275002e0008036800f00f4002800116be0a740cf80e90dfe005400982a1000e16dc00486770dae00842bd81e70ca210d440b8491028604e427e85030d36006c5eb81510f76)) (q (ReplayFast.packedGroup 1 0x3ec0ac800100120014328801307d20032007c00b000e0014083809b001e027452c400f800a017c0048001022a183414e802c8017001c083898c800f) (ReplayFast.packedGroup 0 0x47c00280070016003c44a80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304844 : (runProg 6 (evenMask 217) (s2304844,get4 s2304844 0) p2304844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h28 h58 h60 h89 h90 h96 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2304844 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1017 u92 92),(R u121 Z2093 121),Z2843⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4011 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1341,(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨⟨(R u28 Z554 28),Z4131,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1592,Z2470,(R Z3311 u124 124)⟩,⟨(R u96 Z790 96),Z1848,(R u60 Z2667 60),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1103,(R Z2167 u122 122),Z2906⟩,⟨⟨Z386,Z4049,Z386,Z386⟩,(R u60 (R u28 Z1414 28) 60),Z2345,(R Z3183 u58 58)⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,(R u96 (R Z1654 u92 92) 96),(R u121 Z2523 121),Z3425⟩,⟨(R u65 Z853 65),(R u101 Z1892 101),(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,(R u71 Z1165 71),Z2222,(R u121 Z2935 121)⟩,⟨⟨(R u90 Z476 90),Z4087,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u96 Z1529 96),Z2377,Z3235⟩,⟨Z678,Z1729,(R Z2591 u122 122),Z3604⟩,⟨(R u90 Z907 90),(R u101 Z1937 101),Z2783,Z3876⟩⟩,⟨⟨⟨Z290,Z3992,Z290,Z290⟩,(R u96 Z1222 96),(R u60 Z2239 60),(R u57 Z3014 57)⟩,⟨⟨Z520,Z4112,Z520,Z520⟩,Z1553,Z2418,(R u60 Z3270 60)⟩,⟨(R u71 Z736 71),Z1765,Z2646,Z3668⟩,⟨Z964,Z2028,Z2803,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3937,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1022 u92 92),(R u121 Z2106 121),Z2856⟩,⟨⟨(R u7 Z343 7),(R Z4016 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1349 28),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨⟨Z576,Z4136,Z576,Z576⟩,Z1598,Z2483,Z3322⟩,⟨(R u96 Z798 96),Z1866,Z2679,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1114,Z2191,Z2910⟩,⟨⟨(R u65 Z422 65),Z4055,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1471,Z2356,Z3193⟩,⟨⟨Z628,Z4161,Z628,Z628⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3470⟩,⟨Z868,(R u101 Z1899 101),(R u101 Z2738 101),Z3829⟩⟩,⟨⟨⟨Z182,Z3976,Z182,Z182⟩,(R u71 Z1172 71),(R u60 Z2226 60),(R u121 Z2940 121)⟩,⟨⟨(R u90 Z480 90),Z4092,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u90 Z1533 90),Z2382,Z3254⟩,⟨Z695,Z1749,Z2597,Z3633⟩,⟨Z917,(R u101 Z1941 101),Z2790,Z3880⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3997,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1226 96),Z2250,(R u121 Z3039 121)⟩,⟨⟨Z526,Z4116,Z526,Z526⟩,Z1571,Z2432,Z3278⟩,⟨(R u71 Z745 71),Z1813,Z2650,Z3707⟩,⟨(R u28 Z972 28),Z2049,Z2808,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3941 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,Z2128,Z2871⟩,⟨⟨(R u71 Z363 71),Z4039,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1387,Z2329,(R u121 Z3144 121)⟩,⟨⟨Z583,Z4142,Z583,Z583⟩,(R u96 Z1636 96),Z2487,Z3339⟩,⟨(R u96 Z803 96),Z1870,Z2686,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3960,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,Z2196,(R u57 Z2921 57)⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,(R Z1495 u89 89),Z2362,(R Z3207 u122 122)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3519⟩,⟨Z894,(R u37 Z1906 37),Z2748,Z3840⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,(R (R Z1203 u22 22) u32 32),Z2230,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u90 Z485 90),Z4101,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u96 (R u90 Z1537 90) 96),Z2398,Z3261⟩,⟨Z703,Z1754,Z2618,Z3645⟩,⟨Z944,(R u37 (R u7 Z1973 7) 37),Z2794,Z3884⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4003 u22 22),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),Z2256,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z538,Z4121,Z538,Z538⟩,(R u96 Z1582 96),Z2456,(R u96 Z3294 96)⟩,⟨Z754,Z1819,(R u60 Z2656 60),Z3716⟩,⟨Z997,Z2055,Z2817,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1070 u69 69),(R Z2142 u58 58),Z2885⟩,⟨⟨(R u71 Z367 71),Z4043,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1391 u89 89) u92 92),Z2339,Z3172⟩,⟨⟨(R Z596 u92 92),Z4151,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u96 Z1647 96),(R u57 Z2497 57),Z3384⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),(R Z2699 u124 124),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1149 7),Z2218,(R u57 Z2926 57)⟩,⟨⟨Z467,Z4083,Z467,Z467⟩,Z1510,Z2369,Z3226⟩,⟨Z664,Z1712,Z2570,Z3572⟩,⟨Z903,(R u101 Z1933 101),Z2765,Z3868⟩⟩,⟨⟨⟨Z190,Z3988,Z190,Z190⟩,Z1215,(R u60 Z2235 60),(R u57 Z3010 57)⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,(R u96 Z1541 96),Z2411,(R u60 Z3265 60)⟩,⟨(R u7 Z720 7),Z1760,Z2642,Z3658⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),Z2798,Z3896⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4007 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2264,(R u57 Z3110 57)⟩,⟨⟨Z545,Z4125,Z545,Z545⟩,(R u96 Z1586 96),Z2462,Z3304⟩,⟨(R Z779 u32 32),Z1839,(R u60 Z2661 60),Z3722⟩,⟨Z1003,Z2060,Z2834,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1018 u92 92),(R u121 Z2096 121),Z2847⟩,⟨⟨Z334,(R Z4012 u22 22),Z334,Z334⟩,(R u28 Z1342 28),(R u101 Z2307 101),(R u57 Z3118 57)⟩,⟨⟨(R u28 Z558 28),Z4132,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1594,Z2473,Z3318⟩,⟨(R u96 Z794 96),Z1849,Z2674,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1106,(R Z2168 u122 122),Z2907⟩,⟨⟨(R u1 Z398 1),Z4052,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1468,Z2346,(R Z3184 u58 58)⟩,⟨⟨Z605,Z4157,Z605,Z605⟩,(R u96 (R Z1655 u92 92) 96),(R u121 Z2525 121),Z3443⟩,⟨(R u65 Z856 65),(R u101 Z1895 101),(R u101 Z2732 101),Z3824⟩⟩,⟨⟨⟨Z163,Z3971,Z163,Z163⟩,(R u71 Z1167 71),Z2223,(R u121 Z2936 121)⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,(R u96 Z1530 96),Z2378,Z3236⟩,⟨Z683,Z1732,(R Z2592 u122 122),Z3613⟩,⟨(R u90 Z908 90),(R u101 Z1938 101),Z2784,Z3877⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3993,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1223 96),(R u60 Z2240 60),(R u121 Z3036 121)⟩,⟨⟨Z522,Z4113,Z522,Z522⟩,Z1566,Z2420,Z3272⟩,⟨(R u71 Z739 71),Z1773,Z2647,Z3670⟩,⟨Z966,Z2033,Z2804,(R Z3901 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2112,Z2858⟩,⟨⟨(R u7 Z344 7),Z4034,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1367,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨Z577,Z4138,Z577,Z577⟩,Z1605,Z2484,Z3331⟩,⟨(R u96 Z800 96),Z1867,Z2680,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3956,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1115,Z2193,Z2911⟩,⟨⟨(R u65 Z424 65),Z4056,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1473,Z2358,Z3204⟩,⟨⟨Z635,Z4163,Z635,Z635⟩,(R u37 (R u1 Z1672 1) 37),Z2544,Z3472⟩,⟨Z880,(R u101 Z1901 101),(R u101 Z2740 101),Z3830⟩⟩,⟨⟨⟨Z183,Z3978,Z183,Z183⟩,(R u71 Z1174 71),Z2227,(R u121 Z2942 121)⟩,⟨⟨Z481,Z4094,Z481,Z481⟩,Z1534,Z2385,Z3258⟩,⟨Z696,Z1750,Z2600,Z3635⟩,⟨Z932,Z1957,Z2791,Z3881⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3998,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1227,Z2251,(R u121 Z3040 121)⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,Z1572,Z2434,(R u60 Z3281 60)⟩,⟨(R u71 Z748 71),Z1814,(R u60 Z2652 60),Z3708⟩,⟨(R u28 Z975 28),Z2050,Z2811,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,(R Z2138 u58 58),Z2880⟩,⟨⟨(R u71 Z364 71),Z4040,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1388 u89 89) u92 92),Z2330,(R u121 Z3149 121)⟩,⟨⟨Z587,Z4143,Z587,Z587⟩,(R u96 Z1641 96),Z2488,Z3341⟩,⟨(R u96 Z804 96),(R u37 Z1873 37),Z2689,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3961 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,Z2201,(R u57 Z2923 57)⟩,⟨⟨Z447,Z4061,Z447,Z447⟩,(R Z1496 u89 89),Z2366,(R Z3209 u122 122)⟩,⟨(R Z650 u69 69),(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3524⟩,⟨(R u90 Z895 90),(R u37 Z1908 37),Z2753,Z3854⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,(R u96 Z1210 96),(R u60 Z2231 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u90 Z486 90),Z4102,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u96 (R u90 Z1538 90) 96),Z2401,Z3262⟩,⟨Z704,Z1755,Z2619,Z3649⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),Z2795,Z3885⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4004 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1254 57),Z2258,(R (R u60 (R Z3073 u58 58) 60) u188 188)⟩,⟨⟨Z540,Z4122,Z540,Z540⟩,(R u96 Z1583 96),Z2458,Z3298⟩,⟨Z758,Z1824,Z2657,Z3718⟩,⟨Z999,Z2056,Z2824,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1072 u69 69),(R Z2143 u58 58),Z2886⟩,⟨⟨(R u71 Z368 71),Z4044,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1392 u92 92),Z2340,(R Z3179 u58 58)⟩,⟨⟨(R Z597 u92 92),Z4152,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1648 96),(R u57 Z2499 57),Z3385⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),(R u37 Z2703 37),Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1158 71),Z2219,(R u57 Z2927 57)⟩,⟨⟨(R u90 Z469 90),Z4084,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R (R Z1521 u22 22) u26 26) u32 32),Z2370,Z3232⟩,⟨Z668,Z1723,Z2583,Z3579⟩,⟨(R u90 Z904 90),(R u101 Z1934 101),(R Z2776 u22 22),Z3873⟩⟩,⟨⟨⟨Z247,Z3989,Z247,Z247⟩,(R u96 Z1217 96),Z2236,(R u57 Z3011 57)⟩,⟨⟨Z509,Z4106,Z509,Z509⟩,(R u90 Z1543 90),Z2412,Z3266⟩,⟨(R u7 Z722 7),Z1761,Z2643,Z3661⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),Z2799,Z3897⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4008 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2267,(R u57 Z3111 57)⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R u96 Z1588 96),Z2463,(R u96 Z3305 96)⟩,⟨(R Z783 u32 32),Z1843,(R u60 Z2662 60),Z3752⟩,⟨Z1006,Z2064,Z2837,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1020 u92 92),(R u121 Z2100 121),Z2850⟩,⟨⟨(R u7 Z340 7),(R Z4013 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1344 28),(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨Z573,Z4134,Z573,Z573⟩,Z1595,Z2479,Z3319⟩,⟨Z795,Z1858,Z2676,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1109,(R Z2169 u122 122),Z2908⟩,⟨⟨(R u65 Z415 65),Z4053,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1469,Z2348,Z3186⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,(R u96 (R Z1657 u92 92) 96),(R u121 Z2529 121),Z3458⟩,⟨(R Z859 u89 89),(R u101 Z1896 101),(R u101 Z2734 101),Z3826⟩⟩,⟨⟨⟨Z179,Z3972,Z179,Z179⟩,(R u71 Z1169 71),Z2224,(R u121 Z2937 121)⟩,⟨⟨(R u90 Z478 90),Z4090,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1531 90),Z2380,Z3245⟩,⟨Z685,Z1734,(R Z2593 u122 122),Z3620⟩,⟨(R u90 Z910 90),(R u101 Z1939 101),Z2786,Z3878⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3994,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1224,(R u60 Z2242 60),(R u121 Z3037 121)⟩,⟨⟨Z523,Z4114,Z523,Z523⟩,Z1568,Z2427,(R u60 Z3275 60)⟩,⟨(R u71 Z740 71),Z1788,Z2648,Z3689⟩,⟨Z969,Z2034,Z2805,(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1046 u5 5) u22 22),Z2117,Z2859⟩,⟨⟨(R u71 Z361 71),Z4037,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1384,(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,(R u96 Z1634 96),Z2485,Z3333⟩,⟨(R u96 Z801 96),Z1868,Z2683,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1120,Z2194,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z431 65),Z4057,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1487,Z2359,(R Z3205 u122 122)⟩,⟨⟨Z644,Z4164,Z644,Z644⟩,(R u37 (R u1 Z1677 1) 37),Z2553,Z3501⟩,⟨Z891,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3833⟩⟩,⟨⟨⟨Z184,Z3979,Z184,Z184⟩,(R u71 Z1175 71),Z2228,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u90 Z482 90),Z4096,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1535,Z2388,Z3259⟩,⟨Z701,Z1752,Z2615,Z3642⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),Z2792,Z3882⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4000 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u96 Z1228 96),Z2253,(R u121 Z3041 121)⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,(R u96 Z1580 96),Z2435,Z3292⟩,⟨(R u71 Z749 71),Z1817,Z2653,Z3710⟩,⟨(R u28 Z981 28),Z2051,Z2813,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1058,(R Z2140 u58 58),Z2881⟩,⟨⟨(R u71 Z365 71),Z4041,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1389 u89 89) u92 92),Z2335,(R u121 Z3150 121)⟩,⟨⟨(R Z593 u92 92),Z4145,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u96 Z1642 96),(R u57 Z2490 57),Z3352⟩,⟨Z806,(R u37 Z1879 37),Z2692,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3963,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,Z2214,(R u57 Z2924 57)⟩,⟨⟨Z453,Z4063,Z453,Z453⟩,(R Z1498 u89 89),Z2367,(R Z3210 u122 122)⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58),Z3525⟩,⟨(R u90 Z899 90),(R u37 Z1911 37),Z2758,Z3861⟩⟩,⟨⟨⟨Z188,Z3986,Z188,Z188⟩,Z1212,(R u60 Z2233 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z488,Z4103,Z488,Z488⟩,(R u96 (R u90 Z1539 90) 96),Z2404,Z3263⟩,⟨(R u7 Z713 7),Z1758,Z2639,Z3652⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z2796,Z3886⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4005 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 Z1331 90),Z2260,Z3105⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,(R u96 Z1584 96),Z2460,(R u96 Z3299 96)⟩,⟨Z762,Z1833,(R u60 Z2658 60),Z3719⟩,⟨Z1000,Z2057,Z2829,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1073 u69 69),(R Z2164 u122 122),Z2896⟩,⟨⟨(R u71 Z369 71),Z4046,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u60 (R u28 Z1403 28) 60),Z2341,(R Z3180 u58 58)⟩,⟨⟨(R Z598 u92 92),Z4153,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1652 96),(R u121 Z2516 121),Z3386⟩,⟨(R u65 Z847 65),(R u101 Z1890 101),(R u37 Z2716 37),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),Z2220,(R u57 Z2928 57)⟩,⟨⟨Z470,Z4085,Z470,Z470⟩,(R u96 (R u90 Z1527 90) 96),Z2371,Z3233⟩,⟨Z671,Z1724,(R Z2588 u122 122),Z3589⟩,⟨(R u90 Z905 90),(R u101 Z1935 101),Z2780,Z3874⟩⟩,⟨⟨⟨Z287,Z3990,Z287,Z287⟩,(R u96 Z1219 96),(R u60 Z2237 60),(R u57 Z3012 57)⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,(R u90 Z1544 90),Z2414,Z3267⟩,⟨(R u7 Z725 7),Z1762,Z2644,Z3663⟩,⟨Z958,Z2011,Z2801,Z3898⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4009 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z2270 u124 124),(R u57 Z3112 57)⟩,⟨⟨(R u28 Z549 28),Z4129,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u96 Z1589 96),Z2464,(R u96 Z3306 96)⟩,⟨Z785,Z1845,(R u60 Z2664 60),Z3753⟩,⟨Z1008,(R u57 Z2067 57),Z2839,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1021 u92 92),(R u121 Z2102 121),Z2855⟩,⟨⟨(R u7 Z341 7),(R Z4015 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1347 28),(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨Z574,Z4135,Z574,Z574⟩,Z1597,Z2482,Z3321⟩,⟨(R u96 Z796 96),Z1865,Z2677,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1111,Z2170,Z2909⟩,⟨⟨(R u65 Z418 65),Z4054,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1470,Z2349,Z3188⟩,⟨⟨(R Z621 u5 5),Z4160,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 (R Z1658 u92 92) 96),Z2537,Z3469⟩,⟨Z864,(R u101 Z1898 101),(R u101 Z2736 101),Z3827⟩⟩,⟨⟨⟨Z181,Z3974,Z181,Z181⟩,(R u71 Z1171 71),Z2225,(R u121 Z2939 121)⟩,⟨⟨Z479,Z4091,Z479,Z479⟩,(R u90 Z1532 90),Z2381,Z3247⟩,⟨Z689,Z1735,Z2594,Z3632⟩,⟨Z913,(R u101 Z1940 101),Z2788,Z3879⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3995,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1225 96),(R u60 Z2243 60),(R u121 Z3038 121)⟩,⟨⟨Z525,Z4115,Z525,Z525⟩,Z1569,Z2430,(R u60 Z3276 60)⟩,⟨(R u71 Z742 71),Z1799,(R u60 Z2649 60),Z3691⟩,⟨Z970,Z2048,Z2806,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1050,Z2126,Z2860⟩,⟨⟨(R u71 Z362 71),Z4038,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1385,Z2325,(R u121 Z3143 121)⟩,⟨⟨Z581,Z4141,Z581,Z581⟩,(R u96 Z1635 96),Z2486,Z3335⟩,⟨Z802,Z1869,Z2685,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,Z2195,(R u57 Z2920 57)⟩,⟨⟨(R Z436 u89 89),Z4059,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1494 u89 89),Z2361,(R Z3206 u122 122)⟩,⟨⟨(R Z646 u69 69),Z4167,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3515⟩,⟨(R u90 Z892 90),Z1905,(R u101 Z2745 101),Z3835⟩⟩,⟨⟨⟨Z185,(R Z3980 u22 22),Z185,Z185⟩,Z1182,(R u60 Z2229 60),Z2999⟩,⟨⟨(R u90 Z483 90),Z4100,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1536,Z2392,Z3260⟩,⟨Z702,Z1753,Z2616,Z3644⟩,⟨Z940,(R u37 (R u7 Z1971 7) 37),Z2793,Z3883⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4001 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1231,Z2254,(R Z3050 u124 124)⟩,⟨⟨Z535,Z4120,Z535,Z535⟩,(R u96 Z1581 96),Z2440,Z3293⟩,⟨(R u71 Z751 71),Z1818,(R u60 Z2655 60),Z3712⟩,⟨Z993,Z2054,Z2815,Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,Z1062,(R Z2141 u58 58),Z2884⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1390 u89 89) u92 92),Z2336,Z3158⟩,⟨⟨(R Z595 u92 92),Z4146,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u96 Z1646 96),(R u57 Z2493 57),Z3382⟩,⟨(R u1 Z823 1),(R u37 Z1880 37),(R Z2694 u124 124),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3964,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),Z2217,(R u57 Z2925 57)⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,Z1500,Z2368,Z3211⟩,⟨Z652,(R u101 (R u65 Z1704 65) 101),Z2568,Z3545⟩,⟨(R u90 Z901 90),(R u101 Z1932 101),Z2764,Z3866⟩⟩,⟨⟨⟨Z189,Z3987,Z189,Z189⟩,(R u96 Z1213 96),Z2234,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,(R u96 Z1540 96),Z2409,Z3264⟩,⟨(R u7 Z714 7),Z1759,Z2641,Z3653⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),Z2797,Z3895⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4006 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2262,(R u57 Z3106 57)⟩,⟨⟨Z543,Z4124,Z543,Z543⟩,(R u96 Z1585 96),Z2461,(R u96 Z3300 96)⟩,⟨Z771,Z1836,Z2659,Z3721⟩,⟨Z1002,Z2058,Z2833,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3950,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1075 u69 69),(R Z2166 u122 122),Z2901⟩,⟨⟨(R u71 Z370 71),Z4048,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u60 (R u28 Z1404 28) 60),Z2342,(R Z3181 u58 58)⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,(R u96 (R Z1653 u92 92) 96),(R u121 Z2519 121),Z3424⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),(R u37 Z2719 37),Z3821⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,(R u71 Z1163 71),Z2221,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u90 Z472 90),Z4086,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u96 Z1528 96),Z2372,Z3234⟩,⟨Z677,Z1726,(R Z2589 u122 122),Z3596⟩,⟨Z906,(R u101 Z1936 101),Z2781,Z3875⟩⟩,⟨⟨⟨Z289,Z3991,Z289,Z289⟩,Z1221,Z2238,(R u57 Z3013 57)⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,(R u90 Z1545 90),Z2415,(R u60 Z3269 60)⟩,⟨(R u71 Z733 71),Z1763,Z2645,Z3665⟩,⟨Z961,Z2023,Z2802,Z3899⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4010 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z2275 u124 124),(R u57 Z3116 57)⟩,⟨⟨(R u28 Z552 28),Z4130,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1590,Z2465,(R u96 Z3310 96)⟩,⟨(R u96 Z787 96),Z1846,(R u60 Z2665 60),Z3756⟩,⟨Z1012,(R u57 Z2070 57),Z2841,Z3927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304844 ok2304844)
