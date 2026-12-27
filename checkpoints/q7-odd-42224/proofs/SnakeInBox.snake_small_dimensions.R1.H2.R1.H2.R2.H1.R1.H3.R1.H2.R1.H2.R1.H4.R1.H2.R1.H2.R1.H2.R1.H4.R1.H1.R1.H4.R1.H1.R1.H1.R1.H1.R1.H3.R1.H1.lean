import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11437260579116744491030) (lf 57731139051561) (lf 141839281831940)) (node (lf 117108525703317) (lf 1613893) (lf 16577650871) (lf 117108525703317)) (node (lf 2214830105) (lf 981902380739747986) (lf 3522875) (lf 2214830105)) (node (lf 8560118009301034123428) (lf 1810645) (lf 1409068) (lf 8560118009301034123428))) (node (node (lf 40133852274697) (lf 101717107974313) (lf 16040943843) (lf 40133852274697)) (node (lf 100615582834835) (lf 56630687899719) (lf 3187075) (lf 100615582834835)) (node (lf 8338730055520019054755) (lf 103367511405016791359471638) (lf 3195211) (lf 8338730055520019054755)) (node (lf 90673421238059478307651620) (lf 14967054545) (lf 90673421238059478307651620) (lf 90673421238059478307651620))) (node (node (lf 1433759) (lf 1548349) (lf 16040911023) (lf 1433759)) (node (lf 6789122479188201341064) (lf 7969930299079227113608) (lf 3293455) (lf 6789122479188201341064)) (node (lf 125905692598437) (lf 5973401625) (lf 3514795) (lf 125905692598437)) (node (lf 3288719405) (lf 1876069) (lf 3288719405) (lf 3288719405))) (node (node (lf 14161240211) (lf 4228341815) (lf 1859795) (lf 14161240211)) (node (lf 103914654638235) (lf 15906480325) (lf 3522857) (lf 103914654638235)) (node (lf 100617059377319) (lf 6241869851) (lf 3424633) (lf 100617059377319)) (node (lf 1482805) (lf 108203214755541699262988326) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 11437512784544503480342) (lf 128108608430249) (lf 1409359877)) (node (lf 117110136348821) (lf 11953940561512800755716) (lf 8255135803) (lf 117110136348821)) (node (lf 10805813401) (lf 12544200349672429731860) (lf 3440961) (lf 10805813401)) (node (lf 8560118009301034107016) (lf 121510330736797) (lf 117660227125306) (lf 8560118009301034107016))) (node (node (lf 92919001391241) (lf 101717040857240) (lf 59930565189677) (lf 92919001391241)) (node (lf 118209782161559) (lf 15436677319) (lf 3326211) (lf 118209782161559)) (node (lf 55528357404707) (lf 9076798002144061571270) (lf 3473749) (lf 55528357404707)) (node (lf 1433647) (lf 122060556337312) (lf 1433647) (lf 1433647))) (node (node (lf 3288473609) (lf 33539064504365) (lf 974931) (lf 3288473609)) (node (lf 7969822190145161576584) (lf 181426532859980) (lf 3408153) (lf 7969822190145161576584)) (node (lf 125905692565637) (lf 5973286937) (lf 3506533) (lf 125905692565637)) (node (lf 1466419) (lf 13134568226422339960868) (lf 1466419) (lf 1466419))) (node (node (lf 29139004497941) (lf 4228309023) (lf 2023543) (lf 29139004497941)) (node (lf 8117414157133615890572) (lf 14027399313) (lf 3375413) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 14967070931) (lf 3539321) (lf 127005875364007)) (node (lf 1387141674136010772) (lf 9076870068535266394278) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 11074084997) (lf 105015642841239) (lf 128108407095464) (lf 11074084997)) (node (lf 30238247673875) (lf 125908377215173) (lf 1802428) (lf 30238247673875)) (node (lf 1335331) (lf 990910679573217476) (lf 3227973) (lf 1335331)) (node (lf 58827831877675) (lf 14967070935) (lf 1736788) (lf 58827831877675))) (node (node (lf 900803498022609028) (lf 94905178124558541550665770) (lf 15906676941) (lf 900803498022609028)) (node (lf 963870386419851410) (lf 99135754527527676485877828) (lf 3514795) (lf 963870386419851410)) (node (lf 55528894308389) (lf 9076798002144061472918) (lf 3408215) (lf 55528894308389)) (node (lf 12819243183) (lf 6913040483) (lf 12819243183) (lf 12819243183))) (node (node (lf 14026940553) (lf 12685107381) (lf 1007667) (lf 14026940553)) (node (lf 50031738740763) (lf 15705260236) (lf 3522841) (lf 50031738740763)) (node (lf 30239724216359) (lf 14564384969) (lf 3539303) (lf 30239724216359)) (node (lf 3959840803) (lf 1062977070778040484) (lf 3959840803) (lf 3959840803))) (node (node (lf 46731190509573) (lf 12819325103) (lf 7986798679) (lf 46731190509573)) (node (lf 10805829787) (lf 6107603027) (lf 3506485) (lf 10805829787)) (node (lf 57727649128487) (lf 1810525) (lf 3383707) (lf 57727649128487)) (node (lf 103915996881045) (lf 7047274597) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 13221798021) (lf 9076653869361651925142) (lf 7181459499) (lf 13221798021)) (node (lf 47832447000599) (lf 954875284611965060) (lf 16510730430) (lf 47832447000599)) (node (lf 11476967587) (lf 990910679573102740) (lf 3342663) (lf 11476967587)) (node (lf 837765199746654370) (lf 1826975) (lf 1884262) (lf 837765199746654370))) (node (node (lf 95118293082253) (lf 105016045559963) (lf 1957999) (lf 95118293082253)) (node (lf 10330573015638421454856) (lf 128106595147973) (lf 3162383) (lf 10330573015638421454856)) (node (lf 99517413499043) (lf 5973401685) (lf 3277149) (lf 99517413499043)) (node (lf 12819226791) (lf 15369789603) (lf 12819226791) (lf 12819226791))) (node (node (lf 1812127763) (lf 12685058205) (lf 13651140118577370775602) (lf 1812127763)) (node (lf 1286173) (lf 14027432133) (lf 3309863) (lf 1286173)) (node (lf 10847144907794660253730) (lf 119311307448473) (lf 3359091) (lf 10847144907794660253730)) (node (lf 12148170899) (lf 1892455) (lf 12148170899) (lf 12148170899))) (node (node (lf 117108257235091) (lf 860289795624386718) (lf 2023639) (lf 117108257235091)) (node (lf 12819095703) (lf 14295916691) (lf 3473719) (lf 12819095703)) (node (lf 10920940888539839889416) (lf 14832853205) (lf 117658213859356) (lf 10920940888539839889416)) (node (lf 846776247694688404) (lf 7047274537) (lf 846776247694688404) (lf 846776247694688404))))) (node (node (node (node (lf 1335443) (lf 11437512784544503578662) (lf 7047028777) (lf 1335443)) (node (lf 99516071190661) (lf 55531042054213) (lf 860249) (lf 99516071190661)) (node (lf 10805829789) (lf 1744981) (lf 3350935) (lf 10805829789)) (node (lf 8560081976655523119240) (lf 1810637) (lf 1474612) (lf 8560081976655523119240))) (node (node (lf 40134926082057) (lf 101717107974297) (lf 16040943787) (lf 40134926082057)) (node (lf 118207768879251) (lf 179227241021511) (lf 3195139) (lf 118207768879251)) (node (lf 1351717) (lf 103367511432038939215052822) (lf 3244363) (lf 1351717)) (node (lf 90673421238059478307602444) (lf 14966988961) (lf 90673421238059478307602444) (lf 90673421238059478307602444))) (node (node (lf 11678236816) (lf 4094124085) (lf 131407344877742) (lf 11678236816)) (node (lf 7969714099905612644488) (lf 8560226109437932765320) (lf 3227927) (lf 7969714099905612644488)) (node (lf 99517145063557) (lf 5973385289) (lf 3375461) (lf 99517145063557)) (node (lf 3288703017) (lf 13134568226422340206660) (lf 3288703017) (lf 3288703017))) (node (node (lf 1220629) (lf 4228341807) (lf 1859763) (lf 1220629)) (node (lf 103914386186389) (lf 15906611405) (lf 3391789) (lf 103914386186389)) (node (lf 127005338443943) (lf 14967087323) (lf 3449251) (lf 127005338443943)) (node (lf 1387141674136125476) (lf 108203214782563847118569510) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 4630585349) (lf 105015777091763) (lf 128108474212521) (lf 4630585349)) (node (lf 117110136283269) (lf 11953940565911115702276) (lf 15906611389) (lf 117110136283269)) (node (lf 10805813393) (lf 12544182333624451366932) (lf 3522881) (lf 10805813393)) (node (lf 1400875) (lf 14832803997) (lf 1523770) (lf 1400875))) (node (node (lf 110511187435657) (lf 101717040758936) (lf 59930162339885) (lf 110511187435657)) (node (lf 118209782145171) (lf 15436792007) (lf 3416479) (lf 118209782145171)) (node (lf 29140078370853) (lf 8191327264458147414166) (lf 3490133) (lf 29140078370853)) (node (lf 3288719399) (lf 122060287901856) (lf 3288719399) (lf 3288719399))) (node (node (lf 5435957257) (lf 4094074925) (lf 974899) (lf 5435957257)) (node (lf 7969822190145161560200) (lf 1794253) (lf 3424537) (lf 7969822190145161560200)) (node (lf 125906229436549) (lf 14564384981) (lf 3539301) (lf 125906229436549)) (node (lf 3691421747) (lf 130307766132933) (lf 3691421747) (lf 3691421747))) (node (node (lf 46731190542357) (lf 34638576148527) (lf 974951) (lf 46731190542357)) (node (lf 2080595991) (lf 114912656949392) (lf 3391797) (lf 2080595991)) (node (lf 819750800968704162) (lf 14967070875) (lf 3187075) (lf 819750800968704162)) (node (lf 103915996995733) (lf 9076843046387410583718) (lf 103915996995733) (lf 103915996995733)))) (node (node (node (lf 13221568645) (lf 105015642742935) (lf 1925227) (lf 13221568645)) (node (lf 47830433718291) (lf 117111478853765) (lf 15839494332) (lf 47830433718291)) (node (lf 2617548835) (lf 990910679573217428) (lf 3342661) (lf 2617548835)) (node (lf 58827831894059) (lf 1827035) (lf 126458199326806) (lf 58827831894059))) (node (node (lf 24740957921293) (lf 94905178124558541550665754) (lf 15906676909) (lf 24740957921293)) (node (lf 1253401) (lf 99135754527523827993837576) (lf 3547567) (lf 1253401)) (node (lf 55528894341157) (lf 9076798001593970114710) (lf 3473751) (lf 55528894341157)) (node (lf 16040468655) (lf 6778806307) (lf 16040468655) (lf 16040468655))) (node (node (lf 11879587985) (lf 12685107373) (lf 811091) (lf 11879587985)) (node (lf 120407194837147) (lf 5436448837) (lf 3391773) (lf 120407194837147)) (node (lf 56628540153895) (lf 14564384921) (lf 3285391) (lf 56628540153895)) (node (lf 12282405043) (lf 1044961022799544484) (lf 12282405043) (lf 12282405043))) (node (node (lf 46732801187861) (lf 12819325087) (lf 7986798647) (lf 46732801187861)) (node (lf 12819112095) (lf 5704933395) (lf 3522869) (lf 12819112095)) (node (lf 57727112224777) (lf 51133398294557) (lf 1245208) (lf 57727112224777)) (node (lf 846777897163571364) (lf 57731273498697) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 1122313) (lf 9076626847213796245654) (lf 16040960235) (lf 1122313)) (node (lf 47832446984211) (lf 1026932878649892996) (lf 16510599358) (lf 47832446984211)) (node (lf 12013838499) (lf 1761367) (lf 3457353) (lf 12013838499)) (node (lf 1053944579064430763) (lf 14967070935) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 148437157003280) (lf 855787295844221098) (lf 201218077835310) (lf 148437157003280)) (node (lf 10330573015638421438472) (lf 128107132035271) (lf 3211535) (lf 10330573015638421438472)) (node (lf 125905692565667) (lf 48934106603545) (lf 3211615) (lf 125905692565667)) (node (lf 16040452263) (lf 15772475619) (lf 16040452263) (lf 16040452263))) (node (node (lf 10134659219) (lf 12684992669) (lf 2023651) (lf 10134659219)) (node (lf 85835946946058649289785356) (lf 14832771277) (lf 3408169) (lf 85835946946058649289785356)) (node (lf 96218610196643) (lf 14564270233) (lf 3252619) (lf 96218610196643)) (node (lf 12550856883) (lf 57731273252903) (lf 12550856883) (lf 12550856883))) (node (node (lf 117110136283283) (lf 516157) (lf 2023607) (lf 117110136283283)) (node (lf 14966579351) (lf 14698602707) (lf 3506487) (lf 14966579351)) (node (lf 10920940892388331929608) (lf 1810651) (lf 1277980) (lf 10920940892388331929608)) (node (lf 846777897163456660) (lf 57731273269289) (lf 846777897163456660) (lf 846777897163456660))))) (node (node (node (node (lf 10872832132) (lf 11437512784544503578646) (lf 128108608659657) (lf 10872832132)) (node (lf 117108257235077) (lf 55531042021381) (lf 206716105719896) (lf 117108257235077)) (node (lf 10805829785) (lf 46734814781461) (lf 3375425) (lf 10805829785)) (node (lf 8560118005452542083208) (lf 1810589) (lf 117659958689846) (lf 8560118005452542083208))) (node (node (lf 9740205152083120300036) (lf 101717107875993) (lf 1071986469458690218) (lf 9740205152083120300036)) (node (lf 100615985504407) (lf 127008023060679) (lf 3227907) (lf 100615985504407)) (node (lf 24741763391523) (lf 119311441748167) (lf 3260747) (lf 24741763391523)) (node (lf 130304812916909) (lf 122060556402896) (lf 130304812916909) (lf 130304812916909))) (node (node (lf 1187857) (lf 4094124077) (lf 1007735) (lf 1187857)) (node (lf 7969822190145161576596) (lf 8560262138234951729288) (lf 3277079) (lf 7969822190145161576596)) (node (lf 125906229469349) (lf 48933972287513) (lf 3391845) (lf 125906229469349)) (node (lf 26941055115281) (lf 13134568226422340206628) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 15944596496403) (lf 4228341791) (lf 1728691) (lf 15944596496403)) (node (lf 103914654638229) (lf 14027432137) (lf 3457325) (lf 103914654638229)) (node (lf 127005875314855) (lf 14832853203) (lf 3473785) (lf 127005875314855)) (node (lf 1387141674136125460) (lf 131407143526599) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 4630683653) (lf 105015777091735) (lf 128108541542568) (lf 4630683653)) (node (lf 6641530511650192507012) (lf 117111747322053) (lf 1933532) (lf 6641530511650192507012)) (node (lf 10805780625) (lf 12544200348022960848916) (lf 3547567) (lf 10805780625)) (node (lf 32438747504683) (lf 1826911) (lf 125357748158536) (lf 32438747504683))) (node (node (lf 110512261177481) (lf 101716906541208) (lf 15906726117) (lf 110512261177481)) (node (lf 819742003801809042) (lf 1646665) (lf 3449251) (lf 819742003801809042)) (node (lf 24741763391493) (lf 9076798002144061571222) (lf 3539285) (lf 24741763391493)) (node (lf 7449485359) (lf 120960776274080) (lf 7449485359) (lf 7449485359))) (node (node (lf 10805715081) (lf 4094074909) (lf 1007715) (lf 10805715081)) (node (lf 1269787) (lf 1925325) (lf 3473689) (lf 1269787)) (node (lf 1368103) (lf 119311441764553) (lf 3359079) (lf 1368103)) (node (lf 3959857203) (lf 130307497435301) (lf 3959857203) (lf 3959857203))) (node (node (lf 46730922074117) (lf 105015911309487) (lf 974935) (lf 46730922074117)) (node (lf 4228112407) (lf 1728595) (lf 3424565) (lf 4228112407)) (node (lf 1035923583082487970) (lf 14698569883) (lf 3219847) (lf 1035923583082487970)) (node (lf 103916265447589) (lf 9076870067985174806694) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 11074183301) (lf 7010591510958326464662) (lf 7449976939) (lf 11074183301)) (node (lf 30238650343447) (lf 125908377247941) (lf 15839494332) (lf 30238650343447)) (node (lf 87650737709102135901454371) (lf 972894631594852500) (lf 3227975) (lf 87650737709102135901454371)) (node (lf 102816082665643) (lf 1827031) (lf 1753174) (lf 102816082665643))) (node (node (lf 42334217805837) (lf 105016045559987) (lf 15906480301) (lf 42334217805837)) (node (lf 10330573015638421454868) (lf 99135754527527676485877768) (lf 3178761) (lf 10330573015638421454868)) (node (lf 99517145063587) (lf 1777753) (lf 3490135) (lf 99517145063587)) (node (lf 11745452199) (lf 15504023779) (lf 11745452199) (lf 11745452199))) (node (node (lf 14027071633) (lf 12685107357) (lf 811059) (lf 14027071633)) (node (lf 837756402579759250) (lf 6241755205) (lf 3522845) (lf 837756402579759250)) (node (lf 56628540137507) (lf 14564368585) (lf 3309935) (lf 56628540137507)) (node (lf 12550840499) (lf 1062975421309026468) (lf 12550840499) (lf 12550840499))) (node (node (lf 86321931657363) (lf 12819292335) (lf 7986667575) (lf 86321931657363)) (node (lf 10671579287) (lf 14430150867) (lf 3359031) (lf 10671579287)) (node (lf 10920688686960707141640) (lf 51132995575837) (lf 100066027552796) (lf 10920688686960707141640)) (node (lf 846777897163571348) (lf 57731273498665) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 22541666164741) (lf 9076653869361651826838) (lf 15906726115) (lf 22541666164741)) (node (lf 47832447049751) (lf 1026937276964839556) (lf 15973728446) (lf 47832447049751)) (node (lf 11476983971) (lf 103367511432038939215151174) (lf 3490121) (lf 11476983971)) (node (lf 1417261) (lf 14967070879) (lf 1417261) (lf 1417261))) (node (node (lf 1302673) (lf 855787295844221082) (lf 16040943847) (lf 1302673)) (node (lf 119307280507029) (lf 128107668906181) (lf 3244303) (lf 119307280507029)) (node (lf 125906229436579) (lf 5973401673) (lf 3277151) (lf 125906229436579)) (node (lf 16040583343) (lf 15504007331) (lf 16040583343) (lf 16040583343))) (node (node (lf 10403094675) (lf 851282596235411612) (lf 2023635) (lf 10403094675)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 3424553) (lf 85837127663781805736280084)) (node (lf 100616656707747) (lf 1794139) (lf 3375481) (lf 100616656707747)) (node (lf 12282388643) (lf 108203214782563847118798918) (lf 12282388643) (lf 12282388643))) (node (node (lf 86321931657349) (lf 516129) (lf 16577781975) (lf 86321931657349)) (node (lf 14966841503) (lf 14430134419) (lf 3522871) (lf 14966841503)) (node (lf 10920940892388331913224) (lf 14832853205) (lf 1376296) (lf 10920940892388331913224)) (node (lf 1499191) (lf 7047258185) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 872488965) (lf 11437512780695877238806) (lf 128108608659625) (lf 872488965)) (node (lf 117110136316053) (lf 11953868503918762827780) (lf 8255266875) (lf 117110136316053)) (node (lf 88521223381137) (lf 12544200349672429731908) (lf 3408193) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 14832804045) (lf 1490998) (lf 8560118009301034123400))) (node (node (lf 92919001325701) (lf 101716973658265) (lf 1941613) (lf 92919001325701)) (node (lf 118208171548823) (lf 14362935495) (lf 3285391) (lf 118208171548823)) (node (lf 55528088969251) (lf 122609976631495) (lf 3391829) (lf 55528088969251)) (node (lf 130304812884133) (lf 122060556402848) (lf 130304812884133) (lf 130304812884133))) (node (node (lf 1140957193) (lf 4094124061) (lf 974947) (lf 1140957193)) (node (lf 7969822186296669536392) (lf 8560262142083443753096) (lf 3375385) (lf 7969822186296669536392)) (node (lf 125905424130181) (lf 5973385241) (lf 3457381) (lf 125905424130181)) (node (lf 97318457409680) (lf 13134550210374361710628) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 15944596496389) (lf 4228309039) (lf 135255098540210) (lf 15944596496389)) (node (lf 8117414157133615939732) (lf 14027432081) (lf 3522861) (lf 8117414157133615939732)) (node (lf 127005875298467) (lf 14832853147) (lf 3506553) (lf 127005875298467)) (node (lf 1387137825643986964) (lf 9076870068535266394310) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 10000343173) (lf 105015642841255) (lf 128108541313192) (lf 10000343173)) (node (lf 1237015) (lf 125907840344261) (lf 1933500) (lf 1237015)) (node (lf 725166411895472272) (lf 12544200349672429617172) (lf 3178821) (lf 725166411895472272)) (node (lf 32438613270563) (lf 192420910940190) (lf 1638472) (lf 32438613270563))) (node (node (lf 110512261243017) (lf 1531963) (lf 15906726061) (lf 110512261243017)) (node (lf 963857191877664914) (lf 40136939708425) (lf 3482023) (lf 963857191877664914)) (node (lf 55528357437477) (lf 9076770979996205891734) (lf 3359063) (lf 55528357437477)) (node (lf 7449468967) (lf 1859683) (lf 7449468967) (lf 7449468967))) (node (node (lf 11879456905) (lf 4094009373) (lf 1007699) (lf 11879456905)) (node (lf 50031738724379) (lf 1925339) (lf 3490073) (lf 50031738724379)) (node (lf 30239321546787) (lf 119311441764505) (lf 3457383) (lf 30239321546787)) (node (lf 3959873587) (lf 1062977070778040516) (lf 3959873587) (lf 3959873587))) (node (node (lf 46732801155093) (lf 12819325111) (lf 974903) (lf 46732801155093)) (node (lf 6375596055) (lf 5839167571) (lf 3473717) (lf 6375596055)) (node (lf 1384489) (lf 999920078253867162) (lf 3416479) (lf 1384489)) (node (lf 103916265447573) (lf 1908841) (lf 103916265447573) (lf 103916265447573)))) (node (node (node (lf 13221666949) (lf 9076653869361651925158) (lf 7449960547) (lf 13221666949)) (node (lf 47830836387863) (lf 125908377182341) (lf 16510730462) (lf 47830836387863)) (node (lf 11208532131) (lf 990909030104334484) (lf 3293511) (lf 11208532131)) (node (lf 102816082649251) (lf 14967038111) (lf 1867876) (lf 102816082649251))) (node (node (lf 9887797112474236461060) (lf 105016045559979) (lf 1067481769849749676) (lf 9887797112474236461060)) (node (lf 10330573011789929414664) (lf 114912455614661) (lf 3178765) (lf 10330573011789929414664)) (node (lf 125905424130211) (lf 48934106603593) (lf 3539287) (lf 125905424130211)) (node (lf 12819226795) (lf 15772459235) (lf 12819226795) (lf 12819226795))) (node (node (lf 14027202705) (lf 12685058221) (lf 679987) (lf 14027202705)) (node (lf 981871590655615122) (lf 5167947789) (lf 3359011) (lf 981871590655615122)) (node (lf 56628540203047) (lf 14564368537) (lf 3482023) (lf 56628540203047)) (node (lf 12148170915) (lf 1062977070777794724) (lf 12148170915) (lf 12148170915))) (node (node (lf 99516071190675) (lf 12819292319) (lf 2023655) (lf 99516071190675)) (node (lf 12819095707) (lf 14698586323) (lf 3408183) (lf 12819095707)) (node (lf 10920940892388331929636) (lf 1567303803656044572) (lf 102265050841116) (lf 10920940892388331929636)) (node (lf 828761849185206420) (lf 7047274569) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 40133852209157) (lf 9076653868811560468630) (lf 15906726059) (lf 40133852209157)) (node (lf 10256777044239291965458) (lf 1630279) (lf 3162371) (lf 10256777044239291965458)) (node (lf 12013887651) (lf 103367511432038939215151126) (lf 3162443) (lf 12013887651)) (node (lf 59926672416805) (lf 14967087265) (lf 59926672416805) (lf 59926672416805))) (node (node (lf 1433745) (lf 855786745484361882) (lf 16040943791) (lf 1433745)) (node (lf 88520954912905) (lf 8560262142083443769540) (lf 3260687) (lf 88520954912905)) (node (lf 99517413531813) (lf 48934106505241) (lf 3318163) (lf 99517413531813)) (node (lf 1450033) (lf 15772442787) (lf 1450033) (lf 1450033))) (node (node (lf 10403111059) (lf 1564735) (lf 2023603) (lf 10403111059)) (node (lf 85837127663781805736230924) (lf 14832738501) (lf 3457321) (lf 85837127663781805736230924)) (node (lf 127004935774371) (lf 6376104027) (lf 3408249) (lf 127004935774371)) (node (lf 12282388627) (lf 108203214782563847118798886) (lf 12282388627) (lf 12282388627))) (node (node (lf 99516339658901) (lf 1441185969645944864) (lf 16577781943) (lf 99516339658901)) (node (lf 1318945) (lf 14698569875) (lf 3359035) (lf 1318945)) (node (lf 6789194545579406164104) (lf 121510733455517) (lf 102266124582956) (lf 6789194545579406164104)) (node (lf 30239992635415) (lf 7047258153) (lf 30239992635415) (lf 30239992635415))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x165a16ac30905aa0c2a135c26b0a720dda1afc2f106be0c222b8c06f0cc915261e3854b0a92172c25881e708ae194a250c1a3034200dc0c884a1096d15b609783c48ad7106c22144c78292131a0dcc1b902d9156e24b81bd09351436254850d054507160e28033034510be21a842f05a1079603781e48273075c09c81f28aaf04bc0be43e788ee10f41f3454f887a0eec2124541839614740f284f78b4613da29fc1db04de08fa29ac2e305c20c5a290c465062d14760e582048a2f073c2df450388ea1482000c503000100ee29f803a8a2b14fc28b44c38ab6130a286c55b0a29128e2b684a2897315ac25c44e18a1a1382273c50d09cd146e2a0853489af150428e44c18aae153a25ec5570a3504562b884d7022900ee260803a897312e401d44a9897a00ea000c4a90001186623886188cc7089433d44dd867213722dfc2450b7d148619d8520882b11f420a464185ee198a1f8c3f10c8106560ed81948bdf00bc2f7469187620f7a29dc47d054a0f9a290c2ef01320c7a25fc4bf00750b2616485210a75128e25180008d1f054c0bc468d8afa1a2e1ff85968c2315942da83c88a03143428044ff8ae213fa029c0530c2118361dc81208adf100c24244598ae21162293c48509e715a42af850d0ade13cc293860d03c91a26054832a8d0f00bc06546858262165a341c02701811a061fe8484866310f424c432b86561174198467f829a080a2a9c47d054a0cc225fc553097d19f60e5864e8b0b11b42378584860b114c18283c68147028c196467b8432085c052862e8cf30284060436386ca0d8c194467784be193a33ac27504ee010a339c1490ab919c623785868cdf0bbc190466d8896112433441078902119a074c14707a100e601c810701d1127e2b5849f000114462ad85108cd711dc1de84668cd307942e283088c9b01a433344db87620fd432684db0789199e05d84eb03c919960e6824303c9198e1be836e8cc3086c10c81b90c1d16e6091817e8a0b09840e7827f0a0a158a04ac44f0611024604a80910b71184e09886128cbf053410d465d85061972306c4570611137e30684de8bd705742f54563813211d410244d185420f82265c563099512ce25984d0897712ec01d464b87620f7230ec64b090917d630e84de895f12bc26f45458b821212294c55d0909137623682ef090a17d418444ab8ac61372223c5450956157c242844708920f1c294830a8a47148c164465b88de12122a2c5270a8a196a266c4df0aae13322e3c5c70a4d136e30584da8cbb0ec41e1465b878e114c18546598506180232bc0a9043119561a280230175194e037830a8a4b11ac1a184a787ee1212135c2c9094e14920a8c15104d6080a267c541099d14ae12481cd0a55004e0c283d107a60b840098298896b041425a46518152086a202c3b508fa0a9420283ea8c9f11cc0a982028c9b0fd40a981768c9716940f1452f86fa192a0a4c5710a5d04ee0a4813b0009192e17b83168c930ed4148840507a50a5614a82d08c8f051c14b83d28c8b0294021451f810a0c52250c4a10a3e0b22321c1cd0486078a320c3b10789186610282030136055c0aa85b8882f0aac20482a6882b0a9430c846107d50ac620a8417078509b6177831e80970acc02582b0832b0654136463f87720f42136c26d047509ce0a281f684e309c413980428c7b0e5423c849a8ba707742e9463b84aa124231cc26f043118de1ac8081018518d61c28259092118ce23083128c63061c08b81888c5f0584021462d8b8a0c2a315c3b5079d18a621983d089a715bc26945f98bf207a2313c4270c4b0dc4246462388f609dc10c42df85c20b7c246462184ae07ca30fc433091917a612985e88c3b12bc2b2461b84c209fa30cc2a508fa0cba30bc2f9062918560ae81dd0435184e0e581e68a8f11bc0e582028a53151c2ab8528843b117c10e46118362183e07980428c1b12bc27744d589661352272c55709c9169e2d385448c1715bc2a24609826e001209ac13503e5181e1ad80c88c0b0bdc189460386721806177830a8bff11e419644e38ade138a2fec0050bf7076403b81f48bf3168c28345f7861617d62d6855e8be70ec41f883c68be3021c18c45ef8816089c0a281848ba310b42e845bf84c216fa27ac4f50ae2131a2f6c03b059212ec290c56d0a4117ae10b821b01f202ba2f4c48f092210bc2d845e7871612422f2c3810625178e03d800489fb12cc27e45618ac615822f0c2f90009177e2a6855c8bbb07642edc1d70009176607a805f0159175e09e814b0009175603d808b0009174e0ef80048ba310c416845cf82a60f7a2e6c1e50b9712cc27945c985ea0ca2275c4eb0b8f15bc26445c5896213c203cc07905f20c4a2acc3d307a20b8414c44b5821a010a22cc55908b1009601d8025097215ac25a45c388e60f7c22a82068a5704ac0f144b1896214aa2e0c5bd0ab915362b8854c8b7f11cc0e1815304fe080c282c5050b7b15c427a45bb8ac2158c28445b9800200ec251856d097516de1e284ef0b6b155c2a345b383960792285c4b30a1516c61be838705a116be137825c8b5b15bc29345ab86f616a61c182d089db00f401f8278894b000416484a50ab6148a256c4ad09d9169e2b7855e8b4b157c2d1c56f09d5040e08581030085168609a81430009167e14883108b3b165c2cdc3f10b31) (ReplayFast.packedGroup 6 0xacc226c4bd0ac9062e228844d0b6d04860c581208b270db41804557829604f430b80048a3f092c36145158262190a26cc5a1000a020c0fb441f891e15b420f82d0842b18bc10a41b983721a62261c08f04d9030635880c08973145426c44698386143a225c5d10b2d11262e281e880bf11ac02f8598888b082c2df428f851e0b4202fc05f08d21b341ca8497087a110425a85ab0aad105e14b851e814b0294311438b8736125a0a0c1410c510e1e220808c843b0e2c25c41698cea198a0a3c25f08720e3424e40b78cea05a202fc05f0ae50056013800f018e014c00a817e813f0d441c3405f8da2017c338408d87da105c1f4405f80be164c04686cd0b2211241a3844b03ca13c42588653050201bc336837108d202dc1ca8497087a09d4137825f03fa07842468491013e16bc2ba8407076a0f4c0a3821d0ba6101204fc06f068e112c0f284f10962112416a84cf095a142427484ff0cda11b4222825b0af6040432683730b1602d413f8049046208cc0758059013e130c0c9408d88da02cc0f0808d0b29164e236863d0b2915d612d8103086e0b741d44243887a0eec1f6405f80be0904237824d0aaa15d202fc241016e02cc02f863d04de155412682430aed162621683d48023059400885d280bf11b423584690b0a164c0b2805e8af30e2c2bd45538b2e0ff42c744df84de076c10f423d851a0b4202fc24d048615e42c4826f03b6017c12a823c80bf017c10f440585fa119a1c3c2a501590cbe1c1832e86ef0e1c197c4310919084e1dc8466835b0a4c00240b78afa02dc1a4858f016e0d1c0d6421183b618e205bc65d060602dc19783c108da1654037846f0b0e1b3c2c780230c7a09bc2c582430cda137c1b88377091902de237846d08d61b34109839508d218f424b81bd06a20e5405981e1045a1974037846f08d616642c3868b0b2e1a14152855304ee111c1088281008602dc174801b0581084e1a883950c7a0ab42cc8587080a084c2a941ad88d211ac23685950b2206b42cc465d8166078432e41ad86aa06b232ec6cd0b2202361ca82f506960e0432e85ff002e12441d3805b01ca023236ac29306311b4e0ed84668da311ac2cc46cf8806163a366c46d0b29137e09581c309bd1936225864c8c8b096c2f3417985ea05e22dbc5b703c5005e18880170625079e188831305be1912028c05100ae061a0bcc34d0b3d02de225846903ce13c427784cf095e05e405b432f8b2e0cbc2c7464d82021932197c32f0b21137e22584df02f91b2e14883188a33000428c4683811e1a0a351c0990d451b26150831c8d8f020c0fd416b823a05aa362c1d3044607da361c12b03d11b060e9822303e9195e24086568403054c100461186860a0c3088484815b11e405646a182021412104c1cb03c50806104844b040113ae27580b48b4f169c2f946858afa1a142c1456d891e0b8c2484555870a1242290c2970a410c2e1418343061500ee01d8554883f107c11d40a385fa028a262c4bf098a027a299c3b10a6615b22abc39506a60e9a27ac4f5040912ae25586a0880310042ab46bf88c20f3a34bc37d0919197617a8696864311c419043f387e619720c0c47b030109b619c826c8d6b10bc2c044cd89021ad21f3c3bb07cd05d6266817489bf137c0f146bd8106050c0fb46bb848609842a046a7807a00a405880c885b30b6417543218292153435383208d73116c1e8469f82ca11fc34f46b788160f3a34fc4070d3d013e216848e8063013c01881848437000c10d46b585fa02ac19944d187e60ec426846b384de12622f5c2f90b4211940fb418182c209d410b4011830200440c3421b83ba17aa07ac1650435017e02f80f48313051c0c4413583ae04d22f1c1d504a208f2291c37109210a1614280248953178c18940f581ea02ba040c08106b20c620c9c523032612a234bc34b0bc903161c9849a801f031400780c8865f0d14200832e809f06040278184843b051c3044215843a08522dfc4790b7d017617f805d06dd114e0e5846f0c390c2e18584530785143e0bb849f8bea1212143c49f0a1e0a1a1efc165030506b61528696835706b40d583de8d63009c00243c783c611541e346af8506180a34ec13107911886069836e8a67169c242420788e6026419f82a10a660c8422b8453040e1a741f0453388e614dc29984fd0982081c22a83e0815b0e54194832b05fa02b407c849a8a93115c19044b981020c62197c2830a9103ee197832901f6016c05644b7827e188214cc299079d00de25c84b7006d1ab604383128d570bbc18e46a985ea0c42316c3c7003618b2353c45307b91a961be83128533006414c453185de0c2418e85ad0a611a8e037854089b7070c26d454980de15222e3c5c70169131e18f84c701691a86284827e8d3f0ed41f5462d85020b022a4c1310a921154229862d03cd152609885488d3b130427c469b8626191600b829a80cf007403380ba82d3085c10c81690c891a660e982230435136e09784da8d2f0e542e4465580d6040432a46018676180234ac2ff03b2119a349c3b50b3110162c78595080a16620a8c1cf02a1197e1ca865e8cf7073c32741278766049a32fc351074d16fe17d846682f70ee41ea411382fa044c0bd417982f2023c32f4539878a1242136c46d04d90f1612c857a824f049c1e2443385aa09aa1bbc5810866)) (q (ReplayFast.packedGroup 6 0xd1c23d806b020200741c68393098e0b44217844b012e104c20d85810b36126426e84850cea0dcc1ba8569008a17b42858090809316642368347002201ac080801d065e0e0c06685970b3a12342c083b1090a109c1fa855d0ad2157c2a6850b096616b4305827f089e02ec30081ab0091016623d801100d6040406c83950c7a125c13b826f00b210f404f82d106f60bec1b780d503be13341f285be813f18f4137858b0cea0e541a3801d0ada0cbc1c180cd05ce165c1d283a90b5e16041a88053009a163c2a98245050615f42238165044216e202cc63d04ea11ec1ca849706360d1c0fe80110b32110c235841b0842123c246837100b21494242858f07de167414c835107a203a4055860880b301ac080801d0ad213cc28580590b0609fc0e0809584ae1602048c1c104fd007e008806b003a0d1c00f85850b0e04fc2ca8583013213d422781cf0992162c2d682510a4610ca024c097009101be24285bb04fd007e1a3801100d602cc23c83950c7a125c0de85870122162c06e8279039e03e400f843d0b560494246401f8b0e11bc31e839508f2125c0de834700d6040400e80b30b32110c037801f0836163c246835106e202b41d585ff06120aec15b85ad0d7e157c2ce84848123161c31e839508f2125c0de80950886027c04882d10ada040c12881cb0b05040e2b6832f019a09442cb85530b02160c099861c812b106c210848f091a08d4128837108ce160c17681cb0cd102461bd82fb06de08e4248401f88de0d1c292855d0ad216f4259801e80df0bb403785930659007e00f80ba80df007417684570666023c27a40118af617ec0b68091003a055c27484f10b4612c42af84ff0bf601bc02f80110b1616540e6834708660bbc16a809508b208c4119841906c209aa04ac48709120252008c385091a155423d863d072a09d424b841b0a660e14246847b072a125c20d863d04ea1744221867502060d1c24283b50cbe0ea41f786cf0b7e015c2be820b002105b6048801d0af60e142fd848d024a04fe2c3863b0b29049623c863d072a0494079812d892e06f413c41258c7a0e5432f84ed024a0ea2048c0910b05049616e82ea81db11d42a440dd81e609e2048c6350af500861fe82830616189c187401f8042007c048405980d612cc05d806b020212cc26a844f01ba037c0238058819b0e0c21a848c80c30b7c218862a803b09f413d83f306760bbc00e806f00be078412f80b303ca161c23d849b09320e34263808f00c2162c2b881cd09d213c42d18667029212c42af801b0d561804242829f055e0a041f780cd0b1d018618d830303b60844198822d02c2110c21084230a7e018428e40cd85860e84162401d84f60072019c1f9027e07d200ec3f30b0600cc31a825f08f611b419d82ef09360e3400e827d098e01ac2bd401d88f6074c12f80c509320a1412b849b04760e64236808f01da024c10c821f044206ec02180450af616042be81010386053412f857b0b1616042be8263097603342518067003a04b40ba40cd893206ec0a680c5022204940b6850f04861a2c19782d0806712f422e86350676161c130826704d2026420f835d06f60e4c1b78491019a094412b836b0aee15fc1c7810100d6113c29e84c9006612fa20fc26108be097c2c58251083d12f631a825f093612641c6823b0b0e0dae19d82610132140c2bb85370966113a11dc1d50bc6094411d836b0ada108c16842858ada0a121f9c5950593097c31e42998afa0fbc1fc868d0d9e16641db843d0a750a16247841b05a1076e0ed80eb045a08420f2c06f03ca0cec0cfc09909d5036e164838e8093012406d828482af15c42c5415585320f4206dc3f3033e12f2048c203040a055c0aa8090804b012406d81c1004904fe09f822a847b08f418844ab88c20ef431f4245804609140e184ab0801152604c85bd02921522321c0690a8115262a485628c7f005c2544611810a1b5227bc4f70cf9052e041814b03ed1316140860281d711fc0b2821e80b303ac02c84c481eb088423f80f489eb13d4227459386a20aa2030c0610b2516de039824d0b65134e11384d28aeb0ff430843f588d60fd2239c4730b6d05a623d81688a670e142ba40db8496036a1fac3f50a6500de02380368a83017c2a0461d80be18722dbc3f50b6d02de23f80b68c7711d43514639848e1a82317c05f0d750cde238833689a311c42684629844e1af228ec47b0da5137e02f851c81571204055438b88f20e2a198c47b09bd084623d8210848711dc19841b588ee090a0b5c1b502d5188e014817e889f040403580b4812b113c04a4617867216522e3c4810ca10d161a2810100d6171c32c41e5839607922fdc3850c750a7616f829c89b31a7c2cc44d3877a136219bc2ef066e1b22219c2ef06720c2217ec13d0c7d01b603684d281570bf4055832c812b10cc04a4037800e00da2fcc24f0af5134e00e80ba81b7070c09585f904fd00ce269803301b5155e14885570c91050e2fd81428bfb076403b81f68b130edc2c440e9876e10b407445dd85ee1a920fdc69b0d5107ce01780c2828716840fd4135844e04d40f981430bf907ce2ee81f2880f101c2cc44b7844e12dc09f82570bbb1b1c2ee45c5803200122dbc1530d21146628c82a28b4f175c0fc45658a4a0a0c2d344bd850617ca234c15308d107a609981e888a3) (q (ReplayFast.packedGroup 6 0x121419a80550c1e0e9a122c3ef040e154c1a8824485e7168c2af84e90b7a160423782f30b220ce41778007090a15cc0dd861f0aa60d6c0dd80070ae611bc242858105fa1ad424641bb86e20e140dd857a85fb0dec1c9861f074e01541038105045a156c02142f38b0219141c085e9091a162c35a8097072619042b9835705e20e9c08280d480b3112c02c86b485e30d5c1c08078857b0d6c34342b186b2167a12cc69307a106be203857c83230af4002418d832206342f640ef84b2160a025c1d9080900ee15083b1050615742af85670292153430584d7066e19bc26883dd009603bc0d782b1007504a62d6860b060e0c3c17882f300e20c1409484a4857b075c0fb4265844e0cc2119c13304960f1a0c5c381091905f624d80dd075105ee0e9847b0772119c09e80a1091a0bf40bd836503820af415c832f060104c6128848e814b074c05240d18ad2157c270860b0c5a05f2023c395065100de24d849704ea0842009c693028a101c2f78012801704c40c58515039a13a427784ff095e13942da809f0342068c34e81470016063401b804704ca12840688232868b08ec2ca433f85ee0de42cf427783a60864233413f84ee04fa0ffc3cf07a20a040918449061d02ae2c7800d86861212004c46b067212142b384d70aba15340a485bd054219bc04e80ab0c32002400640ab88aa07fc055433b86d2119a199c36d08cd048624281210ad10cc60a285fc83f70bd40fd4055874e01541d2432f872a1a22192c395092d026e23a809a81bf11d406f40ed867e03b2190c471064106261fd8188847b0d5411e42a388e20a8a02cc24b00b10c8e1ac8610856b100c1a48023056a11342424321864219cc1514321867a1b2218fc22d09350c760e9822103ed09ae1ac826a86171a4c23340a188f602820a5c22303a6052a184c5f709090bee2368339090a143c2ae814d0292130c34c40cf8912033c119423d8b6208f2118c2310432077423342d788f61aca161c42d09190ace04381b6855f0bd410f846685570d242c742a987021242152c2e306ce0b42151c33d094d0a660978574851b0d1c242428987f211a213ec251092102861ec80a0819b03342cc413f827e16620c2c1850b31045e08b859884f70f642b5406180c2166213bc4ab0b3109ce269859884d7155c2cc40b7816e1662121c2430b3106d60da8598811b02342cc42678a9e1662131c3e70b3109263358598848b10542cc415f82be16620b3c1670b3108ee1528598846b10f42cc4231877a16620b2c1650b3108b623b8598843f11f42cc421988fe1662108c3d9088508361f6859884170fa42cc420987d61662103c3d90b3907d61dd859883d30f6415541e587b210320edc3d9055107061ec840e8377072c12680730cd106e609583f908a50626011868e801b00341594159854612e40ac4027804e06220dbc2f5069e0c4a0d6c5d9065506ae22d849a834f01dc33c41a5843617520cfc42705020f22050c22303a6000c05081b90431057611281dd02ba188c0b441998a5e0b42076c46b07ee0a84076408187120a340404185805e10240c24193868212120c3c0990c8505d61f7859d07d200140af868c82e7092c0f4416d88c20efc11e41638b4a19920abc0990c5d051e21581a305ae0f220a0c325054d03b604c814901da0c840a38322827f11f417a846703ae18fa092c31905f206b2090c1cf0a0213f41018231029a048208dc1cd026609240f1411983a6088413941178a9e090c08c8103846e06dc0cc40f586921a02075c2cb059e10da074c33d0909026e19c82ef04da0c7404d851881bf0c7c18e809d0a1903360b18386818b098433d40bb838615f2057c2f706fe0dba056c1170236085a055c46d05420fdc1f0409f826205f201dc03b0875025e0e782610ac502460de804280df001c2c8406d829a081a035c0690b650166099820880a716f433f404d833e16ca024c39d0c41001e024800704821244247837b0bf21ad2024c00704821552012c4850b82158a010c2fb07360cb200fc3fd090a157c2d6860b0041007601285988023177c2424007803e11ec008806b068e01642ca846d000e013400e837106f6137416883ef087a0f9c24b829f071a14c200ec01f08f6001c026805304de162c02c859508da0bbc008834700d6040406c801d0922123403784970836012412b861f034e06942c18571039a199c2d1801b0abe12141f783df0d190126168835d084e19d4022826f0b1609dc2ca846d05de0d1c23d801100d6040406c801d0166160421b85af07820ed40e9846705fe02bc024857d038609fc283850909c616b426585610c020b5422780bb0caa01b42428097051205cc2888193034101be236838d0726131c21785d1011e1604024806e80a7031412182d0809b007c00380590b2a11b4177834708f60044035810101b200742b6832f070603342cb848d0b020b7403781650092023c2638345071a163c24d83a9081219d41068053009a061a024c0490b5e074c07a406f8afa1a340e1806e80930594075833103a60972012c47b008619d42208498800f01642ca8347002201ac080801d0b320124048848d06e20dec21984dd05a214b41f783f70b3a0fe428584b309aa0edc2be827f089e02ec06f83d10282025c00381450b0200942c1409188f6024424d849704ea15aa048c46d05de) (ReplayFast.packedGroup 6 0x15ec03980690b220d5c2b9402d848200242cb825b04aa16042c58133039a0162005c0090b2e017c0f0800b00f202442d1855f090a154c029800903c2002c03c805f0b2e02442d1855f090a154c34683ef0b5601741c68399072a0e4c2ca82d1011a16440c582df05ba0b1c18c83ad005e00b4072810e812319940b9858b04a61602046c05f09d213c42d181490962157c35586af0c06121414f858f05020fbc17282be80bb002c2d583a500ba0b4416e848c8103125c24d807d8cea09c40de80dc80bb002c2d583a700120b2c02e8591000e15cc03e8437091901f60f08009001601e402f825305fa162c0b1848480bb0b2c02e40798b560cd403e8079074e0e9404082d1011a164402ec6970bba190421b805d01ca03c412980d4811b001c19c85730b2a041431e80910715020616e82e5031609142c740798b5601f419a8399072a0e4c021859505a20ce41a0833d0b2215cc2c780790646062c040823d000a10bc06b846504ba09c40cb823e80fb0cd402a839507261654168834105ce15cc08683ac8017002402f82cf00160674217825300d6162c2c386650b46157c0228485066a062c2c8800706720d0c2b985950b1e01d61ca806d0cea18f2036c10d05d20eaa022c47b07de081c346855304c607d411a816504760232005c2410012165c02f81e10b0204cc0b984e909de168c2de854d0b6a157c005857b04ba011412f85af04e2161c0e5854104060164047814d00da18741f7820703ea08b411a820a80db017c24180510b2a11e41ca8497065610e411a829f0c9501462c3818706720cf42b985910b1e04341c082e9075901162cb805f0c7a090c2ca820707e21214213833903161642005c00b0012165c2c081730b46157c27785b509d205242de81330482017c1c282550b16073402c80510c7a090c2ca8207008a121202cc009066a18742a9805386b60d541764051839a0e14166800900be01442ca8053074e0eb41c6839900b20ba42c7855301d1016612f81cd02de017c33a82eb0086161c15681a902ae15041018573011e00bc061863700ea01f42c8800506721aac088861d07b60562029c25f0216042433a85730ac6161a028c479072a0e9c02a849701e610fc021404586720d042c88573043a067c246400b8012165c2c081730b46157c27785b5095e04cc120805f0afa1a3405d8485013e0cd400d8051008a03641c282550b16002c213848c80a3165c31e82430b2a07a40f285f305460a04162858e808b078412e857d0b0202ec2cb817309de12bc099868d02ee053425685090482097c029823704fe07d411681b5046a099c07f820b09160eb415d8410801300242e8848d091e0dc41c18381070a090416885910af60edc00380730ae601441ad80450672165423c83950c7a028c24b823500b20f441e7813b0b8a014c09b857c80b300242e8848d07060b441c0859106e2123c12083b7070a15ec0398045067216541ca8479092e08d4003857300a20d6c051863d081615f4029819d027601ac2c4858705721a22029c25f03c216042d7851f09ee161a022c05f008a07fa028c59100be163c0aa8343008b0fbc293400983c20e4c1bd861f092212342c082410012162c12e81cd008a00fc02a810b00920cd41d484ed05d211ec2c7849704f61a4c029857d035e13640b282a7088a0142029c12b08061872022c37b07260b2c0228591000e15cc08483a9009b0e9c1ad82ea808b0dec1c980af01c6038429783a905220b62004c37b092209041c982cb04aa15ec004859105ee190411c849b0c7a012423d8595007e161c022857300d204041a0804c808b0d5c15882eb074900261bd84910482187c2c0848d0726001c2b9805304e20c7c24d863d08f616540f485870672002402281b907de0fdc1e6857d0b1e00bc1ad82c480a7001c2b9837b092209542bd839300be00fc02a835b06a6163c153804904be09bc11c858706de072c00485b708c211741f783f709d2014c104404987260b3c18f82110939011600483ef06f612441c980070ae6072c23782550af616dc03984e909e2168c2de84b10abe011412f82710472080c02a836f029a0d6c230845d0282163c2928208808b18f40d58595098a0f4a004c37b09220e4c003857308de00242c582550af616dc2d1855f090a0cd419c80550b2a00c6138863c80130dec248839300d6092c0ce81e108de08bc12e8109074e0cd424285690b9616cc0318261045e01ac12581cb03fa14ac0f1857d024600c42c880070b6e15cc2bd8109070a123402c843107260ea41d3835b06a6163c1758595008a00f409683f7001100c6035819d03c207f41bb83810586124424682d104ba0e4c17b852f0bba01241e5829705220d5c1a5812d0b1e15cc11480310b2a0fdc03641bb87de174412c83d107ae0fdc1db828f0b1d01ae0dd858100d615cc17985910b6e15ec12d8554825b08b4096831e85e70d5c2f483810b161234332805900c61812035c00700d61644322857a80d7093403542ed80de15ca122c3430b2106ee17985950b46157c27884b109d215342de8581039611bc23c83950c7a125c12f8439037a137c2a3808f029a09141b88381070a0e0c1bd85910af60b4435a800700e608d421085730c9e14941a9857d0b1e0cac196829f05da06ec186848305020f7435b83b10b2d09161ca861f048a)))) (q (q (ReplayFast.packedGroup 6 0x54243812080a7075c0f580c0803f013c2d0858f0b2e154c00f848500c615740fb85bd03ae08143418004809f163c25b858100b615ec13285fd0b2e154c09184850aea157c213862500f900be2c380070ae6003c177846d0012160c2c584b5021a041401782650bfa165c09185650aea04b4213839f091900be07f8261039e11b418d80090b06016c2bd82470b4200bc15183210aba15a41c685bd0a160204101861b08be05340df81f7017e05fa017c22d019a118c139401d8b1601242c880070ae6003c2c381cf04c20ce4236831b0012160c25b802f06b6007425a8105009e031c041807703e200140ad818502fe17bc0f481b303620a7416083a30939013e2c5858704c2073c19c846d0636001c2b980090b06023c058820504ca13ec2de851b0aba09b4242838d040e04b200ec35b005e161c0048583057a00740278083011e02c43538005040a01040e386310b7a0fbc294400f8b2a003c1a98479072a18f4005849709da0e0c0de808100860eac07c801d05d50126004858300a615cc12b804880a700242c18357010e17ac2f240498b160e04029858700aa165c02c859506960bd4051804880b311bc02d857b020200242c18341012e026427d85bd099e157405a80f500c6163c2f58355062501561c0848d0b0e02cc2e8839300d6190417b858f0bb201542ca80a5063e03dc0964055869617fa029c0b30012160c0e9838108f612340298467083a016421b853505c2175402a821a80b3014c02c405b80b615cc00385910bce0024077405b80b6089c02e405b80b601fc02ec0090b05016e004858301de050a018c1d303010046008803108e6154427e805d039e016a02ec2c90c9d00c60088031039e18f402e8676806300441ca847901520d4c31e849704be06f425a83ab00620176054801106a60e5431e8479092e06f425a83a707560b6c0a983f902de11bc27c85bd0982157402e83e3090a0ebc14f800d06560d8c2c880a705a20d0c021841b05d207040aa858c80b702a40088353072a18f423c8497037a12d41d5825f02a60fe423781fd006213e42de84c10aba0f8c14f800d06561644053827900d202aa018c3950402023c19581db0062162a027c0c900b6032a008c0a90b2a00242c180110b220d5c1c080870bba1234213844b09b61ad2008c3f908de0ce424280110aba11541d885bd0b2e193c062825f0b1609442f1827d0262013c15240af8922013c2d540a98ae602a40a983f908de02641a080af0a8a170a054c0a9078215cc0b781fd01a6035417680c3055a06240ed8123070216540e082f5069601b407d86b908960e440d6864081ab0fe4237849e81a70d241a3859101870e042ca81790b1d02a62b983f908de02a42ae828d0b2202a42ae857301860d042cb854309d216541d883f907020154036828100c617cc1e18613025e109c2c1858104ae1252061c3f90cb502be2a6855d08de064a054c54d08e6165a02cc11900b2175204dc55d029e052404d40a581da1574151400b872a002a051c3810d5211e41ca85c9056e0e9204fc5d10315024633a821680d301a424d408d84a20aa203ec42b08520ff4141812880f30e341d440738526022c18a406d85ea0d2c189403185d200c2035c355067d01a6036827080bf09a4102401188de0fe4008805d88de0fe42e7405983ba084a02ac34b0d51014e17a82f908ba074c11085a103ee021c0d2405187020d54092863e8007000c2d540498702079a001c48b059e08b4121823504ce125c081811f0006092408e81b5064e0e041804047877e119a022c34b027d00ee199836e80731b0412b81d3044607dc0a2814b027a0014050869304ee0bfc2e8848d022e16a2016c39306f60ea2010c2230149005616a835f01b5003e0108595090202a41128353001e174c2e3816102ca00543308043003a03f40ed8688802b00a408680c8801f16541a98021090202a4112800f002a043410786608043165424080a9044a195c23283530ba60cb40078397021a085200ec02f0c0d00361a582f508f2011a005c47906a618f424b805500fa0e9a004c05f0012165c00582a90b22001c0068573066a0d6c1a9858f0aa61654141848505de15a42af803b0612172c2d6860b00c601cc18382330af60dc42c0806b021200e407384950b0e007406986b4801b00b42bd824d0016002400380730ae600342c0806b0b0e008403a85950672012417e80450d6a16ac24a404980d6161c2c0800b00be12142b484f30b960dc433284950b161ad40ca826f009100862cb805f0b1e154c1a18283090a0c242b484570b9900360038573005a15ec039800b0012165c02f817309e2168c258855f0042163c2a9800c8043017c02884850672165423c83950c7a01b424b81bd0086029c010828480a30fbc103849106e216ac219834504c500b62aa800b8012165c120800b00c600b4028825b070a09542c0858b0266073408d84e909de05242da80530b22001c2b98109074e0e341ca8595067209b430e808f0d1a07cc2a940538b2e17740c583190c660c4c213828105be117417c83c907e20b442a98235052605d2028c02d0016018c12080090b2e07842bd807300d216442b983810bba06dc0c583190626165435a842f05be1174099825d05a2106c16b84990b0e097c13881cb021a014430e83ad05d2154a016c00b005a) (q (ReplayFast.packedGroup 5 0x17d4200403d83a6041a008c2f5002207ea01cc3850af5004e1a08012803711d400d403788ca169a01ac5e1095100ce1ab85f080631174356402f825e0ecc0c781d1024e04540b881a0805b0bdc1ab86a480570d6c015810d0195009e0e28026805305ac21240278346068401a818c8007000c02e402587fe0052005c0890af50026004822b0015007e0eb82128017022c03d800b0009007604980650169006e04e805e802b001c2be401388de0092008c2e105c60c42007c19d01d5002e09c8580801300cc2c04003801201bc2b98591001e095c00580030919002e003800f04ae160405d82510b160784077857b048208b42be848b00161654008801303a6088c05b803f021a066c00a85970d1610dc09782dd00f20bea00ac1d3045a1a4c2e8814b00721a5400281f102ce1832009c00b0b2a0ce4236858b045a161c00985d108620e4c0968041007a0414026817c8027109c0038581017615f42cb868b086e0a6424282dd0b1e15a41ad850b075a03fc30d401186720bbc2368427000e02ec116857d059e0b0c20d844b0d16125c0978485071a15d42ae856905f616f40a484e70b0e05440e280de801f08b4003857d091e12442aa842706e216ac1bd857b085a106c22586b50d16004c24b80bb025e16541c6846d0672137417d8575090a143c038809b0b0d002600483b108d6001c2be83f900de15cc2c8800f04ae160405d812f0aca163c1ad80110b2a07a419c84850512143c0688587029a0ba40e9822308f60242008c35b000e15f403a80130b0e10e4008400f800e15f42478491084e16ac1bd841b0d6a004c30b83f48013164400485870b2e001c2be8011087211ac1fc800f0b1603142de855d090a0ce42ca801388f20c92007c251015d0026003806f0ae6165c0e9814b08f6028400283b902f6112c216833b006d001e00780090b060944003400f801e001e00485830552164400381350ae5003e004858300b615ec2c58247001e089c11081ef03da15cc2c38007020211bc2c8838100da16541a080970132141402a84fb0b7a06fc267855d0172121400d83ef0aa6081c0c1815f00a1003e0048583009216440038573001e0c6c00981d3006205a425a8029034e00c425a81d302d218a423d85a1000a0c740ae8615017a015c1d6802d0b560c0402340138092164400385730b16003c19c846d0012160c0b78587039e098400e858f005e013c2d0801f0026149424281af0d2601840dd8559005a009c02b82ea802700242c185a104c2073c2c882ef067211b4003857300b615ec123855d0abe16f42d682050406023c04e814d00260c841fb80530c5207dc00280630772) (ReplayFast.packedGroup 4 0xee349800680731b2c00340358bae001a019c417000d00c614a8006805f1744003402b885a001a004c0090515009e2188006804b0f34003402187a2001a00cc0070d260f540148294802f001c043826a8023001c0438693080e191c113814504ca0642007c39306f20bdc01d40098782001e00380150062000c00c805d001200842cb83030ae60e04046818b0b16109c007802505ea0d2c00880170079009612781c3025e0ffc0808595006a11b41a084850aba15a42af84b309ce182c033801d028e0f2401782868043000c00dc01b00b9002601880190006017400485730202070c1c0808d0b0e162c28b8639008a1652004c57300260254004401b812a0aa200cc00300ba021c00d838105e2062c2c3803305c2088c01086c500560064012401b8b2e00c4001805d010e00b41ff8381011a062c15482b30066162c21386b5048216541408261039e04bc1e48543003613fc067401b839e093c0e185430a9616f4273801b004d009613a8025053500d60e186cd007d00c601c853900b900ae04386c5044600cc1ab85c5006202b2012c02b0085005e17a834d00e605b401a401380260e04001401380ba07542c5800300ba075c0ec80050baa1484232801703a607242cb834b004a161c2ca8261002500a611682350052083201fc02301ea))) (q (ReplayFast.packedGroup 3 0x11ac02182b5090a0b4c2b484b309c2019c00e8000800f00f40034009802601741e2800b0af207e4249800f004a0c5a000c1130002144c004400f85f200da002c0030022001c10c800f05ee0df4118803f03be01140024011801e00cc02e801700220a9c01485b1001e0044014822d003e00c4043831703320be401a80270031007e007808700760bdc1be8695007e007c0208004805300ec0158028808b02140204033801e00ec1a7821f05ea0abc019805d0096176a007c573031608b401d802f0026003a021c56f0806008c2284007813e001a020c521000d007e00f8006806f00dc003403f8616001a01ec06b000d) (q (ReplayFast.packedGroup 1 0xd4003863303820082003c00106b200e2000c0030ae6000400382aa80030014004801b02020c0c00a81c3000e076c2c7800d0b2a0014150802307f2) (ReplayFast.packedGroup 0 0xc000800500ba021c0168357002a05bc1788381005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 5 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h96 h120 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1362 u28 28),Z2663,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z479,Z1712,(R u121 Z3041 121),Z479⟩,⟨(R u32 Z770 32),(R Z2112 u97 97),Z3596,(R u32 Z770 32)⟩,⟨Z1018,(R u126 (R u112 Z2367 112) 126),(R (R Z4013 u56 56) u120 120),Z1018⟩⟩,⟨⟨Z159,Z1422,(R u101 Z2738 101),Z159⟩,⟨Z522,Z1773,Z3318,Z522⟩,⟨Z859,Z2194,Z3663,Z859⟩,⟨Z1098,(R u112 Z2466 112),Z1098,Z1098⟩⟩,⟨⟨(R u71 Z330 71),Z1500,(R u127 Z2850 127),(R u71 Z330 71)⟩,⟨Z593,Z1866,Z3388,Z593⟩,⟨Z903,(R u60 Z2233 60),Z3763,Z903⟩,⟨(R u32 Z1184 32),Z2541,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z431 65),(R u32 Z1554 32),(R u121 Z2942 121),(R u65 Z431 65)⟩,⟨Z681,(R u101 Z1937 101),Z3515,Z681⟩,⟨Z948,(R u37 Z2285 37),Z3860,Z948⟩,⟨Z1288,Z2618,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1366 u28 28),Z2683,(R u1 Z37 1)⟩,⟨Z485,(R Z1735 u33 33),(R u57 Z3124 57),Z485⟩,⟨(R u112 Z797 112),(R Z2140 u58 58),Z3616,(R u112 Z797 112)⟩,⟨Z1022,Z2373,Z4057,Z1022⟩⟩,⟨⟨Z184,(R (R Z1443 u96 96) u124 124),Z2760,Z184⟩,⟨Z529,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3327,Z529⟩,⟨Z871,Z2217,Z3712,Z871⟩,⟨Z1129,(R (R u112 Z2485 112) u128 128),Z1129,Z1129⟩⟩,⟨⟨(R u7 Z340 7),Z1505,(R u57 Z2921 57),(R u7 Z340 7)⟩,⟨Z597,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3433,Z597⟩,⟨Z909,(R u60 Z2243 60),Z3782,Z909⟩,⟨Z1235,(R Z2567 u58 58),Z1235,Z1235⟩⟩,⟨⟨Z452,(R u32 Z1559 32),Z2999,Z452⟩,⟨Z704,(R u112 Z2055 112),Z3563,Z704⟩,⟨Z961,(R u101 Z2313 101),Z3864,Z961⟩,⟨(R (R Z1314 u28 28) u58 58),Z2642,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1379,(R (R Z2699 u120 120) u124 124),(R u65 Z64 65)⟩,⟨Z496,Z1752,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z496⟩,⟨Z811,(R Z2164 u122 122),Z3635,Z811⟩,⟨Z1032,(R u112 Z2409 112),(R (R Z4136 u56 56) u120 120),Z1032⟩⟩,⟨⟨(R Z189 u67 67),Z1469,(R u126 Z2796 126),(R Z189 u67 67)⟩,⟨(R Z545 u67 67),Z1839,Z3337,(R Z545 u67 67)⟩,⟨Z879,Z2221,Z3718,Z879⟩,⟨(R u71 Z1163 71),(R u57 Z2490 57),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u126 Z1533 126),(R u57 Z2925 57),(R u71 Z367 71)⟩,⟨Z615,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3439,Z615⟩,⟨Z922,(R u112 Z2254 112),Z3792,Z922⟩,⟨(R u57 Z1253 57),(R Z2589 u122 122),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨Z458,(R u127 Z1594 127),(R u57 Z3013 57),Z458⟩,⟨(R u71 Z733 71),(R u57 Z2070 57),Z3569,(R u71 Z733 71)⟩,⟨Z977,Z2329,Z3881,Z977⟩,⟨Z1331,(R u60 Z2649 60),Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1390,(R u37 Z2719 37),(R u65 Z71 65)⟩,⟨Z503,(R Z1760 u97 97),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z503⟩,⟨(R u65 Z843 65),(R Z2169 u122 122),Z3651,(R u65 Z843 65)⟩,⟨(R Z1070 u69 69),(R u127 (R u112 Z2418 112) 127),(R (R Z4158 u56 56) u120 120),(R Z1070 u69 69)⟩⟩,⟨⟨Z287,Z1476,Z2806,Z287⟩,⟨(R Z571 u28 28),Z1847,Z3382,(R Z571 u28 28)⟩,⟨Z895,(R u60 Z2226 60),Z3746,Z895⟩,⟨(R u71 Z1172 71),(R u121 Z2523 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z1545 126),(R (R u57 Z2929 57) u58 58),(R u1 Z398 1)⟩,⟨Z652,(R u101 Z1932 101),Z3505,Z652⟩,⟨(R Z940 u3 3),Z2264,Z3833,(R Z940 u3 3)⟩,⟨(R u121 Z1271 121),Z2594,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z470,(R Z1600 u96 96),(R u127 (R u121 Z3037 121) 127),Z470⟩,⟨(R u71 Z748 71),(R u121 Z2100 121),Z3577,(R u71 Z748 71)⟩,⟨(R Z994 u28 28),(R u112 Z2356 112),Z3972,(R Z994 u28 28)⟩,⟨(R Z1339 u122 122),(R u60 Z2656 60),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1363 u28 28),(R u60 Z2667 60),(R u65 Z31 65)⟩,⟨Z480,Z1726,(R u64 (R u60 Z3069 60) 64),Z480⟩,⟨(R u112 Z788 112),Z2117,Z3613,(R u112 Z788 112)⟩,⟨Z1019,(R u126 (R u112 Z2369 112) 126),(R (R Z4030 u56 56) u120 120),Z1019⟩⟩,⟨⟨Z161,Z1423,(R u101 Z2742 101),Z161⟩,⟨Z523,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3319,Z523⟩,⟨Z864,Z2195,Z3665,Z864⟩,⟨Z1102,(R u112 Z2470 112),Z1102,Z1102⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u32 Z1501 32),(R (R Z2855 u103 103) u120 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z594,Z1867,Z3425,Z594⟩,⟨Z904,(R u60 Z2237 60),Z3775,Z904⟩,⟨(R u32 Z1193 32),(R Z2562 u58 58),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨Z440,(R u32 Z1555 32),(R u121 Z2943 121),Z440⟩,⟨Z684,(R u101 Z1939 101),Z3528,Z684⟩,⟨Z950,(R u101 Z2304 101),Z3861,Z950⟩,⟨(R (R Z1310 u28 28) u58 58),Z2619,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1368,Z2689,(R u1 Z39 1)⟩,⟨Z486,(R Z1737 u33 33),(R u126 Z3204 126),Z486⟩,⟨(R u112 Z799 112),(R Z2141 u58 58),Z3619,(R u112 Z799 112)⟩,⟨Z1023,(R u126 Z2374 126),(R (R Z4061 u56 56) u120 120),Z1023⟩⟩,⟨⟨Z185,(R (R Z1445 u96 96) u124 124),Z2772,Z185⟩,⟨Z535,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3331,Z535⟩,⟨Z875,Z2218,Z3713,Z875⟩,⟨(R u7 Z1135 7),(R (R u112 Z2486 112) u128 128),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u32 Z1511 32),(R u57 Z2922 57),(R u7 Z341 7)⟩,⟨Z598,(R u101 Z1891 101),Z3434,Z598⟩,⟨Z910,(R u112 Z2250 112),Z3783,Z910⟩,⟨(R u57 Z1239 57),Z2579,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z453,Z1564,(R u60 (R u57 Z3001 57) 60),Z453⟩,⟨(R u7 Z716 7),(R (R Z2060 u103 103) u120 120),Z3564,(R u7 Z716 7)⟩,⟨(R Z964 u67 67),(R u101 Z2317 101),Z3866,(R Z964 u67 67)⟩,⟨Z1320,Z2644,Z1320,Z1320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1384,Z2700,(R u65 Z65 65)⟩,⟨Z497,Z1753,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z497⟩,⟨(R u1 Z814 1),(R Z2166 u122 122),Z3641,(R u1 Z814 1)⟩,⟨Z1038,(R u127 (R u112 Z2411 112) 127),Z4142,Z1038⟩⟩,⟨⟨Z261,Z1470,(R u126 Z2797 126),Z261⟩,⟨Z546,Z1842,Z3339,Z546⟩,⟨Z882,Z2222,Z3721,Z882⟩,⟨(R u71 Z1165 71),(R u57 Z2497 57),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u126 Z1535 126),(R u57 Z2926 57),(R u71 Z368 71)⟩,⟨Z629,(R u37 Z1906 37),Z3452,Z629⟩,⟨Z926,(R u112 Z2256 112),Z3823,Z926⟩,⟨(R u121 Z1265 121),(R Z2591 u122 122),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z459,(R u127 Z1595 127),(R u57 Z3014 57),Z459⟩,⟨(R u71 Z739 71),(R u57 Z2074 57),Z3570,(R u71 Z739 71)⟩,⟨Z986,Z2336,(R (R Z3956 u56 56) u120 120),Z986⟩,⟨(R Z1336 u122 122),Z2650,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z1391,(R u101 Z2729 101),Z141⟩,⟨Z509,(R Z1761 u97 97),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z509⟩,⟨(R u65 Z845 65),Z2170,Z3656,(R u65 Z845 65)⟩,⟨(R Z1073 u69 69),(R u127 Z2420 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1495 u125 125),(R (R (R Z2830 u39 39) u56 56) u63 63),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z572 u28 28),Z1850,Z3384,(R Z572 u28 28)⟩,⟨Z897,Z2227,Z3752,Z897⟩,⟨(R u71 Z1174 71),(R u121 Z2525 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u126 Z1546 126),(R u121 Z2936 121),(R u65 Z415 65)⟩,⟨Z673,(R u101 Z1933 101),Z3509,Z673⟩,⟨Z944,(R u112 Z2267 112),Z3854,Z944⟩,⟨(R u121 Z1274 121),Z2604,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z476,(R u64 (R u32 Z1610 32) 64),(R u127 (R u121 Z3038 121) 127),Z476⟩,⟨(R u71 Z749 71),(R u121 Z2102 121),Z3578,(R u71 Z749 71)⟩,⟨(R Z995 u28 28),(R u126 (R u112 Z2358 112) 126),(R (R Z3976 u56 56) u120 120),(R Z995 u28 28)⟩,⟨(R Z1340 u122 122),Z2657,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1364 u28 28),Z2676,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z481,Z1732,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z481⟩,⟨(R u112 Z791 112),Z2126,Z3614,(R u112 Z791 112)⟩,⟨Z1020,(R u126 (R u112 Z2371 112) 126),Z4042,Z1020⟩⟩,⟨⟨(R Z164 u3 3),Z1428,(R Z2748 u125 125),(R Z164 u3 3)⟩,⟨Z525,Z1799,Z3321,Z525⟩,⟨Z865,Z2198,Z3666,Z865⟩,⟨Z1117,(R (R u112 Z2482 112) u128 128),Z1117,Z1117⟩⟩,⟨⟨Z334,(R u32 Z1502 32),(R u57 Z2919 57),Z334⟩,⟨Z595,Z1868,Z3427,Z595⟩,⟨Z905,Z2238,Z3776,Z905⟩,⟨Z1194,(R Z2563 u58 58),Z1194,Z1194⟩⟩,⟨⟨Z441,(R u32 Z1556 32),(R u121 Z2944 121),Z441⟩,⟨Z690,(R u112 Z2048 112),Z3531,Z690⟩,⟨Z952,(R u101 Z2307 101),Z3862,Z952⟩,⟨(R (R Z1311 u28 28) u58 58),Z2632,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1373,(R (R Z2695 u120 120) u124 124),(R u1 Z44 1)⟩,⟨Z487,Z1749,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z487⟩,⟨(R u112 Z802 112),(R Z2142 u58 58),Z3620,(R u112 Z802 112)⟩,⟨Z1025,Z2382,Z4108,Z1025⟩⟩,⟨⟨Z186,(R (R Z1446 u96 96) u124 124),(R u126 Z2784 126),Z186⟩,⟨(R Z540 u67 67),Z1818,Z3333,(R Z540 u67 67)⟩,⟨Z876,Z2219,Z3715,Z876⟩,⟨(R u7 Z1139 7),(R (R u112 Z2487 112) u128 128),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u32 Z1512 32),(R u57 Z2923 57),(R u71 Z365 71)⟩,⟨Z599,(R u101 Z1892 101),Z3436,Z599⟩,⟨Z917,Z2251,Z3784,Z917⟩,⟨(R u57 Z1242 57),Z2586,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z455,Z1590,(R u60 (R u57 Z3002 57) 60),Z455⟩,⟨(R u7 Z722 7),Z2064,Z3566,(R u7 Z722 7)⟩,⟨(R Z966 u67 67),(R u101 Z2320 101),Z3868,(R Z966 u67 67)⟩,⟨Z1325,Z2646,Z1325,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1388,(R u37 Z2703 37),(R u65 Z69 65)⟩,⟨Z499,Z1755,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z499⟩,⟨Z833,(R Z2167 u122 122),Z3645,Z833⟩,⟨Z1051,(R u127 (R u112 Z2414 112) 127),(R (R Z4143 u56 56) u120 120),Z1051⟩⟩,⟨⟨Z267,Z1474,(R u126 Z2799 126),Z267⟩,⟨(R Z569 u28 28),Z1843,Z3351,(R Z569 u28 28)⟩,⟨Z892,Z2223,Z3722,Z892⟩,⟨(R u71 Z1167 71),(R u121 Z2516 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u126 Z1536 126),(R u57 Z2927 57),(R u71 Z369 71)⟩,⟨(R Z646 u69 69),(R u37 Z1910 37),Z3458,(R Z646 u69 69)⟩,⟨Z932,(R u112 Z2260 112),Z3824,Z932⟩,⟨(R u121 Z1268 121),(R Z2592 u122 122),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z467,(R u127 Z1597 127),(R u57 Z3015 57),Z467⟩,⟨(R u71 Z742 71),(R u121 Z2093 121),Z3572,(R u71 Z742 71)⟩,⟨(R Z991 u28 28),Z2347,Z3963,(R Z991 u28 28)⟩,⟨(R Z1337 u122 122),Z2651,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨Z155,Z1392,(R u101 Z2732 101),Z155⟩,⟨Z512,(R Z1763 u97 97),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z512⟩,⟨(R u65 Z849 65),Z2191,Z3658,(R u65 Z849 65)⟩,⟨Z1076,(R u127 Z2424 127),Z1076,Z1076⟩⟩,⟨⟨(R u71 Z320 71),(R Z1496 u125 125),(R u127 Z2843 127),(R u71 Z320 71)⟩,⟨Z576,Z1858,Z3385,Z576⟩,⟨Z899,(R u60 Z2231 60),Z3754,Z899⟩,⟨(R u71 Z1175 71),(R u121 Z2529 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1547 u96 96),(R u121 Z2937 121),(R u65 Z418 65)⟩,⟨Z675,(R u101 Z1934 101),Z3510,Z675⟩,⟨Z945,Z2276,Z3858,Z945⟩,⟨(R u121 Z1276 121),Z2615,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z477,(R u64 (R u32 Z1616 32) 64),(R u121 Z3039 121),Z477⟩,⟨(R u71 Z751 71),(R u121 Z2106 121),Z3579,(R u71 Z751 71)⟩,⟨(R Z996 u28 28),(R u126 Z2361 126),(R (R Z3995 u56 56) u120 120),(R Z996 u28 28)⟩,⟨Z1341,(R u60 Z2661 60),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1365 u28 28),Z2677,(R u1 Z36 1)⟩,⟨Z482,(R Z1734 u33 33),(R u57 Z3123 57),Z482⟩,⟨Z795,(R Z2138 u58 58),Z3615,Z795⟩,⟨Z1021,(R u126 Z2372 126),(R (R Z4046 u56 56) u120 120),Z1021⟩⟩,⟨⟨Z181,Z1434,Z2753,Z181⟩,⟨Z526,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3324,Z526⟩,⟨Z868,Z2207,Z3708,Z868⟩,⟨Z1120,(R (R u112 Z2484 112) u128 128),Z1120,Z1120⟩⟩,⟨⟨(R u7 Z335 7),(R u32 Z1503 32),(R u57 Z2920 57),(R u7 Z335 7)⟩,⟨Z596,Z1870,Z3432,Z596⟩,⟨Z906,(R u60 Z2239 60),Z3780,Z906⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z2565 u58 58),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z451,(R u32 Z1558 32),(R (R (R u121 Z2945 121) u122 122) u125 125),Z451⟩,⟨Z701,(R u112 Z2052 112),Z3534,Z701⟩,⟨Z958,(R u101 Z2311 101),Z3863,Z958⟩,⟨(R (R Z1312 u28 28) u58 58),Z2641,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1378,(R (R Z2698 u120 120) u124 124),(R u65 Z63 65)⟩,⟨Z493,Z1750,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),Z493⟩,⟨(R Z805 u96 96),(R Z2143 u58 58),Z3632,(R Z805 u96 96)⟩,⟨Z1028,(R (R (R Z2406 u39 39) u48 48) u63 63),(R (R Z4110 u56 56) u120 120),Z1028⟩⟩,⟨⟨Z187,Z1447,(R u126 Z2788 126),Z187⟩,⟨(R Z541 u67 67),Z1822,Z3335,(R Z541 u67 67)⟩,⟨Z877,Z2220,Z3716,Z877⟩,⟨(R u7 Z1148 7),Z2488,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z366 71),(R u32 Z1514 32),(R u57 Z2924 57),(R u71 Z366 71)⟩,⟨Z609,(R u101 Z1901 101),Z3437,Z609⟩,⟨Z919,Z2253,Z3789,Z919⟩,⟨(R u57 Z1248 57),(R Z2588 u122 122),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z456,(R u127 Z1592 127),(R u60 (R u57 Z3003 57) 60),Z456⟩,⟨(R u7 Z723 7),(R u57 Z2067 57),Z3568,(R u7 Z723 7)⟩,⟨Z970,(R Z2325 u125 125),Z3875,Z970⟩,⟨Z1326,Z2647,Z1326,Z1326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1389,(R u37 Z2712 37),(R u65 Z70 65)⟩,⟨Z500,Z1758,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z500⟩,⟨(R u65 Z840 65),(R Z2168 u122 122),Z3649,(R u65 Z840 65)⟩,⟨Z1060,(R u112 Z2415 112),(R (R Z4154 u56 56) u120 120),Z1060⟩⟩,⟨⟨(R Z269 u5 5),Z1475,(R Z2802 u120 120),(R Z269 u5 5)⟩,⟨(R Z570 u28 28),Z1845,Z3372,(R Z570 u28 28)⟩,⟨Z894,Z2225,Z3724,Z894⟩,⟨(R u71 Z1169 71),(R u121 Z2519 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u126 Z1544 126),(R u57 Z2928 57),(R u71 Z370 71)⟩,⟨(R Z647 u69 69),(R u37 Z1912 37),Z3477,(R Z647 u69 69)⟩,⟨Z935,(R u112 Z2262 112),Z3830,Z935⟩,⟨(R u121 Z1270 121),(R Z2593 u122 122),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z469,(R u127 Z1598 127),(R u127 (R u121 Z3036 121) 127),Z469⟩,⟨(R u71 Z745 71),(R u121 Z2096 121),Z3574,(R u71 Z745 71)⟩,⟨(R Z992 u28 28),(R (R Z2353 u48 48) u62 62),Z3964,(R Z992 u28 28)⟩,⟨(R Z1338 u122 122),(R u60 Z2655 60),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨Z156,Z1393,(R u101 Z2736 101),Z156⟩,⟨(R Z519 u3 3),Z1765,Z3317,(R Z519 u3 3)⟩,⟨(R u65 Z854 65),Z2193,Z3661,(R u65 Z854 65)⟩,⟨Z1089,(R u112 Z2465 112),Z1089,Z1089⟩⟩,⟨⟨(R u71 Z321 71),(R Z1499 u125 125),(R u127 Z2847 127),(R u71 Z321 71)⟩,⟨Z583,Z1865,Z3386,Z583⟩,⟨Z901,Z2232,Z3756,Z901⟩,⟨Z1182,(R u121 Z2532 121),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z424 65),Z1553,(R u121 Z2938 121),(R u65 Z424 65)⟩,⟨Z678,(R u101 Z1936 101),Z3512,Z678⟩,⟨Z947,(R u37 Z2278 37),Z3859,Z947⟩,⟨(R u121 Z1277 121),Z2616,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z478,(R u32 (R Z1627 u28 28) 32),(R u121 Z3040 121),Z478⟩,⟨Z758,(R u121 Z2109 121),Z3589,Z758⟩,⟨Z1017,Z2362,Z4001,Z1017⟩,⟨Z1355,(R u60 Z2662 60),Z1355,Z1355⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478454 ok2478454)
