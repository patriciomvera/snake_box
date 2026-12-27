import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2202838 : Store4 := (node (node (node (node (node (lf 155653) (lf 29139809902597) (lf 119310502125705) (lf 3424567)) (node (lf 5436219409) (lf 1351112876781502476) (lf 1827037) (lf 3506533)) (node (lf 118209782161559) (lf 12282290327) (lf 7047028777) (lf 118209782161559)) (node (lf 6375596055) (lf 140200686117047) (lf 3326211) (lf 6375596055))) (node (node (lf 11074084997) (lf 56628540153895) (lf 5167947789) (lf 3522881)) (node (lf 29138736029715) (lf 12819226791) (lf 1826911) (lf 3391859)) (node (lf 101715631349909) (lf 94905178124558541550665770) (lf 17114718383) (lf 101715631349909)) (node (lf 53330676293663) (lf 35738356162593) (lf 3293455) (lf 53330676293663))) (node (node (lf 40134926016521) (lf 57727112241189) (lf 46734814781461) (lf 3440973)) (node (lf 86321931657363) (lf 12953460881) (lf 12987084341976316379168) (lf 98966247473176)) (node (lf 10404224882845128286226) (lf 4094124061) (lf 2089191) (lf 10404224882845128286226)) (node (lf 88521223381137) (lf 869299194305052832) (lf 3391773) (lf 88521223381137))) (node (node (lf 1946263557) (lf 8560118009301034123400) (lf 1540282755446259734) (lf 3490135)) (node (lf 7822230220957683957892) (lf 1387141674136010772) (lf 1603338648525766692) (lf 117659824472116)) (node (lf 85837127663780156267462668) (lf 69823350956091) (lf 14093889002893577404510) (lf 85837127663780156267462668)) (node (lf 6644097059) (lf 179227241021511) (lf 3457321) (lf 6644097059)))) (node (node (node (lf 1335429) (lf 434213) (lf 128107668906121) (lf 3359035)) (node (lf 11879587985) (lf 4228259887) (lf 1810525) (lf 3424615)) (node (lf 1253401) (lf 101717107974297) (lf 15638012073) (lf 1253401)) (node (lf 10805829783) (lf 105015911309471) (lf 3449251) (lf 10805829783))) (node (node (lf 13221601413) (lf 10846928735012546469922) (lf 53331750395921) (lf 3342663)) (node (lf 46732801122323) (lf 4362477615) (lf 69825364418591) (lf 3449251)) (node (lf 119309428072601) (lf 105016045559963) (lf 1958065) (lf 119309428072601)) (node (lf 53328528777233) (lf 11806208975238779502624) (lf 3211543) (lf 53328528777233))) (node (node (lf 9740205152083120300036) (lf 10920940892388331929636) (lf 1531270608053633044) (lf 3227987)) (node (lf 117110136283283) (lf 3557187603) (lf 1013431976714764496) (lf 116558433779736)) (node (lf 102814874558611) (lf 4094074909) (lf 1892535) (lf 102814874558611)) (node (lf 123705863938193) (lf 5167980613) (lf 3490079) (lf 123705863938193))) (node (node (lf 253969) (lf 3959775267) (lf 119311441764505) (lf 3342687)) (node (lf 30238650343447) (lf 103366442524820) (lf 61029942616103) (lf 1490998)) (node (lf 103914386186389) (lf 69823350956063) (lf 14093884496544365527102) (lf 103914386186389)) (node (lf 11476983971) (lf 1646665) (lf 3440941) (lf 11476983971)))) (node (node (node (lf 872488965) (lf 99517145063557) (lf 8560262138234951729288) (lf 3506491)) (node (lf 1812127763) (lf 7449468967) (lf 51132995575837) (lf 3391851)) (node (lf 1261025489527685128) (lf 106115288703145) (lf 13355992209000575549482) (lf 1261025489527685128)) (node (lf 12819095707) (lf 140200551833775) (lf 3547567) (lf 12819095707))) (node (node (lf 1122313) (lf 100616656707747) (lf 15101206729) (lf 3457353)) (node (lf 29138736029701) (lf 4362477585) (lf 17114587351) (lf 3359103)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 130857454665904) (lf 7969822190145161576596)) (node (lf 53330676293657) (lf 11806492703664705503264) (lf 3375385) (lf 53330676293657))) (node (node (lf 92919001391241) (lf 97318121824421) (lf 120960776315028) (lf 3424597)) (node (lf 99516071190661) (lf 3959840803) (lf 843875) (lf 105563585773596)) (node (lf 1286173) (lf 12685107357) (lf 8255266875) (lf 1286173)) (node (lf 123708011454609) (lf 46734412128261) (lf 3211559) (lf 123708011454609))) (node (node (lf 1433745) (lf 12483674283) (lf 123709622493385) (lf 3473761)) (node (lf 47832447049751) (lf 1499191) (lf 13208337187768711561254) (lf 1572928)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 211114890608736) (lf 8117414157133615939732)) (node (lf 29139809902627) (lf 12101532526851584983048) (lf 3375413) (lf 29139809902627)))) (node (node (node (lf 2483200005) (lf 30239321546787) (lf 5436448837) (lf 3408193)) (node (lf 10403111059) (lf 11879702695) (lf 1810589) (lf 3285391)) (node (lf 119307280507029) (lf 864792845495992488) (lf 69826438291503) (lf 119307280507029)) (node (lf 1318945) (lf 9371810785588483047582) (lf 3162383) (lf 1318945))) (node (node (lf 22541666164741) (lf 100617059360931) (lf 5704933395) (lf 3244363)) (node (lf 46731190509573) (lf 12953460911) (lf 53332690051105) (lf 3473791)) (node (lf 1269787) (lf 4362575931) (lf 811091) (lf 1269787)) (node (lf 123705863954589) (lf 106115557171377) (lf 3522841) (lf 123705863954589))) (node (node (lf 756688309946753156) (lf 97318121808009) (lf 1761367) (lf 3359063)) (node (lf 117110136348821) (lf 1387141674136125476) (lf 6913024035) (lf 100067638165556)) (node (lf 15944730714125) (lf 12685058205) (lf 70927023824959) (lf 15944730714125)) (node (lf 1335331) (lf 14228693124) (lf 3326247) (lf 1335331))) (node (node (lf 5435957261) (lf 3288637453) (lf 1008925627905638600) (lf 3375461)) (node (lf 87421443301523) (lf 1396149973036613654) (lf 1908841) (lf 1835104)) (node (lf 4228128799) (lf 106115691405471) (lf 3227907) (lf 4228128799)) (node (lf 3557072931) (lf 119310502125765) (lf 3506485) (lf 3557072931))))) (node (node (node (node (lf 286725) (lf 3557105701) (lf 128107668906181) (lf 3473719)) (node (lf 82209907429036952849055752) (lf 1433647) (lf 1810587) (lf 3539301)) (node (lf 100615985488019) (lf 855785096552431766) (lf 15638257865) (lf 100615985488019)) (node (lf 6375858207) (lf 140200686117039) (lf 3350935) (lf 6375858207))) (node (node (lf 13221568645) (lf 30239724199971) (lf 12249052440094493409292) (lf 3547567)) (node (lf 46730922074131) (lf 16040583343) (lf 69825498701911) (lf 3424627)) (node (lf 119307280490633) (lf 94905178124558541550665754) (lf 139654017630382) (lf 119307280490633)) (node (lf 35736342732825) (lf 70922862583857) (lf 3326223) (lf 35736342732825))) (node (node (lf 40134926082057) (lf 57727649128487) (lf 51132995510293) (lf 3457357)) (node (lf 99516071190675) (lf 3691421747) (lf 123709890961617) (lf 102264782405656)) (node (lf 1270031589472165906) (lf 4362575925) (lf 2089175) (lf 1270031589472165906)) (node (lf 106113677893785) (lf 869299194036617376) (lf 3440925) (lf 106113677893785))) (node (node (lf 5167620109) (lf 8560118009301034107016) (lf 999917878962077846) (lf 3539287)) (node (lf 1237015) (lf 103916265447573) (lf 195719646969892) (lf 1474612)) (node (lf 85837127663781805736230924) (lf 35738356211743) (lf 14093889002893577404478) (lf 85837127663781805736230924)) (node (lf 87650737709102135901454371) (lf 127008023060679) (lf 3522857) (lf 87650737709102135901454371)))) (node (node (node (lf 1335443) (lf 303109) (lf 8560262142083443769540) (lf 3391803)) (node (lf 7674638256168252833928) (lf 7449485359) (lf 53332555767885) (lf 3457383)) (node (lf 10330320810210796666888) (lf 106115288719529) (lf 128108541313192) (lf 10330320810210796666888)) (node (lf 12819112095) (lf 140200551866551) (lf 3482023) (lf 12819112095))) (node (node (lf 11074183301) (lf 10847144907794660253730) (lf 53331750363153) (lf 3375433)) (node (lf 15944596496389) (lf 35737416622121) (lf 1576312652513853470) (lf 3187075)) (node (lf 119309428007049) (lf 104466222637226) (lf 1908945) (lf 119309428007049)) (node (lf 53330676293661) (lf 11806492703664705601584) (lf 3227927) (lf 53330676293661))) (node (node (lf 92919001325701) (lf 89464347790445215167578120) (lf 12544200348022960848916) (lf 3277139)) (node (lf 86321931657349) (lf 3959873587) (lf 1013431976714764448) (lf 123155503644696)) (node (lf 12550643867) (lf 106115557187765) (lf 1761463) (lf 12550643867)) (node (lf 106113677861009) (lf 5704851525) (lf 3522847) (lf 106113677861009))) (node (node (lf 385055) (lf 7181131819) (lf 123709622509769) (lf 3375457)) (node (lf 47830836387863) (lf 101167217803412) (lf 61029808136231) (lf 1523770)) (node (lf 103914654638229) (lf 34638576148527) (lf 17114718399) (lf 103914654638229)) (node (lf 93469629776035) (lf 44535120453641) (lf 3457325) (lf 93469629776035)))) (node (node (node (lf 1409359877) (lf 92370051022980) (lf 8560262142083443769480) (lf 3522875)) (node (lf 5570224147) (lf 7449600047) (lf 1567305453124812828) (lf 3539307)) (node (lf 1261025489527668744) (lf 106115288703129) (lf 1957999) (lf 1261025489527668744)) (node (lf 12819095703) (lf 140200551833759) (lf 3383707) (lf 12819095703))) (node (node (lf 13745036271621) (lf 127004935774371) (lf 14027399313) (lf 3490121)) (node (lf 46730922074117) (lf 35737416572945) (lf 17114587295) (lf 3383707)) (node (lf 7969822186296669536392) (lf 104466155389082) (lf 1007715) (lf 7969822186296669536392)) (node (lf 53330676293649) (lf 11806492703664571285536) (lf 3408153) (lf 53330676293649))) (node (node (lf 110511187435657) (lf 92919941079177) (lf 118761551593620) (lf 3473749)) (node (lf 117108257235077) (lf 3959840787) (lf 876643) (lf 1277980)) (node (lf 18143888236565) (lf 106115557138589) (lf 1810621) (lf 18143888236565)) (node (lf 7084274890716363292816) (lf 5704818693) (lf 3227943) (lf 7084274890716363292816))) (node (node (lf 1433759) (lf 102266259726498) (lf 123709622493337) (lf 3490145)) (node (lf 10256632915856673923090) (lf 1396149973036711974) (lf 13208364209366475784230) (lf 1638472)) (node (lf 8117414157133615939724) (lf 69823216672815) (lf 3162371) (lf 8117414157133615939724)) (node (lf 2751766563) (lf 12101532530700077023240) (lf 3391797) (lf 2751766563)))) (node (node (node (lf 4630814725) (lf 56627600613411) (lf 6241787981) (lf 3440961)) (node (lf 84672462880915) (lf 12819243183) (lf 15101305045) (lf 3342703)) (node (lf 88520954929289) (lf 864792845495992472) (lf 1648378493627318318) (lf 88520954929289)) (node (lf 18144022470681) (lf 9371806279240076607646) (lf 3211535) (lf 18144022470681))) (node (node (lf 40133852209157) (lf 819750800968704162) (lf 5839151123) (lf 3260747)) (node (lf 46732801187861) (lf 106114751733905) (lf 12986944728738600452128) (lf 3506559)) (node (lf 17044376608787) (lf 35738222026781) (lf 811059) (lf 17044376608787)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 3195163) (lf 106113677910169))) (node (node (lf 900803498022609028) (lf 6789194545579406164104) (lf 1540282755446358086) (lf 3408215)) (node (lf 117110136283269) (lf 1387141674136125460) (lf 7047241797) (lf 102266661453876)) (node (lf 51129237069845) (lf 864795044787683484) (lf 70927023726687) (lf 51129237069845)) (node (lf 2617548835) (lf 1630279) (lf 3375401) (lf 2617548835))) (node (node (lf 2214731785) (lf 1351112876781551652) (lf 1008925627905638552) (lf 3391845)) (node (lf 100615582834835) (lf 11437260579116744491030) (lf 7047274569) (lf 1884262)) (node (lf 6375612447) (lf 140200686117051) (lf 3252619) (lf 6375612447)) (node (lf 3557105701) (lf 110514274869385) (lf 3522869) (lf 3557105701))))) (node (node (node (node (lf 141839281831940) (lf 2751766533) (lf 119310502109321) (lf 3506487)) (node (lf 10805715081) (lf 3288719403) (lf 1826971) (lf 3359079)) (node (lf 963857191877664914) (lf 106115288719541) (lf 15638257833) (lf 963857191877664914)) (node (lf 86441664369572614550798358) (lf 140200686117023) (lf 3416479) (lf 86441664369572614550798358))) (node (node (lf 10000375941) (lf 56628540137507) (lf 1712209) (lf 3211591)) (node (lf 29139004465171) (lf 1450033) (lf 53332690001951) (lf 3539315)) (node (lf 119309428007061) (lf 94905178124558541550600218) (lf 1958121) (lf 119309428007061)) (node (lf 53328528777241) (lf 70922862583841) (lf 3457297) (lf 53328528777241))) (node (node (lf 9740061028098951421956) (lf 57727112241161) (lf 1531274456545771588) (lf 3178833)) (node (lf 117108257235091) (lf 3959857203) (lf 123709890961569) (lf 105563317338136)) (node (lf 1270046982769172498) (lf 35738221977629) (lf 2089143) (lf 1270046982769172498)) (node (lf 123705863938201) (lf 869298094524989600) (lf 3490077) (lf 123705863938201))) (node (node (lf 9664831620) (lf 1400875) (lf 123709622509781) (lf 3277149)) (node (lf 30238247673875) (lf 103915996881045) (lf 195720049623076) (lf 102266795671606)) (node (lf 103914654638235) (lf 69823350956087) (lf 14093889002893577273406) (lf 103914654638235)) (node (lf 11208532131) (lf 14362935495) (lf 3375405) (lf 11208532131)))) (node (node (node (lf 10872832132) (lf 3557072901) (lf 7969930299079227113608) (lf 3440955)) (node (lf 1812111379) (lf 7449468971) (lf 53332555767837) (lf 3506535)) (node (lf 1261025489527685140) (lf 106115288719513) (lf 7449960547) (lf 1261025489527685140)) (node (lf 14966595743) (lf 140200551866543) (lf 3514795) (lf 14966595743))) (node (node (lf 13221666949) (lf 10847144912193109418018) (lf 1513254010118275088) (lf 3408201)) (node (lf 29139004497941) (lf 4362477609) (lf 15101321431) (lf 3219847)) (node (lf 6789122479188201341064) (lf 104466222637210) (lf 1908913) (lf 6789122479188201341064)) (node (lf 35736342700049) (lf 11806492703664705601568) (lf 3277079) (lf 35736342700049))) (node (node (lf 110511187370117) (lf 10920940888539839889416) (lf 1531274456545656852) (lf 3375445)) (node (lf 99516339658901) (lf 3691405347) (lf 1013431976714698912) (lf 1245208)) (node (lf 12550627475) (lf 12953559227) (lf 8523833451) (lf 12550627475)) (node (lf 123705863905425) (lf 4899512325) (lf 3359011) (lf 123705863905425))) (node (node (lf 148437157003280) (lf 102816082649251) (lf 123709622509721) (lf 3408225)) (node (lf 47832447000599) (lf 103366241058964) (lf 13208364209916567371846) (lf 109964048269376)) (node (lf 103914386137229) (lf 69823216705591) (lf 140203706269886) (lf 103914386137229)) (node (lf 1351717) (lf 44535120437257) (lf 3522861) (lf 1351717)))) (node (node (node (lf 2483101701) (lf 98967120789636) (lf 8560262142083443753096) (lf 3350935)) (node (lf 10134659219) (lf 91277957943850287122169894) (lf 1843421) (lf 3211631)) (node (lf 88520954929301) (lf 101716973658265) (lf 69826438324327) (lf 88520954929301)) (node (lf 14966579351) (lf 7084410014100092207262) (lf 3178761) (lf 14966579351))) (node (node (lf 22541129293829) (lf 100617059377319) (lf 15101206673) (lf 3162443)) (node (lf 46732801155093) (lf 106114751783081) (lf 1144037465621446814) (lf 3408255)) (node (lf 7969822190145161576584) (lf 1548349) (lf 1007699) (lf 7969822190145161576584)) (node (lf 88521357631641) (lf 106115691421873) (lf 3424537) (lf 88521357631641))) (node (node (lf 110512261177481) (lf 128104447402149) (lf 120960574849172) (lf 3490133)) (node (lf 117110136316053) (lf 1482805) (lf 811043) (lf 100066832859176)) (node (lf 18143888236557) (lf 12953559221) (lf 1802428) (lf 18143888236557)) (node (lf 8264866511433774596240) (lf 117111478853765) (lf 3260711) (lf 8264866511433774596240))) (node (node (lf 11678236816) (lf 3288686605) (lf 119311307448473) (lf 3514795)) (node (lf 10256777031044749778962) (lf 1396149973036711958) (lf 16040911047) (lf 1736788)) (node (lf 8117414157133615890572) (lf 106115691405495) (lf 3187075) (lf 8117414157133615890572)) (node (lf 3557072931) (lf 12101532530700077006856) (lf 3424565) (lf 3557072931)))) (node (node (node (lf 78582687194285503361908741) (lf 30239724216359) (lf 5436448781) (lf 3473729)) (node (lf 1220629) (lf 11745452199) (lf 15101304989) (lf 3482023)) (node (lf 119307817394327) (lf 864792845361676440) (lf 17114718439) (lf 119307817394327)) (node (lf 35736342749213) (lf 1581121) (lf 3244303) (lf 35736342749213))) (node (node (lf 40134925950981) (lf 1035927981531652258) (lf 1522263958689046546) (lf 3293515)) (node (lf 46732801122309) (lf 12953460905) (lf 12987084341976450695200) (lf 3539327)) (node (lf 32437673631771) (lf 4094124085) (lf 679987) (lf 32437673631771)) (node (lf 123705863954585) (lf 869299194305118384) (lf 3244315) (lf 123705863954585))) (node (node (lf 1155085) (lf 8560118009301034123428) (lf 1540282755446358038) (lf 3424599)) (node (lf 6641530511650192507012) (lf 1387137825643986964) (lf 195720049868868) (lf 105565196386356)) (node (lf 85835946946058649289785356) (lf 1564735) (lf 70927023595583) (lf 85835946946058649289785356)) (node (lf 2885984291) (lf 56630687899719) (lf 3408169) (lf 2885984291))) (node (node (lf 3288473609) (lf 1351112876781551628) (lf 977398781112287384) (lf 3424613)) (node (lf 100615985504407) (lf 105015777091735) (lf 7047274537) (lf 2080894)) (node (lf 2080595991) (lf 106115691372719) (lf 3260675) (lf 2080595991)) (node (lf 2751766533) (lf 119311039013063) (lf 3359031) (lf 2751766533))))) (node (node (node (node (lf 1204357) (lf 3557072901) (lf 128106595131529) (lf 3522871)) (node (lf 11879456905) (lf 3288719399) (lf 14899970202) (lf 3408231)) (node (lf 963870386419851410) (lf 101717107974313) (lf 128108608430249) (lf 963870386419851410)) (node (lf 10805829787) (lf 105015911309487) (lf 3424517) (lf 10805829787))) (node (node (lf 11074117765) (lf 56628540203047) (lf 53331750395977) (lf 3260743)) (node (lf 46731190509587) (lf 3288719401) (lf 69825498701855) (lf 3252619)) (node (lf 119307817394313) (lf 94905178115550791936065562) (lf 1958097) (lf 119307817394313)) (node (lf 35736342732817) (lf 70922862469153) (lf 3277077) (lf 35736342732817))) (node (node (lf 9740205143287027277828) (lf 10920688686960707141640) (lf 1531274456545771540) (lf 3211601)) (node (lf 99516339626131) (lf 3557187619) (lf 123709622460577) (lf 109961363914776)) (node (lf 102815008792731) (lf 4362575901) (lf 1892567) (lf 102815008792731)) (node (lf 106113677893777) (lf 1613893) (lf 3522845) (lf 106113677893777))) (node (node (lf 10470137988) (lf 3959808043) (lf 119311441764553) (lf 3318163)) (node (lf 47830433718291) (lf 103366442524836) (lf 1892455) (lf 109963377180726)) (node (lf 121506840682651) (lf 69823350956079) (lf 14093889002892771967038) (lf 121506840682651)) (node (lf 11476967587) (lf 15436792007) (lf 3391789) (lf 11476967587)))) (node (node (node (lf 1089541) (lf 99517145063587) (lf 8560226109437932765320) (lf 3473723)) (node (lf 3422724115) (lf 4228243495) (lf 53332555702301) (lf 3539303)) (node (lf 1261021641035644936) (lf 101717107875993) (lf 7449960491) (lf 1261021641035644936)) (node (lf 10671579287) (lf 140200551866527) (lf 3522821) (lf 10671579287))) (node (node (lf 13221798021) (lf 96218610196643) (lf 1513262256791060496) (lf 3424585)) (node (lf 46731190542357) (lf 3288670225) (lf 17114603743) (lf 3416479)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 1712305) (lf 7969714099905612644488)) (node (lf 53328528744465) (lf 96718788228421268288176160) (lf 3326231) (lf 53328528744465))) (node (node (lf 110512261111941) (lf 10920940892388331913224) (lf 120960776315076) (lf 3391829)) (node (lf 117108525703317) (lf 3691405331) (lf 1013430876934635680) (lf 102265050841116)) (node (lf 837756402579759250) (lf 12685107381) (lf 8523833403) (lf 837756402579759250)) (node (lf 123708011454617) (lf 5704884293) (lf 3391779) (lf 123708011454617))) (node (node (lf 1302673) (lf 11678343330) (lf 119311441666201) (lf 3440993)) (node (lf 47832446984211) (lf 846777897163456660) (lf 13208364209916567371814) (lf 126456722931776)) (node (lf 121508719730837) (lf 69823216705583) (lf 70927023611969) (lf 121508719730837)) (node (lf 2751766563) (lf 12101532530700077023300) (lf 3359023) (lf 2751766563)))) (node (node (node (lf 4630585349) (lf 1368103) (lf 22146793548) (lf 3375425)) (node (lf 10403094675) (lf 11879702699) (lf 1810645) (lf 3244399)) (node (lf 84122774184073) (lf 106115288604825) (lf 69826438324271) (lf 84122774184073)) (node (lf 14966841503) (lf 9371810785588751483038) (lf 3227913) (lf 14966841503))) (node (node (lf 40133315338245) (lf 127005338443943) (lf 5839167571) (lf 3195211)) (node (lf 29139004465157) (lf 11879702697) (lf 1843297) (lf 3441023)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 1007667) (lf 7969822190145161560200)) (node (lf 106113677910173) (lf 106115691389105) (lf 3490073) (lf 106113677910173))) (node (node (lf 110512261243017) (lf 97318121824393) (lf 990910679573102740) (lf 3539285)) (node (lf 99516339626117) (lf 11363464594523139899412) (lf 7181492323) (lf 1376296)) (node (lf 51129505521691) (lf 12953559197) (lf 2089087) (lf 51129505521691)) (node (lf 8265006124671624773776) (lf 13423386756) (lf 3309863) (lf 8265006124671624773776))) (node (node (lf 1187857) (lf 4094042149) (lf 123709622395033) (lf 3539297)) (node (lf 10256777044239291965458) (lf 1396146124410372118) (lf 1071984270166769830) (lf 1753174)) (node (lf 1302559) (lf 106115691405487) (lf 3195139) (lf 1302559)) (node (lf 303139) (lf 114912455614661) (lf 3473717) (lf 303139)))) (node (node (node (lf 10000343173) (lf 56628003282983) (lf 6241755205) (lf 3506497)) (node (lf 15944596496403) (lf 12819226795) (lf 14832803997) (lf 3359091)) (node (lf 88520954912905) (lf 94902964506261946789871642) (lf 16040911023) (lf 88520954912905)) (node (lf 53328528793625) (lf 70922862583869) (lf 3260687) (lf 53328528793625))) (node (node (lf 22541666230281) (lf 1384489) (lf 1744981) (lf 3342667)) (node (lf 83417800140907063963435012) (lf 11879653521) (lf 12987084341976450596896) (lf 3244417)) (node (lf 32437539397651) (lf 33539064504349) (lf 1666398938913718322) (lf 32437539397651)) (node (lf 123708011454623) (lf 869299194305118368) (lf 3277083) (lf 123708011454623))) (node (node (lf 1946296333) (lf 8560118005452542083208) (lf 1540278906820018198) (lf 3473751)) (node (lf 7822122132367603810436) (lf 11363464594523139899412) (lf 195720049868836) (lf 109963242962996)) (node (lf 85837127663781805736280084) (lf 35738356244535) (lf 69827243663455) (lf 85837127663781805736280084)) (node (lf 2886000675) (lf 179226167279687) (lf 3424553) (lf 2886000675))) (node (node (lf 5435957257) (lf 1351112876378849292) (lf 1008925627905540248) (lf 3457381)) (node (lf 118208171548823) (lf 105015642742935) (lf 57731273269289) (lf 118208171548823)) (node (lf 4228112407) (lf 106115691372703) (lf 3285391) (lf 4228112407)) (node (lf 335909) (lf 114912455614601) (lf 3408183) (lf 335909))))))
set_option maxRecDepth 524288 in
private def p2202838 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x134426f45f58d5a15da2f9c43708b917161f8807f07dd170e2a783208b5f14dc2b2458d8e3a0b622c4c2030dc5161635486508b070db417a4035828e0e241964001806a000436b438f85420982019c53909c5000601980010d990e3631b841685af16342e2422f871a0e3c03a4167819e050624f845080f716bc20b85830c7d00de1bb87a4802f128c2b24011865a0cc40c586de8003000403d803700ee004c00b80110062003c0a087b10de6038c369831505aa1db4377815d0b86162432882d7026a04cc061822f037a059a117c707001a0c5403a822f0efd0b5e23b8167889a123437c4141806e1bcc00780310022005c009801500ee00dc03d807d0bea05440a080e30dc61e5c18786e905860d0c16b85f30b0a18641d4835f02ce1bac1c5c49f06670d442aa41678f2e0c3c374835f0dd6059c03a81470f4d059e3cb830f0dd20d7c375835d0dea1b8c16182dd0bf2163432a86c102a20ccc09783510a120e2c0b3855486670304006826d065605a419947978dc614243cb87770d8219542c685f906860b820a0c0e3028117d6000807b002a004c00886d30dc60d2437186d302ba170c2c485f505c10de611a83870605000600080350dad000601986cd06f2000436987b186b21e6a3c5c2810f1619423d7c49f0ef30d5c2aa4507886211dc267400186f2038c01b8033002a004c00b8031001e0004283476787060e1403a467f84c2079413145078d9a05063ba86f30da61bc437181c3026a04b43bb80c10d82003432a858d0bf20b7416182c50dd21bac1ba87a0800300dc00086f280d31d14224400180661b3400a80170ece13e428386fb0dc61344270867f0b1617dc1bc803300d20054009800105c20b7419b82c30b7605023b3c37901c601f403b801500260044018800f0ef211d436986e30f2e0c3c3b3477986f204e4071807d00f601dc00a8013002e0044018800f07170e2c18787790ecf1ba416182dd0bea16242f487668f4f0d741af86eb0dbb0d44196438b8dba1b4c37186f50f2e11dc36086f90caa15bc2c686fd0bf20b8416e8335066e0b0c37586e907160cb23cbc133026a03040da800d00ea08bc3b8c2b704c11d9e1a182808e631d1416f46df853e01d236ec6e306861b22365c4e10cfe162c2fb82e086f300d41bc86d68b831abc2e046c987661b1e3c282e086f300cc1bc86cc8d8b1324267818d03a516ee2dd80f286f31d9c1bc46c38b5a189e34c862686f300dc1bc85090de51b063c9876886f3038c09c83790f2e1b8a1bcc00f0062004400b83790ef201f400a825f0dc60d1c17580c3001a08cc3b886fa86f300c40088017002601dc019803700f61b743b386c50d8e1b04284831106f21b241aa875086f30c44398807506aa0af41bc86cb037e0f121bcc6df0f4e0d041bc86c28e630c4415a826105421cc23d6c3c503160ef23d5c2c305b91ea638e84e08f4f1b7c19a83bc8f4b0de403a47a38cfe1a743294791846a1e423d0c23106050a6e14d818b00e91e7e15b80748f230df41814787856a08d413046ed8b1617da36fc7870f21171e2c885c68bd71a742f546dd806e1b7437687670dbe0d543cd477d856a01d2377c3350f351b76071807d002a005c0088031001e1bbc3b3877d0dba0af4284879c8cf71abc33d476780fa0054009801106921d9c170479d84c609840f282148ddf1424377479b862a1c02107c20f05cd1e661aa85548ddf04e437787978e0e030c04d46ef862a097c13182eb05ce030c19a800d04660af43b886ee8f0f194424687868f2b0f642084793886e11223c8c48d089916ee2d486ad0b75179e35785e68f1f0d54174478d81860ba23c5c6a90bd11d663ac864e8f1317dc2c5867f09c51e1e2c485c302c51e061a2878105ae1e1638486188f0711d406281328f030d141d4477f8a12097a399c7330b811df618a83170db91db6371876d0de91dee21884128ef30c54371477788ea1bd23bac3170de11dce21884ce8ee313443b7c28109c617a433ec6a90cf91db606a847502651dae18a86d68ed311bc37b47678bea16242f482808bab1a642ea47578eae0eaa3b2c74d075d1cae1af872a8ec71d4c335459388ba19642c985b1021917f617a810d0bfa1acc2d8476180da105c2cd86ad0c6d1d7e1e384528ebb127c2aa475b8c3e19ce33a86728eb31abc33647578ac61d363a686b08d131aa434446078b22181a3aac48d035612f23a9c6b30d611d4617382e901921c1a300c6a90c011d3e35b865d8d5219723a6c6b30c2d17ee2c885fa8e97149c26647498be61d1e35785b28e8b1cd42fc4743818a11423a0c1cd00e91a7e34f853e8e7f0af40dd83c28e7b01b402485990d5616522d1c06d0b06168a39dc20905b11ce610182d88e6f06c41d647358b1a1952399c6af0c311cc61aa831107791cbe26881ff0442137c277872d8cf21a1635986848e570ab411083a905e61ca630b87278d6617f2392c0070016084a391c6a90c351c860b1815f00c204fc09e871f800a01b42bb86ad0b3515ee00285798af615e238ec5f70e371a7433f471985860b6a38bc3a90c43164431047158d5e193a389c06f00e20e52388c09d05d91c3e1e7870d800a105c2bc86a70c711c2e2c485f48e131abc2f94707841e0844006470583ce09ba381c0f1094a0d8c22e853d05e91c0617382e90186034437fc20f0019) (q (ReplayFast.packedGroup 6 0x20c605a883090fb193c086487b8406088416182f30cce0b6243cc6950be121de0d2810c90eb18cc34648738c360ea2338c5cf0ce121c61b1886f83420eb2436c437087213c42bb862507bd21661e585010f6e1e8c27242dd841a0b72401c7d510b2200a3cfc2bf0f3d1cde2b7873690d700ec38f4869868a0d9433a486785860d9417a4831840620c429d853900d20b72418c20310612196218841490c717bc3014861889e114401683d690bf03ac073871e90bb0b3416785768f8f07fc3e3485b8a7a116a2b0c4a30ac12166319860485df161433e84e509ba07b429c82ef013a112242bc06502e9215621c844890a7134c40f485185a213542e5484f85220a2c124484d851618da425c51509d9212631c84d50af5211e155836707551eee33d871507a608143dd48458a2e158a0cfc19f01d204420f9c4d503e5210e21884cc90830b1435141f383e6137a41fc30505cd20f62bd8828835b00fc0d68112907707b41244839867619960d583ac84e7107c139464386c215fa2fac41b08321132249c63f0b020b44321441f888e107c224427384e61994249417b886e10e42fa80f682f305e40bd85649067153c2538832906f173435b482d816a0cdc41648358a8a1bf2419c3710ac920c627086830d0217ec39a82dd0a7a18ea417c13f064d20b63f48361105917862f0824e905b1e141d6482b83f61b22414c36706d2161a413c3f109c2209633d862c90471a0c27048218a9e0d8400b481f83fe137a40ec0950209206e3918248903319ec26f4817815e123422348158a9e005a409c00901bd194627e8650902302a405e870c8b7b15843a7845a84030f2c27041f1836607c410085bc901f10ac21386ae901b088427e880a8f8703b421b85f10bf219642db87350f85202e26884f08f87200c3e18446901314041e587ba8e57009c0ba47118a861bda359c191032e121a357c4a70ec106be01f81af02251ab613484d903c50abe157805f05011aae21c84468d530f2c28084e48d4f009c00640d784d20c82063c0d7018e0032352c6190e121ce2351c0b505b51a8606382e88d3b0d642aa468b83da1c422bfc2ad0afd0dae1b5868a8d33099c38f46938a8e1bea348c1ff049d1a2e165821d05e519d6161864105b6199e38485fe8cc3014c219808a8c970b1c164857a8c47188c19644098812114a324c4d30d29190e26a86948c830b0c17a463d85860bca311c14d00191856165872a8b0318542c045d98c2a176220bc667082d01b6333806c800b1a64002443d8d4e10f22e9c6a70ba516ae35385aa871b1ab41c645778d5a15da2c7c6ab0b1d06163118184803b188c00e45e38c46178a2f6c6230bd9173635485cc8afb1aa42be462f8d5218ba2e5c6af0b95172635785c88b3b1abc2ce460b8d5e182a2ccc6750b3118ce33a86608c6319d431945a18d3a1682041c69d010517be34e868a8b9f1a7431842958d660a520f1c6b303c514fe352853e8b9b1a8c29f45cb8d4214fa288c6930a2117263488510887b192421e45a58c9610f2211c641084516863218422882f18f420b42958bde0a520f1c5cd03c516762e781e2830b172c0c245998b920612041c5a5010501b62d0806c8b1f166403645878b3a01b200ec58f003915f62c3801c800b15f400245818b020012390c3410e411cae19c872a8d831b043bb472f89fa1cba39fc3170e7d1fc628487f0809b11d402645838596160a3c3c30b0f0d201e26884ee900b0e041e14803886e03b422e469f8b5a167e2cf806c8beb00142fa85a88aef15dc00246138c46184a304c6b30c110a6e044829a8d2b1acc34f45bd81521c7a2bcc143000a15e42de4637882e146c31b86ad0d29200602887f5026e009403346ed8dda0b6a220c44108891ffe10b82608b3f1a642cf47fd85861ec23fdc4830659110629c844109c11fe621b844681c300ac070477d86fe0df403a439385761df21c8c391072601d23fbc10102691fd6028808a8fe710dc22f47f1857e015413045738d5615cc00247ef80ae09822cbc6a70b2d1e461858790823f021400f811f00b51fb616d8745088d18fe31f84168e531ca41d647c789a213f43d387c709bd1fae3a482da8fd30b1419b82da8fcf119c22847e5892e121a3f1c30304a60baa3f0c7a309b91f7e26b84d90e191f761af82cb07521ca43ea47db8a6a111a3ecc0e901ca1c7a3ebc2030f551f161e587c48ddb14f422345e18dda17823eac0ed05e916e61ee84f08b6b1aa42da45918b2216e22cdc59b00d91f4e3a481128fa3036417447cf88aa0f1c1f847cd8c3618043d8458b8b1617822fec1a3015e17f22efc6a90bbd1f2e12783b10e471c8c2ef474786761d1a31cc639082d1d1e0d183ac8c9f1d1c32747c989ca1f1e33d85dc8f8b134426e47c3897204323e0c21704911efe0d8810c8f7b12343db47bb89c214e422447b987961e4a3dbc3cb08991ed602181128c7702d4224411b8236096a2bfc339075509ce20b857f0c7507a614e81e904e516de33a85b68f670cf416287388e8306f43a047b184420bca3d3c4fd044209223abc5370ead1e9611084ff04991e5e24b84548eff02d417046598d6619623b6c37506591c760e582bb062e0f0a377c08900e91ac635886b30be11b7e0698452809b01341ea84108c6b0b0415c80748aeb15d431a84168cab0b1419b82d88ca3) (ReplayFast.packedGroup 6 0x20a236ec14b0db90a761c38303053a0caa36dc343124d1b3e0d58839075a1b3c36d498186860ab41d5497f855a0eca478c48d01761fe20d4c1a911e125f60ce81a70b0d25ee20d838c90df0da4437481189462282404c2c901e51ede1e5867b0e2a080c3db41f183e21fa20eec1dd07551ede27084411012134c26a881088830f2c33d871508821eda4bcc1a1097925de07d81190e0e0baa3b2c3350ade23441a786eb055a1d9441040d1818603440064975894620543a785f2909f128c4b3422d83c208b2391c5630c6e211c391884e92e71e1432a497190421af431085fb0c26250c1d587e90caa02a405e81dc92df20e43a6882092db06ac1a2856f055a07ec1d986c90c2e186430f80b70ea61c243398739097e16bc325842b1051259e37186f5086e259a41ec49f006a12d4480408f83f60ab42f886170e720b841d5808f058e02f441e496b8da606ac05d882b855a20aa4b2c20f05d22594173414181b205020a4c149013525a61f885c50089259e05d889092cb00ac0064963839606ec03a496189321b4a4afc1c100e9257606580c10019256e134871e83bb06840ee49598fe201d24abc6090b85237e10b83db11bd1b461a886430dd51b3e3688345066e1b3a0dbc357036d0fe622883f908a9255611a807492a7125c2aa4951892a13223e0c7c10605115e1ea8456929f085c1ae8302929b079411d494b892e2182368c6d1067e1baa4a4c44f005a11424a3c6f5093e1b4a20dc4bd083612fa4a1c361128525161e5863a92870cdc1d648958946225244fc359113d25062c08628910703b4441493f87ba116a14fc29f0659026604c830287770c340e183ba913f033449c474986b2227a087c10f0e921f5a49ec0e308c124ee0fd82e092730c241744665868a199249bc34f05d124d602385970b0d24ce0d985a288071154228802f08060f5a498c22105f1244e1658912925f19ec3e2492d84060932495c2c306ca0bca494c1a30fb9249e15681fb04f52496101858d0ca1248e1a182c305b524860cc83b0923f1e1438c424b85220a2c125491d8e9204322b9c5730b29246e05a86cc923307b426f491785861f5248ac0ad03461b22489c36d05e524463a482e0921f02d422347bb81661eea486c14b02e51b9e02186e69217052c19648738bbe21ca344c4d1044213f4278868f0d12181c35b89098b5e1ec2348c5010d21241e38d8650920b01643ca468b8cae1a0c224868b09c1240e24680bb086e1fb2480c14b090d23fe18b8051025921b629c886c912f128c44b41b7861606da455c34511551e1e18587868d5b0b4435647c589f61f12410c56f1041205e23b88648c9f193c40b48fd807e00e4457453f8c0e14fa456c4d1086e0f741e584f1115a112222fc3dd086e134427d83cb09c219e434086590c621cd422f83f10892038c018809d026523ee068821105d5041e45e81068ebf02743af48f98bee1c6c311487781da21da394c7290c7923de1a7855490c70884431488d879a0834270486389fe218a3f5c7eb02191c1630d83b08c47134427d84de853f0ddc3828330829b053400580070c460a7c19840998a9602620dbc1b7111a1df23c3c787046a0ad447b802104b923de038805b0f0d021e043805b04bd06de1de83bf056a06da47ac0af0f79202e27d880a91e70f5c22a48f1885612fa2dcc4fb09a216e21fac42b07e923be1e483cd0e1923b625188d30a6a116a291c5230a6123ae319868091d30f5c22948e789c202740f682ea9197097401082608133026446548e586ce14642b148918356123444848e3869e0cb2470c4890aa9237e28984f691bb1144064800c853f0a7c13748db8cd619642f948d986ea0ef2448c8910979235e165836d05f523561a782e68743015c131428580aa098a0eec1b307420c840ee82850e3d234e2b7801691a30d3c1aa86eb06c21bc2467c5450a961bf425186f6919b06c43da48cb831e0412058c0b10076044a011c02307b1021e12e808704bd1a36003800b0429100620083e48b7b0f74251868d0a6614e42de48c988ca229a377c1870ddd1e36189878c918f0d0419148c5812e121a3b9c4710ee5230e224853909b9169631c85a50a9a1a52424c4d31091230607d8782917f0f1c27148bd826e062409946cb88a2113c04e83c70d95060e14484c1097a02040c185869177015c20941c7840613920dbc1c7036e01d245cc7b1044214ec27748b785860b6245ac07100b522ce3a687369163087410c871e90c703b41ee88b108be14f429c82f710c613c2458c6630cbe181c2f782f70a7613c2457c85d0b351d8e2b287630979027e04f857a904b137441283ee915b17bc32948ab815a068c3e9c7d305c12246448866c915316ac079487590ea1182453c49b10c10b6e16d8736912b181430086330d6e2252452c35905d11d663ac8444914715343b048a1886e116a44fc0cd05d122760698453004604ca44dc49708a11b7e1ea86de913303b43ea853d08b919461018650912f15bc39b86170cb21d4c44ac45d0a6a005a408c48b10211d6e3ad83b085b71e1416d489385861ce2448c715088d223e0d883b08d1b13b434686890c661adc22d85350ac122360e382bb0789222e2468889886e111c22d88878e2a196a442c0b50f861f5a418c501079620c2441c0b50ce9220615687c690ff13743d1c7a30889))) (q (q (ReplayFast.packedGroup 6 0x1bdc37a84d1086e13cc02b830f06a200d40a1829c8b2b0d44180c4990aa9050e18081428713152c029830f00360e24371429d806a04d414e895e850f1424143457581a600322b0c67f001913ce375854f058a20dc410445b8a121e521c4c6fb0de61bdc37a820908bd000e071800286f30b1443c40cb8cb224f406542fd8b720f7443a4297875a185c30c87530e1216bc16c42878866104a029c05303e3152437d40538df2014c378408f88361d82029c0530ade023c0f886d70dd60d8414380cf0da6152c4b786f6850f152c37b828705d2227c3b281ab0da50a1e00d843f08b507c6047856f03e2035406786d707121b8a0f8c0530a961b5c047856f126e0a5c17e86e2811f07c4047809d0ade1bd4375854b0dee128c41086bd0d7617ec33987550da603343f486e283e3023c04e856f0a961bdc37a84a3086e07c444f88910da507c625186d70ade1b8c4b382870da5023e029808f0dae1b8c44f854b05d21b4c37b81ab0ec9023e04786d703e21bd2047c2d50ade152c047884f0ded023e37a801b00a6152c36b83430da61bdc1a8803509460de407185f30cc61964310856f030a06cc0474379826604c414e808500e9014e378805306f20c2400d845b8dd60d842b7845b02a21b3c30b8753104225b222dc6f5082f059c36943898da606ac1a286e3013a20aa1bcc54b00a61bd418486e30dae15bc14b82fd8da606ac0c286190cf61944371429786a220f2029c6f106121b5c371805303e31bac0f8896c80a70c2437186d70ade014c04e82870da606ac1a2882a850f15bc04e834303f60b84385861b130a2602029c6f10ade0c244b684a3086e014c07182fd08ba198c32d86590cba188433586b70eaa208436b86e30da61bac368832b04ca1b6a029c96d094615bc184843f00a609b64b386d280a725b4184801b0dae1b8c0f886eb00a61b720f8c56f066e208435e86210bf6250c423886f03e21952029c6e30dae15bc1c4838700ea01dc0e0812f00a61bcc1ee88110cb20d0c04741b58b9a18320c2c34312fd05f64b989428037006c37e41778a121e7c33f41438a121e7c13041198176222a00dc01b0df1032e3a980ca80371bc400d896b061e25dc00d896b0a9215bc0a187770ed2128c44f86d30eaa19ac3a9882102321baa0a1c6fb0ade0c3c379854b0dee11e425183dd01aa0ba41758707013604e444f86d3069e234437588150a9e1af435d86130c66216c463413b84220f6208cc30f069e24e410780d08037006c37840cb8cb21a1422d85350a7215944a784f08037152400d86e30df61bd43bb84690de61bdc1ee84a30196038c230865d0d6e208437580f313061b4a079c3dd0946118432e86b70231032e37a84690dee152437d87770de60f744b582f10212032c369806b00061baa035c3450356128c1ee856f0a9e0d8441082c50ec61af435d86b9091e188430986330ce617bc1d7832308c2116c0d4813d012214e40794003868a06ac25183dd0ade0c3c178810906f204ec35e86bb0d7218842fd86310c6619cc2f7846108b606a425e841b0a7a14e421d848900060ebc1b488a880070f74187823f05e2042415280f300d605dc03a805102861454001414387ba16f427984f90ffd03ce07985a90b5a0e342cf8515050e13ca09dc30f09460f742b7823f05e2042408c813b06ba0da41b38303042e050c2d6859f035219ac342880a82870f74079843b08b6197c2f7880a82770d140d584a307ba15bc17885650b5e159c47685330a9a1464331865f0cb217ec2e785ef0cd606a425e841b0912000e20b85750bae165427d84f1000608a404e81f505bd000e17884f10452000c02287ce823306ac25183dd0ade118433186590cd606a425e841b02760da408c413b8bf60d142b285af0ace153428c87610c72061409d815b05be07d4103857a82330d9c3b088a30a2a1582065c4a305e204240a8838b0dd6153c1b08821058a0cdc35e86bb0c2618cc1918461012205f42dd8142803710fc2b7896b061e261c02b801b01c603ec07e8119023a1da425189670be61b4c32e86b710421bac1a880cb00ea08d41c3832b04da0a5c006825b09321caa065c0570a121e7c330867f0d4e098a00dc96b130e015c21f856f061e152437186fb0ed2233c21b89670da606d4096809d0182032c00687a106ba2564375854f058a0cdc41089750d7a1ad42fd86130e2a172c16f83230d82107c048801b0fbd256618787a104620de41c48958836b0c3c0e081b500ea0de4375854f058a208435a84d10b9525564aa8302930f10fc2a5847892d71bf44b586f08f4713441e587a309c125ae37c86d712d6261c44f89890dea1b4c06a81ab0eca24e24c4c6f708d21bd24c3c56f12d60c2444f86d3035625b425184370eca0ba44b8c09d112125b62a586f692d71bc44b586f890f321e432a496b8dc61bf436b897112d61b4c3bb86f50de611a437b84a312d925ae1a1856f12d51bb638487150dd925c62b783430a9625c437b89870dd6153c1b082c510421af4310861312860c8c0cc81390eee054423c89470da2033c0b849878eee260e1a8883d08f125c62a583430ade260c3b489870dd6153c1b082c512e1261e3b484a3068615bc39c898586ba1b7236dc5e70db51ce615683ab0e72185a4c1c43f08f11ce630c87530e1216bc39c49278aee129c2cd48a99152) (ReplayFast.packedGroup 6 0x17c42fc870b0e4e1d4c39a861b10ce0eac1d6887108c60ac415480a9087205d420f812488c70eac43882b105521a7c07a407b815201ea16ec0bd05b9048e09182ea88b7161433e80330889110e0cc826c87d702a442a43e18caa1ac441043998886212427141f5868617c430b8719116e0eac05e81f505620aa438f412f89460d9439386590ea604bc49588110ace13ac37d426d86a209b218cc1ab068e0eb2092c4b911461592007c6f9001e1bc200bc29109d6092a007c125001e005c15586e285fb15bc4b742ab81aa226a125c51b0c6e1a6c21485a284270d3c37541258dae15bc03583650249081644a8640825f1c9c32c8753025d070621b843901e905d605486aa828f1d8c25e85350eb104be31e881111be159a03dc4390fd9003e00786f080a70884403404d8442244a007c6d7001e06ac166806b06ca1bd402684a300f6014c3ad404d801e01ac084804d059a0d9418c4053855612341b281ab0eaa1d8c335866d0a6a15343a980530e2a159c22283cf0c6d01ee2518754809b187c33982cd0dea1d5425381ab091a130437b82ad068e1a4c30c87150c2e1c9c1b287b1126214f41678757088a03d428a841900f5009e48f83ac801f1b4c36b86f5009a051c03586f706ca000c01386bd0c0e1aec31987030d7217bc35a867b0bc61884066835902120bb40f6812f0df605d4166800f055a24820bac67b0d5104be1b284fd09a21ec445c85190f4e050c15988ae804f000c066835906ca0b3400b88210dd60bb40e08175112a038c09780210426079c013417586b2208437582cd06ca070425185af0006033408487b10df605d400741c18382052c008404d809a1b5a079c1b305620ec2026c06b028e0d640668017021201342a384a709421bd41b286fb09fa134410285ff0cf603ca102c4d109fa088422c87b112620b3c07180f508c616a41ed885d09e21cb40a1404d8dea0d6422c80cd059a01343494175879614041b28359059a15942d785670a6614d42a682f3043a1a2c31082ad0762146c0ba869a809b0d9411084fd09a2014c34486790f8a0f7c3128629028621743d886030bde13bc28c8175055a01320a1c2050285051e36b806b06ca0b3409286e2807b01fc26040178df21bc436b8003028e11a423a803d0da61ba437986f7059a06ac1b284a30a020c6430b861b0c3e1c9c32c87530bbe19cc38188ed002e16bc2b381a9097e106c17e83eb11460814125438982b611120a3c1470df10c6615683470755051e37881470dad05d60d08932828f15bc01e806b06ca1bd4369848d0356051c37b84a3086e1d543b1866b0cee14dc39386590c42224438183b101720acc17e4147807a1b4c035846f06ca051c30c86f30dea123428081ff0881051e0d5856f017f0ab41d8406b80061ba201ec6f90de200f40018147017e01ac36b40bf86b21f42035c003007a11a4374806b0dc6128c1668365017d01ae1b282cd00d5051e24f80cf08ea04a418c835902ea115401483d6807b00f437c406b824a1b8201ec6d70de200f4001806a807b0b3401e8749028d0b362b786f0828f051c378429d92820f820a3c6e300061ba4092c2c306861a944c0403d807a1be205fc3430e7100f637886d7000601ac14e845908f200f40018319025204943bb800307d20424007c3590dd215bc27382d505da003c10981e7004e1bac410874d0afd009e198832b028e0e64038849910ad003e21b84a302a2003c013817509120e2422d82cd059e16bc00286b50b4e1c5405f844688b70bcc17a821901de15dc00286250b4e0f8405f8888871310dc2ff8605112a1c5431980ef088e204405f83e10c4e169a17ec2f305ea03bc458429d800601ac01e84e700060c6409481250ed21bd4379829d0a020f2c2b782ad03fe0eac30b86190ea619ec220885309c2122c2998722853b0d6419c86eb04db12640a5817082870f4c270403d8df61bc4001803d0dae116423c8319028601ac2b783e90946049408487770dd213f4268822100a6176c30b867906b221bc42383ad05da06cc0f68587049a13842cb83d3008d050e001806b0ade128c09286e900a619e426884fd066a03ce48c82ec80a71c9c3a98908807b1bec01e80418ed21bca01ec1250de2000c18c86d706b21ba41b2805309fe15bc37a86e90796134427086790d061c9c34287530bc61ec445c87a5059a0b3c2d78519007a0104493406b86ca1ba2029c1ed05d9013611083b10c36177c41d82ec809723a401784528007000c37e401b84120b82001c6f10006014c00d804d00d6015c02580d511d101ae029804d00a2000c187801b00d6030c07d809b02620ba40c3816503ad01ae2a586f901e61bda026c00300a60c3c00d806b02861524026414381aa0bac47d86fe809b006c029830f000601342a583e711f6116a079c4a30ade0c3c38386f5113e1b4c175843712e1013600d805300061be44b686fb009a13ec379404d8ade1bcc251830f07ba0134065809d0c9a1ee437a406b818603ec099404d861e22f4099879f01c603ec17e82170e0e096a001c6f90de215242b78053061e006c2a583e702861b8c37d86f70da6233c13680030de601ac07d80fd00ae0132035c057061e1e0c44e8135001a1e840c5828703ad000e178810900d603cc00186ea809b14243cf804d0ac1050e2a580530036059c1c486e30df6)) (q (ReplayFast.packedGroup 6 0x19320cfc4dd118614ec29c8389064504ee02b84770a12067c40b83e70276142402b847704be098c14c879f0e8203fe07f81348453014409b41e789a20f7421b82f10d0a1d4c34a824f1016239416385ad0baa08a2065c5330d0a079c065427389f61bea127c43705e2196406586950fe612a440441dd868e069c0ee42138a9e1bac107c34f040b12542aa41e78abe13b20eec2b1075d06be1e584fb09a210dc1ee81af05d607b427087a30cf21244342884b071906be04e80d10f7202fc0ec864d04521d4c472419f8a121dea0c1c6f308ee051e02b85090862104c2a583e6818f10dc49f40bf89f622b2040c0d103ce0caa03dc7070dad01e626884fd103d007e00f802d10c9012600a86f8807b09944ab40158aae0e7421f81db0dc6060c0cf8147009207b4176819f017e020404e80490306067c03c856f03621b5c36980c703b2083c18386e9035e185c30d803d0ea616d4245810d0226039400a85770af6174431c854d0aca158c250851700f60a3c16586ea807b06c42b7803c8103067c0c1808080f3067c0c18079028f0d6404086d280f301240c1819f03da0bb404e807909161234244856f028e06c40d786170c36187c30487530b6a19cc3da828d0da506be2b781ae80f315bc0a38079035f1cdc13b888e833f155c1ce8204830701240c18365033e1b5c18386e8833f07fc024418386c207b446a86ea8093155c1ce843f0091052e3a785ae816702cc0c1404980921be20a4c2730fb501261098049040a02fe1ac86d311a202062468080807b00f403cc61f0ce606c42b780bf00f1051e0d881af056616d4382403d8c36187c2da8673007a044a05fc56f094e07743b1866d0e2a1f6a03cc4c10c2e186430d87530e2a16d4089844d0bea01e2024c04906c20d7410980bf091a1bac369814b11c503ce18382e8817f0814024836106ca0d7410986e90dd6238c07986d7055a02fa079c307126e025c4b240bf91c604e40d8856f017e028c1a383b30e66057a05fc8e3015e028e0a586d280930124369848d040a020605781b10ade0d1c18c86170c32186c30f87530b821c542da867302c6113408981dd0982108402f807987da0b72024c8e1040a15bc0d880490d7a1aec3108673049d0126102856f036202fc109832500f219dc33686210b221c5439b83b101e60ce415486eb00920cdc1e78146809315bc0d883e1047e14d42a688a3088e18e404e80b30b2e24dc0248307033e1ba203cc56f0362077425e84c109420b3430c861b0bce1c542da8079085210742fa80b301460a3c375854f0672158c140827f0516256a03cc56f03620b7403f808100f2044c088809d01c605243758339050105260a4870705d90c96102856f03620e6433b866d0c421c5439b83390dd60c941f0c3370ec50e6610282cd0c360f2c22d433789420a3a192c53507961112166c56f0362093e25e84a10e6e0ce414786ea817f1b5c10281b10ade093c33b8621017d0b262808440849f08140d882c90c2e186430d86090ea619ec2da85df059a093c244848b051a06bc05980a307310a362b7833709420a3c24386eb0272153c19c83250ac609ac14686ae866f12fc2b2842d0a9a25ec323424f840a0b2430b87530c36177c16681b10ade0774260824f05660cdc16e424f840a0b2430d856f036212f425186f70982077430b87530bbe0b3419b82dd007e093c27e8692866f106422d42dd885a191c322838d0b1e153442242cd80860ab434842c9840a15bc0d880be851f1264480421383b61b8a102c0030d9907d614784ee83b7005c3784033806625120d4c8e10ff1060e01c811282cf10e434a412f855a07ec36383a881ef1fec2aa40a989322432041c5eb0c1d005e00186cd0df21bd400b848d0686082437c856f036220b437586d3016a0b84385861b130a1cda03dc54d0e4e1d4c17985630a2a08aa035c3d30c75005e00186cd0df21bd42b780b503620d0c37686190b6619b4437873707661efc25e83650306128c2d580f7059201ea007c7a9116d000e37e86f90de201ac04182ab002e020c007800308d21ba437b80a90dc60c541b282fd04261c02054c6d3001e020c03580cf062a2292035c6e3002f0d0c054806b06ca15bc041812f0dee128c10280f1082e06ac33287290c2e187c32c87530ce6234c4768567097e153400b412f86ca15bc084845902ce1b4c0d587290ade0d9433286170e4e219c30f86730c321c2445b871903b6006404e80a50aee11442d4848903ba03d2054c08300d611a41a186f708ea1bcc054856f06ca081407884a3025d02a6035856f06ca020c23483430dee081407784a305861b4c06781a901521baa0d4c20908860a5a0bac13301c6235a097c1ab0cca1ca430b861f0ea619cc469856703521534148808e815320841f086bd041a18842fd861302e9020e37a86f100d602a41b282cd001e04243cd833506b20d3c36986eb0356153c16582fd1072185c30e87270c121d4c2c188c70b8620cc09f826704d209ac07a85a90b5a0e342bb859f00c610a400082b1010502a6371806b06ca0b3400780a90dee081407780f109460d940fa87270cb21d4c097892b1022159c27580bd8a0a1bea054c06b021202a2034c0bd07a601a416e41dd894e25e20bac54f066e250c0ee8654824b02f41e982dd0e8a1132054c45906ca0b341a18209116e) (ReplayFast.packedGroup 6 0x1163668123061e08fc26884e7005a1bd43718557073a000c23b846d0de61bdc13983cb07ba032c315864d0cf20fc42e283eb111a138402281f90ae5032e1ee84d10cb21a1411983dd0196079a091c6cd005a1b8c2ab839d00061bd436b82030686020448385f6814f153c1bc40818caa0b84375809d01761b4c0e2826c80db1e1445b403d89a214fc3d8402d85aa00b436686f501aa155c1ce800308e6226a016c08100921b8c36681790426081419a8359069e1b4c375813b005a1dac18480a6805b04ec37d8049040a0d3c37583590da60cd410981530a921ba4165803d05620e9c154802d0c1a18042c1891300da03c40a1406d8b3e01b42d685d702a900b616585c3064609a41358275027e04f403685870ec2175c2bd8491005a02e42ff85c102c500f60248205069e1bac37d86d70a921ba4165850506b21b4c19a82130002183430786090c0217ac30b858312260ea410b8199033a055c1338223007a03bc0a1403d81c60cd4366827b03da082c12f857700ae048c2d486f3026200f407a4157833a25f42d585d302ab070411581e10b99000616585c30646099c134813f027a00041d4897d02aa174c2bd802d04160a042f5860280030b2c2e1826904ce185c30d87270b0600b42e885d70aee01b405c806104160f4c000857c82a71bec0248205069e1bac1ac86d3066a084c2a480a78dd20b2c15686fb02a6183430886090c02161416b86170b06244c1b583a9033a069c4be85ab038217342698157027e029c0b082fc82af070445880b907a611220a9c1ff05960ab42e1832304ce09a4135813f027a060429c8183034e25f40a9815702aa1d842bd83d10f16112a0c1c1ff055a0ea430b86190e4e17042f38913055e22c4192876083030b2c191813d03fe0ab40c183a9034e06020c1c2cb0c2e1a5421b81438a8e1bda09dc6cd009204ec3b5830903061ba209dc4e7009208141a786eb06b21b4c19a82130d9a10fc0a186e90596060c36b813b0de624bc2ff85831226089c11281af0c1a19f43e241af925e1864191813f027a06bc1d481a712fa06d4105857a835f1344158859f0f8a16b433c81c10d29060e102834f0dd60b2c1ac86d3066a084c15687b10c2a17fc301860b0b16170c191826704d204fc4be857b03fa1e9a0a1c4e70092050c36b854b03061bdc13983dd09a20f2c0cf87150cf6239c3dc419f8d0e196c276855b1141050e024820509fa0ab41a786eb033e214c0d782d105a6050a0d7c4fd10a607fc2688213035e18342ef85cd049210e410d8142833f081415683350cf21a0c0cf8716835f08141a786eb06b21b4c19a82130b860c8c134826b027e050e26884fd03fe13840a1870e833f08141a786eb055a06bc30483590da60cd4109819d034e13440ff818105a20b4c0cf41b589a206020d7c267043e146414a419f83fe161c2bd83d300c21dba0c0c5c30646099c134826b027e05542cd85770ec20f443b741798d9a1b8c0248081033e1ba4102834f0dd606040d7876b02f106060248205069e1bac16583590da60cd410984b703020a4430b81dd075a0eac0ce82a90b4601b4334869b0bae06d435e86070c2600b20dac5630aca146c287850d0956170c21b81b485230b2c39386090ea6244c2e185630522143c016851b0bb21a6a0c0c2cb0c86185c30c87270c121d4c2e0858312260dac2e183230ac615940c082190a1e04fc28d86370d2e1a6c24880630af6168c05c81a702c505e60248205069e1bac16583590da60cd410986cd087e139c0d786d702761bcc268892f0c3217fc35a83ad0b0623940bc897d0b56070434a86790f8906be16587cd0c85067e36686e301020ccc3758549059a0d1c2a586fb0a9e1b3418482f100921bdc19b823f030609cc0cf85650e9e031a0cfc3cb0a9e1b3425481af0c2e186430487150cf6067a0d7c3ab075a0774154897d0b36174c0d743378a9e1b3402486d70afe185c3a9856509420cdc379843108ee254219bc6d70afe24bc30c43338dc6083c024408186c21bac1b286e30d9a0204374432b8dc60a8c36b402d8596153c0168912864b018424880b902c50bf60ce876085bb1b5c366879b0dc50b36369889f0dc50076055801c858f13ec3d142b38a021eda00ec3cd0039048e18a8122825f0d0c09742a3868620aa147c34512290a361b082fc80a713f4029428b867624a2054c35101510a1e23a86de80ab01541434247862a23ea116c1cb11fd0586248806302c1011e2e985970c96011c34a822d048d02061ae88d1061224e404082e6850b068c057810c8293153429a814884b31d143dc41df834602bc43e87b8832f0b0c351410b8796140402182ad03fe1f24348404f893a0cca011c40b0046104a016c32103be08aa00fc549040a0d6436980af11a210c436b8509042604242ab843f003e0bac108802d0fe2152c1f383d9081e00c412c85310a46144c2a98073054625540e980e31086042c25085b10ea615a2016c23504a2148a00fc20506b210fc21885090212155c172824f00e6007c06f80950a960f9c29183d9081e095c18181970316013a00fc02d003d013e2a98842803f10c4284804f003e103c23583e6803b0184105803b003a208a13bc6530e361f12127c5090f3e093c11a825c849f14243cf828500e908ce063855b09d900f619a809d01a21ee411981eb007a)))) (q (q (ReplayFast.packedGroup 6 0x1bac2b7820f0df100ee37a8055066a00ea02ac6f50002000c2ab839d00aa1b8c00b80b5096e11ac37b843700d601b4069877f0da617c42fc870b093a1d4c39a861b02920eb42b281990942210a036c2090dc501ae00083e900060d741b0836906ce1bac03586dd0da501ae0d180b504120a8c3bf828f115617e4158873500d61cf202ac6f5008601543698359007501560008003034602bc1d686170c32186c2da810d00921c543a980af08d6084c10286f70ac60d3c21b879301ce1bac20f83d3092614540f840438dea234401dc205009100ce07684a30119005621880550d89000600a895300021b8c37a83430065005600180010dc61bcc1ce833500861bac1b0854f058a005437c81b10ade1cdc30b861b0c121d4c2da83230b8620cc058803b04d20d6c0a8857880770284048810c802b00ec464801480870004371800306a21b4c056803b066a0054379820905c217dc38d88c90df201b4043403b80021b8c37a833500671bcc00180b504120f2c17085f90bee1cd438d80328003000424b803b0aa9000600080490de900ee1ac86d3069e1bac468833500061bcc00086f90ade06c400a83190086185c30d862f0a961ba42a787530ade158c2b287270522244c2c184fb11ca13ac28a822501ca05e2000c205002a232400186f311a20d3c37583590da6068c2a78335002a1bd41e580af00020aa4158808f0912113432686570c12171c39082d101ad000605783cb0346010c2a783a90c2e186430d86090e2a16d42248285022614f401d8323125e0c8409e800104d205ea047c6f507960d3c375854f06b21b4c4688335095a121c09c854b0dd20b2c191860d0c22161433e82d70892057429c827909c5010e0218160808b0d840ab40158dee023c37c84a30ade000c0d880450dc60054085c34304120a5a00ac6f306ca1ba400181090dee0114371808f0df206c42b785490df613ec2688557073a076c00a847f0686082409d89470d95023e0018045011e1bac1b086f30dee1b8c37582c5041219542f887270faa1ba40f8820911f21952047c0450dc61bdc10280030de60cd41a886d30412068c05682e10bf217dc2db871b021a03b4043c6e90c4607c2022c0450dee021c37c80150dea023c1a783590dd60a34369408f894615bc00180cb0dd20d94076808d912a1f540a58898810f011437980030dee042410786eb06c2153c0478205066a0d6436981a3010e1ba416580ed0fba1f5415482b10c02181430685b70b860c8c088810d04d204f4046886a810f126c183808705d6115410883d6810f0c1c10280db01920b94006823103d6021c2968271116a096a065c3070ea1023e10786eb06c21bcc00186f70dea08141ac86d3015e077c3dc80ed0cae1c5437486210a921d1c37d827309a20f740cf40458dae054c37c800303621bcc085856f021211fc2808043008a0ab40ff87ca808b1bdc1b2836906ce1ba42a486d7000606c4251856f0de6010c37d83dd0b7a032c02285150cde10ac04741538de6000c36b804303021bac1b0820502a61b8c156815482a70cd402183590da6068c0a941818de61b5c0018043041e1b8c2c488ab009e1b4a085c6d70de6000c08586f482f3203c47783ee82c30ce40a94157916620820aac2030a021784101865482a70ab44398690828f02b43e9413b894602b43e982e1007617e42fb85b70ce61c6c086841b097e039c42483ed09c5048e2c78645085d01b61b2806d0e6d04860568674804f068c0568345004d034e0d180ad0d8e0eb2065c0430b6a18bc466875f07e102064a488dc808b12fc33883f2805b0d940768896800700b437182090005003e062857480071b342ab839d0006003c239849b0e860204022804700ae003444d8773037a04840bb40818d9a003c01686e30aae0e74001849b08e6011436b80810dd20b0c1b2889b0ee6027406781990da60ab43c04081808a1b34007802d0aae0e74001849b08e61d0c023800d113608143b980cf0e82048408a823906060e1c1ad404781a6115a022c00f0aae0e74366800308e6229a017c02f0019003e2ab839d0d9a000c00786fb008a1b5c282804708ee10c406585310f3e12540de8506808f00b437182090d9a00b43718557073a000c37a800f008a1b5c0f886e906ca0d0c37d8505010217c4393863d042e011c2a383e509ee149c0654047805a1b8c37a86cd0aae0e74001800f008a1b5c0f886e906ca0d0c04085f10e4e18f410b85f90e6a1d4c37983cb0df6141423686f707ca10dc27b84450a26147c2448741008e14cc2b484a10e95011e01686e30d9a155c1ce80030dea0d0c3c48080808b003c37a802d0dc6155c1ce86cd0006080c1a180810be217dc385858b0bd6186c02286f308ee10c415684950a0e13241408199038a1d0425683a9030a1b4c14186f70ab20abc030843710520d9402340cb8a3e1d0424a84ce808b00b437186cd0aae0e7400186f504060d0c04085f70e361aa2007c02d0dc6155c1ce86cd0006139c2688123008a1ba41a180cb001e015c2848865078e08243c488b6801f00b437186f509ce13441a1800e81970e7400183430dea11dc007c6f304e60f2c104800e808b155c1ce86cd0006048c2738045028e01143668123061e08fc273802d0dea1b8c37982730796152c37b845f07ba032c10681f90c5619344b483eb0ae5) (q (ReplayFast.packedGroup 6 0x41c099403383120412018c545010e1b4c1a386e9006600c437180ad0a861bdc43b806d0b6500c600b86f512a61b4c01984b70dd204241a785430dd61bdc01a83e901da068c145835f05960aa417a86050b6e21dc08880ab0062129409e8598806b125c046403383460d1c00b86f50dd2155c37c8033006a126c2a186f7095e121c09c808f0dd60d3c37182c3015a1faa047c1a3068e0a2c1af82cb05ea17fc39385c10c16185c18f83ad04d209d42b8815d0d7e02ac04f40878a8a021a046c47f10c1021e00b86f502a2251c374875d07161a742a183350dd61b8c37b835f122e17fc036c70900d7082445b405d8412188a027c4d1117d00d60768710802f005c01a8017066a0c0200bc001002e1bf2021c3cb0fc1005e2a2804f0a8602bc00b86e900861bdc07685fd050a0b2c2d986eb0e2a0d3c0d4404f8a8a013c16a80170a86010a02ac2c3058a1b92021c0430ded013e3718045808a1b4a024c18b072901161ac830080871b8c44186e8802f005c00086fc806301f4156873c802f151400b81b103461b4c37c86e906be013c375401780620d0c0188711002e1514374403b8b2a1b4a01ac3470da500ce10286f880631b8c2a2835d0dd20d7c375834f01ed00b60f7821b0d59009e3dc8887018d005e05a819701da247200ac2d104d2170a002c5090a61000600a84970001000e17982f5044e08943ec4001802e1ba41b28003002a000401386f90ade00cc37b846708a2027400289230dc5001600a80010006005c3748365004e1be42b780330dee119c22783c702821b4c18c86170c321c9c3a9867b02861bec26884dd000a153c0168912800b000400a843f002e1ba40018365004e1be42b780330dee119c0a086d30632185c393875302861bec26886190cf617041a3808103b2113c228809d078e06c427184dd041600c407280e90b0200142bd85bf028a057c0ae848f04f218fc2d285150ead00c617a82f90a6e00b62748562804f081400b86e906ca005421f8003006a1b8c016849b128e1be42b78026805b005c37480350dc60b0c19a83650006005400080310df200b416d86f7013a1f9a018c0350dc6005c37480150002000c23880310da602b443480ed0dee10c402a4035802a125c00b86e9069e1bac165833506ca000c00a8001006a1be401687370dee185c233845101021c9c30482e51226170c10b826503d500d600183590da6068c1a786eb066a005c3748015000204241ce8471113610c43b980c901b60b8c26480550d8a0634042800d0dee05dc3ee82ad0dad005e01d86f90ade000c0d88015087e005c4a386d3008600d4371820902fa1bac480890b09420d740854035802e1b4c01d80430df2005421f89470002000c2ab80350dd60ce402286f708ce050201ac0d9006a226c48084670969010e37c856f000606c41ac83510dc61bac104817c8077005421f8017128e1b4c102803180020054238889b02d61dca00bc01700621b8c37c856f0006068c056834500020fa410482e10d92034c2fc82b105520da4339858f0c8a25b425184bf083610b2018c015068e254c37c8003069e1bac022896c803f053c3f240178006068c0a88015000204241ce849b08e2226c2188205013a1dcc36284c900aa0cd40c68071089e0f1c00b86e300da0b842fb871b09c613440f840178006042440e83350002155c1ce82e305ca23441a7824f072e152436b83030df60ab40ff821709fa206c1d440158dea000400180150dd20d940248431002e1b4c24e801f0dc60d0c44186f708d6010a00fc3590409005e00086e900920d940018109073a05440d180af003e1b8c18d806d05860d0c45b80170be21c9c1798217086204241ce812f0dae1fc424a86c4803f000c000804908620d94102834f0dd60b2c00b80311006017200bc46b0bfa03b437b40158dea00040018557073a00ec00a801f0dc6005c05a8343096e10c4036877f0be217e438587530e6a186c03586d3093a133c2648199094204bc1d486d7054a14242988513029215a2035c6f5003e1b8c1a1806d002a021c4b6401f8dea012400086f5007600541028431003e017637b80558aa6010e25684c8806310c425085530991005637a800300861b8c036801506861dfa00ac00300021bd401d835d06c21bac02186e3073a155c00b80b508621b7436980150aba17e439a85f10cb201b437a86e3016a22ac018854b0dee1e4c45083c707b6103200ac43102120e740a881a3065612542648015095a15241f3403b8dea00041f48003007615bc37c846b0dee10dc02a801f0dc601b405a83430efe17c42fc85f70e1619642db87350bd6186c487863b083e12241e980870da601ac0cc83a71086128422e80e700ba1bac42480a680bb0a0402e80a880d71f4c035810c810f10dc001877f0bf21cd431d83d3016a1c2c30d85b700020fa40d188ab050a01ae1d480eb00fa04bc154873c803f0004001839d0426081419a834f06b21bac36981a300d61b5c183801e80d7000c05781a3086e0ab41d486170c32186c38a88510b6a107c14281ad0166039c42f84931092099c28b85c880ab1bd4000803b0ade1be423586f7086e10c40018109073a0d741cf83a50746157402a86e300da02d43bf87d30b2617c42fc85f70062038c32c87350b16228431d83db078e103c27c85090dae0c743e0405586c2) (ReplayFast.packedGroup 6 0x624003800b042a096c127805a804f1b5c02880270dea0d5406540278dae014418580c100f6152c37b810303e2007c36682850da602bc1aa80f3012a1e4403a828f119e009c3f886f281870d5414740c181a6014204bc18f090d019e36b82bd00a3007c36680310de1012e2fc85f70e6a1c6c4614031800200c2017c8f101761cc200fc6d7001a1bc40008834801f0784109822a801b0034068800f0de6007c028895c803f003c3798057061e030400f877d05fe1fc200fc00d001e1bcc02b80c101fa0e4c075400d847e0344025807b0dc607c4268800f0de6040437b805703da1b4c00686eb005e1bd407084370176030401085f10bf202d439a86fd11e20e0400f402f81a2003c379843f005e014415a402f801e1bcc23a8181046a06b2006c04b001e1bcc0688067005e003404b802b08ea114a04bc0d100960dd4369823f00f6003c379805701c2030404b883481830c3c3c889630259025e00786f302021bdc37a8437047e0344025807b0dc6038c00f84a311e2221c22e406781a2003c379805183ca06b2025c00f0de6040437b805701a207b418780c3118203ec37186f50f22258c14c812d013a030404b86d311e2195c2fd80210dd60dd41a6832c80430b140bf400f8a9603440f681f1001e038c07e83930042047437b83dd09a213ec02586f503be066c37e808f1032196a025c3dd0fe623ac26884fb040100860108051001e04540e181cf01f603440f8823f0dee01ec36986e307ba0fa4467811900961bd2010c00f07d203440f681f1061e008408b86f711d2117c37a4051801e01443be8067003d01460288067861e04dc00780fd0726066c0f880d10056003c07e839301f6038c0f6830f0dee003437e83dd0cfe023c27c865b09a22062028c30f026e003c07e8393051e07ac10f816f1001007e18780fd07260a5a007c30f0f22258c028813501a20c3c007801f0606094414b401f801e1df415d80d10f22258c1878051025a00ac14782870fea05b4033400f861e1e444b18051025a15141f48239001e033c06287a106fe0dd4116801e80a30344187825300a21df418140d1861e07c408d80d7030608c40da819d025a0af40e083c306ea098c27c809d066a0ad437980d10dd61b8c26883cb058a027e104809e833b060c08d830f00a2095c0ce429980ae07f409a41b5830608d40da41838236035c18782b107260ed40c141b581fa0bfc38e807482370a6408d418192c60c3c0da818102610ad600786f485630c3c12d811b00a206720dec1cd037a01d2154c2b10552161a156c22b0452079c23e42a583ba079c10f42a3887603bc22e4299856a258a012c171004a05ca14bc1cf07850a3e18582bd051e0ef2064c48306610206003800b0192020422a81dd07ad06be0ae87708187030c07d81ae8393072403a410386fe040c18142958a4e15b2148c2bf02150a3e3be81d101ad0a36304823c851704fc3864289840a088a0dfc1bf03a201d2143c1eb03de0672132c1d1037e0992142c3530d41067e48d86f481bb054406e4197833e065a13cc1bf00e909d60f5876684e70f2c4124271892e088c0f3886084cb01d431a81550a6109260fe81cf043d08f61a080b082370c5c08d419f861a067a0d6c509035906d618b81b482030c3408040d78616035a035c34300d5011e23a8046847312dc23c4237896e11ea0eac4b703a9075e25b81d6846712dc23f422d896e12d2115c4cd0df108a626586f88447132437c421f899e1be20e6c1cd0df107460e886f8837306e437c41bd837a1be20dfc1bf0df1086e25686f88427125437c420f898a1be20e7c1cf0df1083623286f8841711b437c420588d61be20fec4770df107e626186f883df131c37c41eb886a1be20f3c4310df1078625786f8838b071437c41c983921be20efc4730df1077623886f882230d3415e811083b70d2439d41ad857a06b208dc963046a046c3c841c18a120e820dac1cb045106c614c894c835f0c243c8822d12c61df43f1812c835b0c5c3f7419f833e06a60dd8634834f02f40a1410786160d3408383750eda0efc15a86ee8163005405841a3806e0cb20cfc197077a0df44b1419d8efa0f0a00dc3490035066e1868804832f0c341df83c505821df20c2c2a50f4d060e07e8302830303f403a417f867e0b7a0bec3dd0fe623ac3e2417b84420b0c17b87fd02fe1e9c496828900fa24d20bcc299047502c61a080b082ef0d2449d416b86aa0c441e241618a420e0c2b6410b89ce042a0aec2370df5055e1f186fa82ab147c37d41538a821bea0a5c4e70a15052628186fa828b139c11e414389ee1bea0a0c51d0df504ee27a86fa825f139c1f3410180ae0404097879112c504764b1811d0f2104ce02b831704c504be23787f682570d342aa412186ae0c02088c3170165043602b82870f39042e21980710a12148a083c34d11b103ae1ab83ba81d311a422840e5881e04ac20540db81d2066c08640d991aa120c14f40d7878a0efc1bf839281a70d5441f40c7834a051a014c02907b102d6162854f0d2902ce1e283bd039600da058c54f0646170c09e813f0d3102ae0e583c4815303b4090403180621bf2053c2c5124902860568876810f10dc3278086813f1ea416f4091886614c2047c4a308c102361628209067a0b62043c0af10ed01b6003800b01f20854061812c806b))) (q (q (ReplayFast.packedGroup 6 0x1b4a012c8930cce244a00dc5010de5003e00d800f0dfa0094366804f0dea084c03f87990dc60174375833d108217e439a85f10a9e067c0f3808501c2134405a843700ca1bda042c659058a087c115820509421bdc21b85f301ce107c034804d09250176109812b00fd006e109807f0f320094371804f033e082437a805d0de61b4c1e5801b0103012c2fc85f70e6a1c6c08284e280cb086c144405d84261de403f4025842601fc3bc80250416084c03f80c90f32013c02e4025842601fc06481cf0f32013c076821f045207ac242802500bb1b4c37186f70de6017437a402586ae05cc012806480bb02ec12c8102809f01fc109804f0192077c4a5404f810201fc4a9834d066a1ebc36982130f32003c37e86cd0dc61bac37b8209015a00842fb871b00ba1bcc0ee82a500b6013c070405d815a082401085f70e360174058836d01510206109820d0186218203fc00f021e1bf2030c26904d61c32024c4d309bd005e19a835702021c62007c1e10426003c03082750529003e00781e1042609c406582230dea1bcc2128048801f0784007842503ce151400b81df0de61bd4024c1530e220f7426884fb04e5005e2a186cd001e07e40f381eb03de054c15689530fca149c297852b0ada08bc0c880750542005c1ad831b02d2023446586f70dae0204374401792a61a7403f400f809215b4290801700ea003c1078187090d005e007806f0092150c2b686f10a4215140a98199041e02640de8089010a155436986cd0a4a0cd400b84870dea077403f831b01a61b5c06880810ded034636c81fb01a2051a040c8630de501fe1a78081029d0126378804900fe005c36681cd001d01fe024807f0dea254c19487e480ff1514389404980921bd44a9849703be08ac0c581d302ca1f92024c21302a61bc400b86cd03fa1bcc1c8822f04560a6c02481c50252049c2b5828305421b4c388853109f2052c12d81ed07ba10dc26883cb02fa0b1c4138825092201fc37480f10245043e00086f0821704c4200812c820f027406687bd0da5041629c84db0891040e05d801a819f033c36940ed842603b2049c3430692024c3694101815a1b4a026c5510c9100f60ff854f09fa1344110804d06da0b2c2ff8603007a1eec2f7886d04d2167207ec71b103d03ee1a580b280f703c403d40b381f602cc160803681f70efc0d480b281e70b0c492401389fa004a069c0d304c1025638a867b088e14e440f4053826a025409b40138442014c101868f0bf6181c2f187d7002605ea076c21b045103860f3814904c902360ee849711e5020e070808d01061b8c37e80010f321bc2064c1e70491020e4b0808d0dc6038437e80010de20d544a980c90dd60d042a7836d05961224121824104420874109808304d603b4157828100c6009c31b86af0c161ad42b440ed8dea153c16585e50bd21a4c37b84370d2a136c22d40838b86020c13d40c982a2023437180e10dfa0004378834b12a6053424187fb01920a7c06c837705da0c4c409826e811b088404686930ded023607086fd0586000437882430482023437a809312a61b4c19a834d03b61bac2f885f706da18242f580f2811b038437e80010de2088428086f30586091410c843701da01a407d80eb0da6070c25180fd0cc617ec04687d70dd6027413640fd90220a8c14e40fb83ce073c0fe8213043d03b621f86cd033e03b408740f3804e0a02075c34912050386110815281430284056891081af0b1419f890281a719fc0a240d18dce1b52065c1e704450316165836d0b85030e24b81e70436088a060c1a10366166a05fc29303e902c60f886e8813f0d042a788c7002a0a2a04cc1b90391024e37a875d06ae1bc2045c0070dd1000e39e8373000501ee1b182f48033072c160808a8027004c00c824c80cf0b3c0b3406182c206fc115405b892e113a028c09301da10f2013c06100be007e16580b08017145413585110c26170a003c6d700a2002c061800b0dae001c02881f1003e152c09786f7042e034c1aa825304aa084406580f30dea08dc04e8795017e1bca005c5450dae007c0f8806700a2001c00586cd0dea1b8c11a830b003a0d5c1a686d30dd6016c379802702160f0c03a818d030e1f9203bc16302be018403d405b815a082401085f70e360172013c2910ef900764a986f480171b8c11a830b0d9a009c0058381003900ce01786f6804f041c37581b70da60cfc1628209005e25b200ec6fd020e1bac0db86d3067e0d743be807705220074379400b818209e41e1400780a2019c0f8801f0dae009c37180070dea067c00583750dd60b143be830b0fe21bcc26884fb0065002e185854b0dee10dc36685450dfa026437183c300160664244805b121e0cd41ab834d0c9a195c36986eb016a17ec2e384d909ae00840b1815f040e01ee031828a8017152c2a2830b06060f0c0c4800b045a121a02dc30b077900ce1e5833d013d001e01386d700a2019c0f8801f0d9a01ec062830b0606152c1e18189006601d440e800701a21e1c02d825b092e100a068c30b06060254346825d04b6101c20440c586161b3403d87f10616030403783030a9608cc40e8105000e23a2060c1d1078501ee371830b06ba1df41c0837500ee1bf437587f1036e254c37986d3066a007605682c509a2082427d82df003a0a342f8400b86160c0c1e1803303a2) (ReplayFast.packedGroup 6 0x142402b8315007e097c07c8706800b12342848057047e001c18a81c101a60b94383807100e603c40918005021e014c096842509421da407188db0975013601c800f091a00d42848057047e022c165800700760c541a381ab008a0adc3cf829b032604d401f812d0ed2051404e843703b2111c3268657009a171c03b405581aa00d43cb824707ad01161c780d2807f00d418a80570a12098412f879f05ca1c1c0368187013500ee01886cd007200d400786e300761bd40738209047e022c06585f70e3600fc31186f2807f134402b84750a12039409788bf082100ee11f808b0dc60b0c07580368073011437880310d9a1b8c10486f1006a08fc007808b00d617c42fb87270e3600e431e8217007610fc24b80cf01d21e5c22883c70eee138c1f284d101d900ee378823f011601ac2f88727007218f437a80e7044e089401b806b0be21c9c320870b0c360b0c1a1843700f603bc034857b0aee0aa406083a880730d7c01d86ea806f039437b40358dae1bc441a86e91102039a014c5090219009606c88f6804718d4055401b8576006608080ff00e90056375833d0dc50046073801b00220d5408d834d002a052400c8635012214c403a81f1004601540a1821702ba0202011c0d7001d006600c802300e6006c00c801102360d3419a801502921acc3498025005200d41ed83f9013a00dc007804b0dd61b5c3668209058a031c01c803e80ab0fdc1fe805a806f11d44b1805b07f60fdc09a83b90a6100a639f8028806b006c00a81490286085c349802500220d3402581f100fd0096008835502360d3405e800e8037149c00d4023832a025a00dc01900220d5408d8335002a0524007801b006a009401b8467004500fe0d2820905c21f4c2f885f70dd61bdc36b803f0c1219642f5871b047a023c061836f10bd00de44d805b07aa03744628693022a01bc02c813b0825009601a801b00220d3419a801508ea016c1e381f10096015437586d70dd200940944035803600540a4813b005211d445d40298d26004408d8335001e008e02586f701621b3410480a0803700441aa811b069a00540a4800f0036055c05e401b8046006c23780bc80371a4c11b40198aa6004600a800f12a600641ed81570022006c2aa848912c202f437a83130dee00a405786cc8037004400a80190276155424187fb03460edc04840118aaa006c1e283bd0316004406c803502aa07c408b403592a6005400c801b00221bd41e283bd031615544b0848902ae0f6c0a4800f0a6202441fe83ff024e1df43c68035013a00da008c00f002a254c00c855512c2120c00d83c502ae04ec04880110179006e2aa8961002a00640ab8953001e0af4041808503e2006a042c2e70f1e1c9401580de810718d415c85550912005400c815707b6254c0078963077e064c085809d0dea00de37b80298946222200cc953002a0524007869303e215544b08019011200a401182370166258c1e282bd010a02f2014c4330a5e1eb403a40198aaa120c4b081f10d26254c00a8149001e006411b80230866149c0d1814303d202f418880830012241200cc55512c21a4c4a98015001e0c4c05e87fb006e0edc04883130aaa120c4b08693002a254c0a4800f0a4e02640118405005200640d180bc810700544a98149001e08ec0bc807100e6022404183c1065e049c18980d78d2602f637a86f70dd6035c371407f8dae1bac03f86e881031b5c37586e900fe1b8a00dc6e30dea1b5c36686f7110a1ba200ac01b002a012e371835512a5005600d800f0de6254c19a834d02361bac10482c50162076c1b6854f0be217dc30487530bd603144638027002a09ac1338139027e04f414088ef0fca12842b4884d0496123c2d0404986da153c2f885f70c121c6c4638015009204fc47784e480371bcc00d804b0dae02c416182bd001e1bd41e580a302360204099819e8103082404087aa8147082405d87bd06921cc2025c01b0dc61b5c00383550f320af4098831102d6047c1de818b017a036408b401f8dc60d5416e401b8de6006c02586f5009e028c05c80af0dc607c4366835507961ba4189808d03fe0bbc375860d0bd20d041b682af003d04864b085548147003c37a848d03fe2162025c04b013a1bd40cf83cb017604740e3811b12c21a0c09085fb01461ecc375404b8412003c37a83cb1062012c42c86cd0fae1234374811b032d02563cc8489012904ce18b811d078904c6188878e8123052404840ed81da069a095c46f025d03a606780e88253080c2c681c6800b1e7c002412782a20752091c15103ad037e0a880de824305c4369411d83861b4a08dc3570da504661a986d2819b033436941178aae0e6a08ac5570459043e2b686fc820b12cc37e4101870a1bf207fc3830df903ee25886fc81ef0dec37e40f18a421bf2076c1410df9039e0a986fc81cb150c37e401f8682007a013c341004d002e2a8800a81b30d3406c40e1891a038205ec0bd035d038605781a502c5034622c83e900ae01043ba8133072606ec07f40cb868622da03ec07d07e903260568176818707fc26a826905a207cc0f1824304f502a62c387610af609ac169882e8133149c29280e4811b0c4c07d40898572020c1de40858626258c1e28529028606c4173408382aa0a840a140258106009203fc33d00490196371834b01ed0176246804f8242)) (q (ReplayFast.packedGroup 5 0x1bc2001c0030dc6005400280010de20074008834d0dd6002c10480190042029405b82c5000a153c1a482090ca219e43418609005a17b4004857b055e099c11e83710b0d002e371800500021bc4001801d069a1bac00884d10dea003c00a834901160db400586cd015a005c0d286750be217e430480b505ae0314013826b02c6123c028863880170014045836d00021bc436b82bd0dc60b14008800f002a0d24104831700521bcc27d80490f5602dc002854f09a2002c31186790cfa1824191809f02b60f2401840038dc6005400280010de200440018103003317dc38d80788007003c3718015000a0004378801100361bcc24680bb0692082436b808b05861eac01785f10bf21bdc39385b705ae006436680db01c20494063805f0005006628482bd000a000418b81110082015c0d680d10dd61e7410b802b02e900560028001009e1bc2006c31302320334174400581ce003c0028015106a0034366801905aa012c37486f5010e00da00cc3550241005600a86e3001a006427e84d10d9a032407e85f68033013c0024015801e001400686e304121b340458015087e254c049811b014200da00ac6cd0412067c37a87ab0f8600da006c005001a0c4c1aa8019077a06a41df40138d0e18b401a400d80260034002800f0dc61bcc00a834900361bd44a9834d014e1baa00dc209091a028c29e82c6802b046c08e86e30412254c0cb86f50dd20acc00a85dd030a0f02009c00d0de61b5c04586e30412188c161800500361a0c2fd81da801b004c0028355001a065c374400d800a003400986d706261e641aa872f0902144c08780198202008c00c4013801a004c37183490dae03cc41a86e88027001400683e90dae1b8c08e81090236065c37480130a2600541e0810f020a18d200ac6e306ba03dc00a887a801b001401d8057062e003415e8509008a034c00282bd062e0ef41aa8005001a1ba4078810f057a142418b83bd038207b402b800f0dc61e7416183350aa6011c07d80330de900ee02b8317001a047401d401b823a0c5c08d83bf003604ca01dc2bd0a1201141e1403989a2010c47a40358796123426887c510fe19e434186810cfa14d421c86090bda1cd43de80b90062018419383210012056409e80bf03ee09f403e80a88063018c2138422801309fc0ac8326800b1bc400280310d99001601d80050012015437a4009800a1bcc00780350076039c18a8039091a002417581ed058e10dc01b400984ee041a002c03b000a1bd43bb82aa800b00d42848057001e00ec11f80070f360d3c07386eb007206ac21f804d000a0adc3cf803f028a00241ec852f082a04ac207403f806a) (ReplayFast.packedGroup 3 0x3c00486cd000a0004378800305aa0d540258011003a04840d28007047e13f401c800b0dd20c14042400b802213f416a8355024202bc0028221007a1bac032835d012a1f1c2ff85b3054e0bcc08980db11f9001e00086f106aa048436b800706220af40b583bd004a062c08b8071024d00260048109000a0004378800305aa0d5400f8011003a07fc046819709fa017437586e906820b2c00582c90025002e08482d5003e0884002836d05960d042a784d1001619e439386090d0a019c34a82fb0646203421b813d07be1b0c07a400b82120b5403c801e8013000c0028001001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2202838 : (runProg 6 (evenMask 217) (s2202838,get4 s2202838 0) p2202838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h118 h120 h122 h123 h124 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u22 := (R (R (R Z4014 u60 60) u86 86) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have good : Claims4 f s2202838 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z878,Z1853,Z3575⟩,⟨(R u7 Z344 7),(R (R u22 Z1102 22) u54 54),(R u109 (R u101 Z2304 101) 109),Z3782⟩,⟨Z529,(R u123 Z1387 123),(R u50 Z2663 50),Z529⟩,⟨(R u7 Z723 7),Z1586,Z3327,(R u7 Z723 7)⟩⟩,⟨⟨(R u65 Z64 65),Z926,(R u37 Z1912 37),Z3619⟩,⟨Z443,(R u71 Z1172 71),Z2382,Z3835⟩,⟨Z584,Z1469,(R u120 Z2841 120),Z584⟩,⟨Z768,Z1614,Z3388,Z768⟩⟩,⟨⟨Z160,Z974,Z2126,Z3674⟩,⟨Z467,(R u120 Z1228 120),(R Z2461 u44 44),Z3942⟩,⟨(R Z620 u5 5),(R u22 Z1508 22),(R u123 (R u121 Z3036 121) 123),(R Z620 u5 5)⟩,⟨Z795,(R Z1656 u128 128),Z3452,Z795⟩⟩,⟨⟨(R u22 Z264 22),Z1021,(R (R Z2195 u44 44) u59 59),Z3722⟩,⟨Z491,(R (R Z1314 u28 28) u58 58),(R (R u50 Z2565 50) u58 58),Z4026⟩,⟨Z677,Z1557,(R Z3232 u59 59),Z677⟩,⟨(R u1 Z827 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3512,(R u1 Z827 1)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u50 (R u22 Z882 22) 50),Z1864,Z3589⟩,⟨(R u71 Z368 71),(R u7 Z1137 7),Z2329,Z3787⟩,⟨Z546,Z1423,(R u120 Z2692 120),Z546⟩,⟨(R u71 Z736 71),Z1591,Z3333,(R u71 Z736 71)⟩⟩,⟨⟨(R u65 Z68 65),(R Z938 u3 3),Z2026,Z3651⟩,⟨Z450,(R u22 Z1184 22),Z2401,Z3861⟩,⟨Z591,Z1476,(R u120 (R u118 Z2889 118) 120),Z591⟩,⟨Z773,(R Z1627 u28 28),Z3424,Z773⟩⟩,⟨⟨(R Z164 u3 3),(R Z992 u28 28),(R (R Z2141 u44 44) u58 58),Z3701⟩,⟨Z476,(R u57 Z1245 57),(R Z2482 u128 128),Z3951⟩,⟨Z631,(R u22 Z1517 22),(R u123 (R u121 Z3040 121) 123),Z631⟩,⟨Z799,(R u50 Z1724 50),Z3465,Z799⟩⟩,⟨⟨(R u7 Z304 7),(R u22 Z1028 22),Z2253,Z3757⟩,⟨Z499,(R (R Z1337 u89 89) u122 122),Z2601,(R (R Z4047 u60 60) u124 124)⟩,⟨Z684,Z1563,(R Z3237 u59 59),Z684⟩,⟨(R u65 Z849 65),Z1818,Z3530,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z904,Z1868,Z3595⟩,⟨(R u1 Z398 1),(R u7 Z1148 7),Z2347,Z3803⟩,⟨(R (R Z571 u28 28) u44 44),Z1431,(R Z2722 u54 54),(R (R Z571 u28 28) u44 44)⟩,⟨(R u71 Z745 71),Z1597,Z3339,(R u71 Z745 71)⟩⟩,⟨⟨Z141,Z945,(R u120 Z2054 120),Z3656⟩,⟨Z454,(R u22 Z1196 22),(R u109 Z2420 109),Z3880⟩,⟨Z595,(R (R Z1498 u89 89) u125 125),(R (R u120 Z2910 120) u128 128),Z595⟩,⟨Z777,(R Z1631 u28 28),Z3432,Z777⟩⟩,⟨⟨Z184,Z997,(R (R Z2166 u105 105) u122 122),Z3710⟩,⟨Z480,(R u57 Z1253 57),(R u57 (R u50 Z2490 50) 57),Z3965⟩,⟨Z652,(R u126 Z1536 126),(R u57 Z3123 57),Z652⟩,⟨Z804,Z1730,Z3500,Z804⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1073 u69 69) u86 86) u117 117),Z2260,Z3761⟩,⟨Z512,Z1341,(R Z2618 u59 59),(R (R Z4076 u60 60) u124 124)⟩,⟨Z701,Z1569,(R (R (R Z3285 u56 56) u60 60) u62 62),Z701⟩,⟨Z866,(R Z1842 u44 44),Z3563,Z866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z919,(R u37 Z1906 37),Z3615⟩,⟨(R u65 Z424 65),(R u71 Z1161 71),(R u126 (R u109 Z2365 109) 126),Z3823⟩,⟨Z576,(R Z1442 u124 124),Z2824,Z576⟩,⟨Z758,Z1604,Z3382,Z758⟩⟩,⟨⟨Z155,Z954,(R u57 Z2074 57),Z3665⟩,⟨Z458,(R u120 Z1217 120),Z2439,Z3884⟩,⟨Z599,(R u22 Z1502 22),(R u57 Z2926 57),Z599⟩,⟨Z788,Z1643,Z3439,Z788⟩⟩,⟨⟨(R Z188 u67 67),Z1008,Z2170,Z3716⟩,⟨Z485,(R (R Z1310 u28 28) u58 58),(R u57 Z2503 57),Z4017⟩,⟨Z657,(R u126 Z1545 126),Z3215,Z657⟩,⟨Z811,(R (R (R Z1763 u97 97) u102 102) u114 114),Z3506,Z811⟩⟩,⟨⟨(R u7 Z338 7),(R u22 Z1088 22),(R Z2270 u124 124),Z3775⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),Z2647,(R (R Z4150 u60 60) u124 124)⟩,⟨(R u7 Z713 7),Z1582,Z3321,(R u7 Z713 7)⟩,⟨(R u50 Z873 50),Z1846,Z3569,(R u50 Z873 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u50 Z879 50),Z1858,Z3577⟩,⟨Z360,Z1129,(R u109 (R u101 Z2311 101) 109),Z3783⟩,⟨Z531,(R Z1388 u89 89),(R u120 Z2679 120),Z531⟩,⟨(R u7 Z725 7),Z1588,Z3328,(R u7 Z725 7)⟩⟩,⟨⟨(R u65 Z65 65),Z928,(R Z1931 u54 54),Z3620⟩,⟨Z444,(R u71 Z1175 71),Z2388,Z3837⟩,⟨Z587,Z1470,(R (R Z2858 u103 103) u117 117),Z587⟩,⟨Z770,Z1615,Z3390,Z770⟩⟩,⟨⟨Z161,Z977,Z2135,Z3675⟩,⟨Z469,(R u57 Z1239 57),Z2472,Z3944⟩,⟨(R (R Z621 u5 5) u45 45),(R u22 Z1511 22),(R u123 (R u121 Z3037 121) 123),(R (R Z621 u5 5) u45 45)⟩,⟨Z796,(R Z1657 u128 128),Z3454,Z796⟩⟩,⟨⟨(R u22 Z267 22),Z1022,(R Z2218 u105 105),Z3724⟩,⟨Z493,Z1326,(R (R (R u50 Z2566 50) u54 54) u58 58),(R (R Z4031 u60 60) u124 124)⟩,⟨Z678,Z1559,(R Z3233 u59 59),Z678⟩,⟨Z833,Z1799,Z3515,Z833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u50 (R u22 Z883 22) 50),Z1865,Z3591⟩,⟨Z386,(R u7 Z1139 7),Z2340,Z3789⟩,⟨(R Z568 u44 44),Z1425,(R (R Z2697 u114 114) u124 124),(R Z568 u44 44)⟩,⟨(R u71 Z739 71),Z1592,Z3335,(R u71 Z739 71)⟩⟩,⟨⟨(R u65 Z69 65),(R Z940 u3 3),Z2029,Z3652⟩,⟨Z451,Z1187,(R (R Z2404 u39 39) u45 45),Z3866⟩,⟨Z592,(R (R Z1495 u89 89) u125 125),(R u120 (R u118 Z2897 118) 120),Z592⟩,⟨Z774,(R Z1628 u28 28),Z3425,Z774⟩⟩,⟨⟨Z181,Z993,(R Z2142 u58 58),Z3703⟩,⟨Z477,(R u57 Z1248 57),(R Z2484 u128 128),Z3953⟩,⟨(R u109 Z635 109),Z1527,(R u123 (R u121 Z3041 121) 123),(R u109 Z635 109)⟩,⟨Z801,(R u50 Z1726 50),Z3467,Z801⟩⟩,⟨⟨(R u7 Z314 7),(R u22 Z1032 22),Z2254,Z3758⟩,⟨Z500,(R (R Z1338 u89 89) u122 122),Z2613,(R (R Z4062 u60 60) u124 124)⟩,⟨Z690,Z1564,(R u123 Z3255 123),Z690⟩,⟨(R (R Z859 u89 89) u113 113),Z1825,Z3531,(R (R Z859 u89 89) u113 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z913 u86 86) u114 114),Z1869,Z3596⟩,⟨(R u1 Z402 1),(R u7 Z1149 7),(R (R Z2353 u45 45) u62 62),Z3809⟩,⟨(R (R Z572 u28 28) u44 44),Z1432,Z2806,(R (R Z572 u28 28) u44 44)⟩,⟨(R u71 Z748 71),Z1598,Z3341,(R u71 Z748 71)⟩⟩,⟨⟨Z152,Z947,(R u120 Z2056 120),Z3658⟩,⟨Z455,Z1199,(R u109 Z2424 109),Z3881⟩,⟨Z596,(R (R Z1499 u89 89) u125 125),(R u57 Z2923 57),Z596⟩,⟨Z778,(R Z1632 u28 28),Z3433,Z778⟩⟩,⟨⟨Z185,Z999,(R (R Z2167 u105 105) u122 122),Z3712⟩,⟨Z481,(R u57 Z1254 57),(R u57 (R u50 Z2493 50) 57),(R (R Z3977 u60 60) u124 124)⟩,⟨Z653,Z1538,(R u126 (R u118 Z3204 118) 126),Z653⟩,⟨Z805,(R u50 Z1732 50),Z3501,Z805⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1075 u69 69) u117 117),Z2262,Z3762⟩,⟨(R Z514 u3 3),(R (R Z1363 u28 28) u59 59),(R Z2620 u59 59),(R (R Z4111 u60 60) u124 124)⟩,⟨Z702,Z1571,Z3317,Z702⟩,⟨(R u50 Z868 50),(R Z1843 u44 44),Z3564,(R u50 Z868 50)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z921,(R u37 Z1907 37),Z3616⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1163 71),(R u126 Z2367 126),Z3825⟩,⟨Z577,(R Z1443 u124 124),(R (R Z2829 u39 39) u56 56),Z577⟩,⟨Z759,Z1605,Z3384,Z759⟩⟩,⟨⟨Z156,(R Z964 u67 67),(R u57 Z2080 57),Z3666⟩,⟨Z459,Z1225,(R Z2457 u44 44),Z3885⟩,⟨Z600,Z1503,(R u57 Z2927 57),Z600⟩,⟨Z790,Z1653,Z3443,Z790⟩⟩,⟨⟨(R Z189 u67 67),Z1017,(R (R Z2191 u44 44) u59 59),Z3718⟩,⟨Z486,(R (R Z1311 u28 28) u58 58),(R u50 Z2544 50),Z4018⟩,⟨Z659,(R Z1547 u86 86),Z3219,Z659⟩,⟨(R u1 Z814 1),Z1765,Z3508,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 Z339 7),(R (R u22 Z1098 22) u54 54),(R Z2272 u124 124),Z3776⟩,⟨Z522,(R Z1367 u59 59),(R u50 Z2650 50),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u7 Z714 7),Z1583,Z3322,(R u7 Z714 7)⟩,⟨(R u22 Z875 22),Z1848,Z3570,(R u22 Z875 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u50 Z880 50),Z1859,Z3578⟩,⟨(R u71 Z365 71),(R u7 Z1132 7),(R u109 (R u101 Z2317 101) 109),Z3784⟩,⟨(R Z541 u67 67),Z1421,(R u120 Z2680 120),(R Z541 u67 67)⟩,⟨Z728,Z1589,Z3331,Z728⟩⟩,⟨⟨(R u65 Z66 65),Z932,Z2011,Z3644⟩,⟨Z446,Z1182,Z2389,Z3841⟩,⟨Z588,Z1471,(R u120 (R u118 Z2886 118) 120),Z588⟩,⟨Z771,Z1616,Z3395,Z771⟩⟩,⟨⟨(R Z162 u3 3),Z980,(R (R Z2138 u44 44) u58 58),Z3689⟩,⟨Z470,(R u57 Z1242 57),Z2474,Z3945⟩,⟨(R (R Z625 u5 5) u45 45),Z1512,(R u123 (R u121 Z3038 121) 123),(R (R Z625 u5 5) u45 45)⟩,⟨Z797,(R Z1658 u128 128),Z3456,Z797⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z1023,Z2250,Z3746⟩,⟨Z496,Z1331,(R (R (R u50 Z2567 50) u54 54) u58 58),Z4034⟩,⟨Z681,Z1560,(R Z3234 u59 59),Z681⟩,⟨(R u65 Z840 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3527,(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u50 Z884 50),Z1866,Z3593⟩,⟨(R u1 Z392 1),(R u7 Z1145 7),Z2342,Z3791⟩,⟨(R (R Z569 u28 28) u44 44),Z1426,(R u37 Z2712 37),(R (R Z569 u28 28) u44 44)⟩,⟨(R u71 Z740 71),Z1594,Z3337,(R u71 Z740 71)⟩⟩,⟨⟨(R u65 Z70 65),(R Z943 u3 3),(R (R Z2034 u39 39) u56 56),Z3653⟩,⟨Z452,(R u22 Z1193 22),(R u109 Z2409 109),Z3868⟩,⟨Z593,(R (R Z1496 u89 89) u125 125),(R u120 (R u118 Z2898 118) 120),Z593⟩,⟨Z775,(R Z1629 u28 28),Z3427,Z775⟩⟩,⟨⟨Z182,(R Z994 u28 28),(R (R Z2143 u44 44) u58 58),Z3707⟩,⟨Z478,(R u57 Z1250 57),(R Z2485 u128 128),(R (R Z3957 u60 60) u124 124)⟩,⟨(R u109 Z644 109),(R u126 Z1530 126),(R u57 Z3116 57),(R u109 Z644 109)⟩,⟨Z802,(R u50 Z1728 50),Z3477,Z802⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1060,Z2256,Z3759⟩,⟨Z503,(R (R Z1339 u89 89) u122 122),(R Z2615 u59 59),Z4067⟩,⟨Z695,Z1566,(R (R Z3261 u125 125) u128 128),Z695⟩,⟨Z864,Z1831,Z3534,Z864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z915 u86 86) u114 114),Z1870,Z3613⟩,⟨(R u65 Z415 65),Z1151,(R u126 (R u109 Z2358 109) 126),Z3820⟩,⟨Z573,Z1434,Z2817,Z573⟩,⟨(R u71 Z749 71),Z1600,Z3351,(R u71 Z749 71)⟩⟩,⟨⟨Z153,Z948,(R u120 Z2057 120),Z3661⟩,⟨Z456,Z1213,(R Z2433 u103 103),Z3882⟩,⟨Z597,Z1500,(R u57 Z2924 57),Z597⟩,⟨Z785,Z1634,Z3434,Z785⟩⟩,⟨⟨Z186,Z1000,(R (R Z2168 u105 105) u122 122),Z3713⟩,⟨Z482,Z1288,(R u57 (R u50 Z2497 50) 57),Z3982⟩,⟨Z654,(R u126 Z1539 126),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z654⟩,⟨Z806,Z1753,Z3503,Z806⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u22 Z1079 22),Z2264,Z3763⟩,⟨(R Z515 u3 3),(R (R Z1364 u28 28) u59 59),(R u123 Z2637 123),(R (R Z4137 u60 60) u124 124)⟩,⟨Z704,Z1580,Z3318,Z704⟩,⟨(R u22 Z869 22),(R Z1844 u44 44),Z3566,(R u22 Z869 22)⟩⟩⟩,⟨⟨⟨Z61,Z922,(R u37 Z1909 37),Z3617⟩,⟨Z440,(R u71 Z1167 71),(R u126 Z2371 126),Z3830⟩,⟨Z579,(R Z1446 u124 124),(R u120 Z2837 120),Z579⟩,⟨Z761,Z1606,Z3385,Z761⟩⟩,⟨⟨Z157,(R Z969 u67 67),(R (R Z2086 u33 33) u45 45),Z3668⟩,⟨Z460,(R u120 Z1226 120),(R Z2458 u44 44),Z3886⟩,⟨Z602,(R u22 Z1505 22),(R u57 Z2928 57),Z602⟩,⟨Z791,(R Z1654 u128 128),Z3445,Z791⟩⟩,⟨⟨Z247,Z1018,(R (R Z2193 u44 44) u59 59),Z3719⟩,⟨Z487,(R (R Z1312 u28 28) u58 58),(R (R (R u50 Z2562 50) u54 54) u58 58),Z4019⟩,⟨Z673,Z1553,Z3221,Z673⟩,⟨(R u1 Z817 1),Z1773,Z3509,(R u1 Z817 1)⟩⟩,⟨⟨(R u7 Z340 7),(R (R u22 Z1100 22) u54 54),(R Z2273 u124 124),Z3778⟩,⟨Z525,Z1373,(R u50 Z2651 50),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u7 Z716 7),Z1584,Z3323,(R u7 Z716 7)⟩,⟨(R u22 Z876 22),Z1849,Z3572,(R u22 Z876 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u22 Z881 22),Z1860,Z3579⟩,⟨(R u71 Z366 71),(R u7 Z1135 7),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3786⟩,⟨(R Z545 u67 67),Z1422,Z2683,(R Z545 u67 67)⟩,⟨(R u71 Z733 71),Z1590,Z3332,(R u71 Z733 71)⟩⟩,⟨⟨(R u65 Z67 65),Z935,Z2022,Z3647⟩,⟨Z447,(R u22 Z1183 22),Z2392,Z3854⟩,⟨Z590,Z1472,(R u120 (R u118 Z2888 118) 120),Z590⟩,⟨Z772,Z1626,Z3417,Z772⟩⟩,⟨⟨(R Z163 u3 3),(R Z991 u28 28),(R (R Z2140 u44 44) u58 58),Z3690⟩,⟨Z472,(R u57 Z1244 57),Z2479,Z3948⟩,⟨Z628,(R u22 Z1514 22),(R u123 (R u121 Z3039 121) 123),Z628⟩,⟨Z798,Z1712,Z3458,Z798⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R u22 Z1025 22),Z2251,Z3756⟩,⟨Z497,(R (R Z1336 u89 89) u122 122),Z2594,Z4038⟩,⟨Z682,Z1562,(R Z3236 u59 59),Z682⟩,⟨(R u65 Z843 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3528,(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨Z35,Z892,Z1867,Z3594⟩,⟨(R u1 Z395 1),(R u7 Z1146 7),Z2344,Z3792⟩,⟨(R (R Z570 u28 28) u44 44),Z1428,(R u37 Z2716 37),(R (R Z570 u28 28) u44 44)⟩,⟨(R u71 Z742 71),Z1595,Z3338,(R u71 Z742 71)⟩⟩,⟨⟨(R u65 Z71 65),Z944,(R (R Z2035 u39 39) u56 56),Z3654⟩,⟨Z453,(R u22 Z1194 22),(R u109 Z2411 109),Z3875⟩,⟨Z594,(R Z1497 u125 125),(R u120 (R u118 Z2901 118) 120),Z594⟩,⟨Z776,Z1630,Z3430,Z776⟩⟩,⟨⟨Z183,(R Z996 u28 28),(R (R Z2164 u105 105) u122 122),Z3708⟩,⟨Z479,(R u57 Z1251 57),(R Z2487 u128 128),Z3964⟩,⟨(R Z646 u69 69),(R u126 Z1533 126),(R u57 Z3118 57),(R Z646 u69 69)⟩,⟨Z803,(R u50 Z1729 50),Z3479,Z803⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1072 u69 69) u86 86) u117 117),Z2258,Z3760⟩,⟨Z509,(R Z1340 u122 122),(R Z2616 u59 59),Z4074⟩,⟨Z697,Z1568,Z3274,Z697⟩,⟨(R u22 Z865 22),(R Z1839 u44 44),Z3536,(R u22 Z865 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z917,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3614⟩,⟨(R u65 Z418 65),(R u71 Z1158 71),(R u126 (R u109 Z2361 109) 126),Z3821⟩,⟨Z574,Z1437,Z2821,Z574⟩,⟨(R u71 Z751 71),Z1603,Z3353,(R u71 Z751 71)⟩⟩,⟨⟨Z154,Z950,(R u57 Z2067 57),Z3663⟩,⟨Z457,(R u120 Z1215 120),Z2435,Z3883⟩,⟨Z598,Z1501,(R u57 Z2925 57),Z598⟩,⟨Z787,Z1637,Z3437,Z787⟩⟩,⟨⟨Z187,Z1002,(R Z2169 u122 122),Z3715⟩,⟨Z483,(R Z1309 u28 28),(R u57 Z2499 57),(R (R Z3996 u60 60) u124 124)⟩,⟨Z656,(R u126 Z1542 126),Z3211,Z656⟩,⟨Z808,(R (R (R Z1761 u97 97) u102 102) u114 114),Z3505,Z808⟩⟩,⟨⟨Z334,(R u22 Z1087 22),Z2267,Z3764⟩,⟨(R Z519 u3 3),(R (R Z1365 u28 28) u59 59),(R Z2643 u113 113),(R (R Z4144 u60 60) u124 124)⟩,⟨Z705,Z1581,Z3319,Z705⟩,⟨(R u50 (R u22 Z871 22) 50),Z1845,Z3568,(R u50 (R u22 Z871 22) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z924,(R u37 Z1910 37),Z3618⟩,⟨Z441,(R u71 Z1169 71),(R u126 Z2374 126),Z3833⟩,⟨Z583,Z1468,(R u120 Z2839 120),Z583⟩,⟨Z765,Z1610,Z3386,Z765⟩⟩,⟨⟨Z158,Z970,Z2117,Z3670⟩,⟨Z461,(R u120 Z1227 120),(R Z2460 u44 44),Z3889⟩,⟨Z605,Z1506,(R (R (R u57 Z2929 57) u58 58) u59 59),Z605⟩,⟨Z794,(R Z1655 u128 128),Z3446,Z794⟩⟩,⟨⟨(R u22 Z261 22),Z1020,(R (R Z2194 u44 44) u59 59),Z3721⟩,⟨Z488,(R Z1313 u58 58),(R (R (R u50 Z2563 50) u54 54) u58 58),Z4022⟩,⟨Z675,Z1554,Z3225,Z675⟩,⟨(R u1 Z823 1),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3510,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u22 Z1101 22) u54 54),(R Z2274 u124 124),Z3780⟩,⟨Z526,Z1384,Z2657,Z526⟩,⟨(R u7 Z722 7),Z1585,Z3324,(R u7 Z722 7)⟩,⟨(R u50 (R u22 Z877 22) 50),Z1851,Z3574,(R u50 (R u22 Z877 22) 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2202838 ok2202838)
