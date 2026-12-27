import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s505260 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 106115691405495) (lf 68727060930605) (lf 123157516910646)) (node (lf 118209782210711) (lf 7969930299079227113608) (lf 16711876792) (lf 15034122336)) (node (lf 1026915284316102788) (lf 999917328870719638) (lf 3506497) (lf 1026915284316102788)) (node (lf 132504104607919) (lf 1013431976714764448) (lf 15301927012) (lf 132504104607919))) (node (node (lf 319495) (lf 175926223028256) (lf 139104127590573) (lf 131953878499386)) (node (lf 270363) (lf 14027432133) (lf 208915598770268) (lf 136354475212896)) (node (lf 1333091880732491784) (lf 136904298930389) (lf 3514795) (lf 1333091880732491784)) (node (lf 12550824099) (lf 1044961022799544484) (lf 1695896) (lf 12550824099))) (node (node (lf 92919001391241) (lf 1613893) (lf 13577312605488510795824) (lf 15033983072)) (node (lf 123708011454623) (lf 62128917192777) (lf 3219847) (lf 139654620758136)) (node (lf 1417261) (lf 68725987057755) (lf 3375481) (lf 1417261)) (node (lf 828762948696850582) (lf 136904835916005) (lf 109962437656616) (lf 828762948696850582))) (node (node (lf 14026940557) (lf 127008023060679) (lf 1040505) (lf 138551887888456)) (node (lf 6778298403) (lf 8043744303020015894674) (lf 3260711) (lf 6778298403)) (node (lf 12819226795) (lf 140202833862871) (lf 1245191) (lf 12819226795)) (node (lf 172627486793754) (lf 136905372803241) (lf 117659287601196) (lf 172627486793754)))) (node (node (node (lf 1597573) (lf 140200686117047) (lf 139104396091627) (lf 136351656640566)) (node (lf 101715631349911) (lf 8560262142083443753096) (lf 16980599019) (lf 16644735096)) (node (lf 100616656707747) (lf 66526426882121) (lf 3408201) (lf 100616656707747)) (node (lf 106114751766673) (lf 15772459235) (lf 16912539772) (lf 106114751766673))) (node (node (lf 1368199) (lf 106115691389105) (lf 1957999) (lf 13893107776)) (node (lf 10805829783) (lf 15906480325) (lf 139104999932092) (lf 131956697071716)) (node (lf 8560118005452542083208) (lf 136903762026649) (lf 3457381) (lf 8560118005452542083208)) (node (lf 1499191) (lf 131407277777123) (lf 15302066276) (lf 1499191))) (node (node (lf 5167751181) (lf 112713432342661) (lf 132507192107241) (lf 16643981379)) (node (lf 123708011454609) (lf 132505178579089) (lf 3326211) (lf 123708011454609)) (node (lf 8707709976289488486564) (lf 139103322218715) (lf 3473785) (lf 8707709976289488486564)) (node (lf 106115288719513) (lf 132506789404873) (lf 117659019165736) (lf 106115288719513))) (node (node (lf 11879587985) (lf 1646665) (lf 1040487) (lf 14362001487)) (node (lf 6778363941) (lf 118761551708356) (lf 3375413) (lf 6778363941)) (node (lf 35737416622121) (lf 140202699579551) (lf 12214255623) (lf 35737416622121)) (node (lf 139100906021037) (lf 9150666052578913616040) (lf 136350985551916) (lf 139100906021037)))) (node (node (node (lf 873787397950718084) (lf 140200551866527) (lf 139104127639725) (lf 13087752250)) (node (lf 972865490711134344) (lf 1794253) (lf 17114816731) (lf 125358687682646)) (node (lf 127005875314855) (lf 136903762043093) (lf 3195211) (lf 127005875314855)) (node (lf 132504104607913) (lf 59930162274341) (lf 11543969836) (lf 132504104607913))) (node (node (lf 1188972292932182022) (lf 869299194036617376) (lf 140203907735783) (lf 126456722931776)) (node (lf 14966579351) (lf 647239) (lf 140204578824415) (lf 131956831289446)) (node (lf 32438613270563) (lf 136903761928345) (lf 3342703) (lf 32438613270563)) (node (lf 101717107957927) (lf 128108608413863) (lf 16912679036) (lf 101717107957927))) (node (node (lf 1695889) (lf 125908377247941) (lf 1085498367650955440) (lf 17047249022)) (node (lf 2885984291) (lf 8265082710607389065360) (lf 3482023) (lf 2885984291)) (node (lf 7449485359) (lf 139103322218701) (lf 3375485) (lf 7449485359)) (node (lf 136901614297241) (lf 128108608430249) (lf 131952670539816) (lf 136901614297241))) (node (node (lf 12013756563) (lf 12101460469257547055112) (lf 843831) (lf 15436734566)) (node (lf 125905692565667) (lf 6376054855) (lf 3522869) (lf 125905692565667)) (node (lf 62125695672361) (lf 12986944728738600517712) (lf 1695751) (lf 62125695672361)) (node (lf 1564735) (lf 9224444023324234498218) (lf 105565330604086) (lf 1564735)))) (node (node (node (lf 11074117765) (lf 1581121) (lf 139104396091597) (lf 117660227125306)) (node (lf 1269787) (lf 1794243) (lf 2072701) (lf 138552827412566)) (node (lf 6715398561535624495238) (lf 123709622509721) (lf 3342687) (lf 6715398561535624495238)) (node (lf 8855234388183685070992) (lf 1603340847750348836) (lf 1245251) (lf 8855234388183685070992))) (node (node (lf 110510650499205) (lf 1614019) (lf 9372026984762365821102) (lf 1736771)) (node (lf 6510092321) (lf 1695943) (lf 140204511576254) (lf 136355548954736)) (node (lf 129205167038635) (lf 16846135515) (lf 3482023) (lf 129205167038635)) (node (lf 100617327796375) (lf 1044962122311188646) (lf 102265856147496) (lf 100617327796375))) (node (node (lf 2214731785) (lf 7822338331541218279556) (lf 1859795) (lf 125357748158536)) (node (lf 1351717) (lf 14698586323) (lf 3211535) (lf 1351717)) (node (lf 7449600047) (lf 1826911) (lf 3473789) (lf 7449600047)) (node (lf 136901614182553) (lf 136904835899593) (lf 100067101294636) (lf 136901614182553))) (node (node (lf 100615985504407) (lf 119310502125765) (lf 25233924184) (lf 16913129596)) (node (lf 125905692565637) (lf 999917878962176198) (lf 3375425) (lf 125905692565637)) (node (lf 106114751783085) (lf 123710025212113) (lf 14362001415) (lf 106114751783085)) (node (lf 69823350956091) (lf 68727060930661) (lf 12214460470) (lf 69823350956091))))) (node (node (node (node (lf 1106053) (lf 140200686117051) (lf 62129722466349) (lf 125356540198966)) (node (lf 6715326495144419672198) (lf 8560226109437932765320) (lf 136904768684216) (lf 15302557796)) (node (lf 1368103) (lf 1777753) (lf 3522881) (lf 1368103)) (node (lf 106114751766697) (lf 1013431976446263456) (lf 16107233392) (lf 106114751766697))) (node (node (lf 581639) (lf 1441187619047604256) (lf 130307497500845) (lf 136351925076026)) (node (lf 761883) (lf 14832771277) (lf 139104127525053) (lf 138553498501216)) (node (lf 6789194545579406164104) (lf 123709622493337) (lf 3375461) (lf 6789194545579406164104)) (node (lf 12550824083) (lf 1062975421309026468) (lf 1736856) (lf 12550824083))) (node (node (lf 110512261177481) (lf 55530505183301) (lf 13577312605488510795824) (lf 15301640259)) (node (lf 106113677861009) (lf 114912724066449) (lf 3227907) (lf 139654889193596)) (node (lf 11068532859376786243596) (lf 8389369947) (lf 3408249) (lf 11068532859376786243596)) (node (lf 855785096552431766) (lf 128108608659657) (lf 11274936360) (lf 855785096552431766))) (node (node (lf 10805715081) (lf 7896134315035445444742) (lf 991335) (lf 139651399532616)) (node (lf 3020234789) (lf 119311307530437) (lf 3408169) (lf 3020234789)) (node (lf 12819226791) (lf 123710025162911) (lf 1245319) (lf 12819226791)) (node (lf 105016045559979) (lf 132506789159081) (lf 123156845821996) (lf 105016045559979)))) (node (node (node (lf 1335443) (lf 140200686117039) (lf 132507057873069) (lf 138550679928886)) (node (lf 119307817394327) (lf 12175328519692063703106) (lf 16980599003) (lf 16913170556)) (node (lf 127004935774371) (lf 66526963769417) (lf 3424585) (lf 127004935774371)) (node (lf 132504104607917) (lf 15772475619) (lf 17046683655) (lf 132504104607917))) (node (node (lf 1630343) (lf 7121298999747529801888) (lf 110621361574202983892762670) (lf 14228652096)) (node (lf 12819112095) (lf 15906611405) (lf 139104060407996) (lf 136354743648356)) (node (lf 8560118009301034123400) (lf 136904298930377) (lf 3506533) (lf 8560118009301034123400)) (node (lf 4228309031) (lf 128108608643239) (lf 15436284006) (lf 4228309031))) (node (node (lf 9961593105864873607174) (lf 125908377215173) (lf 1085498367919587536) (lf 16644595832)) (node (lf 1008894837821472912) (lf 132506252353737) (lf 3350935) (lf 1008894837821472912)) (node (lf 8707655931444491223180) (lf 139103053766869) (lf 3506553) (lf 8707655931444491223180)) (node (lf 136902151184567) (lf 132506789404841) (lf 123156577386536) (lf 136902151184567))) (node (node (lf 14027202705) (lf 48933703852101) (lf 1040471) (lf 14362992726)) (node (lf 10773348923201055662114) (lf 120960574963908) (lf 3391797) (lf 10773348923201055662114)) (node (lf 62125695688745) (lf 8265145767599913156766) (lf 12214919222) (lf 62125695688745)) (node (lf 139101174472877) (lf 1925227) (lf 138550008840236) (lf 139101174472877)))) (node (node (node (lf 9463472261) (lf 140200551833775) (lf 139104396091621) (lf 109963645616186)) (node (lf 972878685320454294) (lf 1925325) (lf 17114816699) (lf 126458199326806)) (node (lf 127005338427555) (lf 119311441764505) (lf 3244363) (lf 127005338427555)) (node (lf 132503030800529) (lf 195720318328900) (lf 12215058486) (lf 132503030800529))) (node (node (lf 1188989885118226438) (lf 869298094524989600) (lf 140203907735727) (lf 136352327729216)) (node (lf 14966841503) (lf 778319) (lf 140204578693311) (lf 136354877866086)) (node (lf 58827831894059) (lf 8265118743802991411352) (lf 3408241) (lf 58827831894059)) (node (lf 101717107957911) (lf 131407143297191) (lf 17046896766) (lf 101717107957911))) (node (node (lf 1695903) (lf 117111747289221) (lf 2056419) (lf 14228717640)) (node (lf 11208532131) (lf 8855378520966094717072) (lf 3547567) (lf 11208532131)) (node (lf 7449468971) (lf 139103053717709) (lf 3391869) (lf 7449468971)) (node (lf 106115288604825) (lf 136905372803301) (lf 136350717116456) (lf 106115288604825))) (node (node (lf 1237015) (lf 12101460473106039095304) (lf 712759) (lf 16107823216)) (node (lf 95119098552453) (lf 122610110881991) (lf 3359031) (lf 95119098552453)) (node (lf 62126769446957) (lf 12986944728738600517664) (lf 1695879) (lf 62126769446957)) (node (lf 35738356244535) (lf 1941613) (lf 12214362166) (lf 35738356244535)))) (node (node (node (lf 13221798021) (lf 35738356162593) (lf 139104396091565) (lf 123157785346106)) (node (lf 3959676955) (lf 1925339) (lf 208915598770268) (lf 139652339056726)) (node (lf 8486285992611741450374) (lf 136903762043081) (lf 3408225) (lf 8486285992611741450374)) (node (lf 12550856883) (lf 130307766132933) (lf 1597592) (lf 12550856883))) (node (node (lf 92919001325701) (lf 1630403) (lf 1974385) (lf 1736899)) (node (lf 53330676293649) (lf 1827023) (lf 140203706269886) (lf 138554572243056)) (node (lf 837765199746654370) (lf 14967070931) (lf 3228023) (lf 837765199746654370)) (node (lf 105015642742935) (lf 1071984270166769830) (lf 105564391079976) (lf 105015642742935))) (node (node (lf 5435957257) (lf 8412634141899923931268) (lf 1859763) (lf 126457259802696)) (node (lf 24741763391523) (lf 14295916691) (lf 3244303) (lf 24741763391523)) (node (lf 11879702699) (lf 105785658223678075989245982) (lf 3506557) (lf 11879702699)) (node (lf 864792845495894168) (lf 136904835899561) (lf 102266124582956) (lf 864792845495894168))) (node (node (lf 118208171548823) (lf 119311039013063) (lf 136904835801273) (lf 17046683727)) (node (lf 774711505958748292) (lf 999917878962176150) (lf 3408193) (lf 774711505958748292)) (node (lf 132503030849709) (lf 123710025212065) (lf 14362402902) (lf 132503030849709)) (node (lf 35738356211759) (lf 62129722662989) (lf 13893025846) (lf 35738356211759))))) (node (node (node (node (lf 1204357) (lf 106115691372719) (lf 68726792429613) (lf 126456051843126)) (node (lf 7895918115861830975622) (lf 8560262138234951729288) (lf 136904768684216) (lf 15436775526)) (node (lf 30239321546787) (lf 53332287348809) (lf 3211591) (lf 30239321546787)) (node (lf 97318390276241) (lf 1013430876934635680) (lf 16643981319) (lf 97318390276241))) (node (node (lf 1122439) (lf 175926222913568) (lf 139104127393965) (lf 138550948364346)) (node (lf 2214846491) (lf 15906513101) (lf 139105000063196) (lf 139653010145376)) (node (lf 8560118009301034123428) (lf 136903762026697) (lf 3391845) (lf 8560118009301034123428)) (node (lf 837769598262853778) (lf 1062977070777794724) (lf 14362542166) (lf 837769598262853778))) (node (node (lf 110512261243017) (lf 117111747322053) (lf 1657386792661942320) (lf 15302418532)) (node (lf 123705863905425) (lf 132506252353741) (lf 3252619) (lf 123705863905425)) (node (lf 130304812884109) (lf 8389402717) (lf 3424633) (lf 130304812884109)) (node (lf 855784546461073558) (lf 128108608659625) (lf 13892911144) (lf 855784546461073558))) (node (node (lf 11879456905) (lf 8486430125394151096454) (lf 991319) (lf 1736783)) (node (lf 55528357437477) (lf 990910679573217476) (lf 3457321) (lf 55528357437477)) (node (lf 16040452263) (lf 140202833862815) (lf 11274616839) (lf 16040452263)) (node (lf 105016045559963) (lf 136904835670185) (lf 125355869110316) (lf 105016045559963)))) (node (node (node (lf 1597587) (lf 140200686117023) (lf 139104127639781) (lf 139650191573046)) (node (lf 119307280507017) (lf 1695949) (lf 16980598971) (lf 17047388286)) (node (lf 100617059377319) (lf 123709622509781) (lf 3457353) (lf 100617059377319)) (node (lf 132503030833297) (lf 15504007331) (lf 17046757502) (lf 132503030833297))) (node (node (lf 1122313) (lf 869299194305118384) (lf 132507192090855) (lf 117660629778496)) (node (lf 14966595743) (lf 1695823) (lf 2089087) (lf 138553766936676)) (node (lf 1400875) (lf 123709622395033) (lf 3285391) (lf 1400875)) (node (lf 1396149973036613654) (lf 131407277777095) (lf 16107372656) (lf 1396149973036613654))) (node (node (lf 1302673) (lf 117111478853765) (lf 1085498367919587504) (lf 16913031292)) (node (lf 1335331) (lf 132505178546321) (lf 3416479) (lf 1335331)) (node (lf 8707709976289488486540) (lf 123709890928845) (lf 3539321) (lf 8707709976289488486540)) (node (lf 101717107875993) (lf 136904835915977) (lf 125355600674856) (lf 101717107875993))) (node (node (lf 7674638256168252833928) (lf 12101460473106039095364) (lf 1040439) (lf 15033172047)) (node (lf 95119098552483) (lf 120960776315076) (lf 3424565) (lf 95119098552483)) (node (lf 62126769446959) (lf 9371954918371161129118) (lf 12483354682) (lf 62126769446959)) (node (lf 105565801365676) (lf 7449976939) (lf 139649520484396) (lf 105565801365676)))) (node (node (node (lf 11074084997) (lf 140200551833759) (lf 132507057823949) (lf 13893058618)) (node (lf 972878684850667656) (lf 1794255) (lf 16846250171) (lf 131955757547606)) (node (lf 127005875298467) (lf 123709622509769) (lf 3342667) (lf 127005875298467)) (node (lf 132504104607889) (lf 195720318328868) (lf 12483493946) (lf 132504104607889))) (node (node (lf 84122371432581) (lf 565315) (lf 140203773485287) (lf 139650862661696)) (node (lf 1318945) (lf 909391) (lf 140204511707358) (lf 138553901154406)) (node (lf 129204361732267) (lf 6241869851) (lf 3441009) (lf 129204361732267)) (node (lf 105015777091751) (lf 1071984270166999238) (lf 94569274638376) (lf 105015777091751))) (node (node (lf 1695919) (lf 125908377182341) (lf 2056403) (lf 117661166649416)) (node (lf 12013854883) (lf 8855446076609906966672) (lf 3227913) (lf 12013854883)) (node (lf 4228243495) (lf 1008927827197329612) (lf 3416479) (lf 4228243495)) (node (lf 136902151184553) (lf 132506789388489) (lf 138549740404776) (lf 136902151184553))) (node (node (lf 100615582834835) (lf 12101460473106039078920) (lf 13798732086665336766518) (lf 16643981391)) (node (lf 125905692598437) (lf 122610110881943) (lf 3359035) (lf 125905692598437)) (node (lf 62126769446953) (lf 12986944728738600452128) (lf 1736711) (lf 62126769446953)) (node (lf 35738356244527) (lf 68727060930667) (lf 13087719478) (lf 35738356244527)))) (node (node (node (lf 882795696314450053) (lf 1441187619047604256) (lf 132507057627309) (lf 125356808634426)) (node (lf 6107389979) (lf 1053962173398220994) (lf 25502392428) (lf 125359358771296)) (node (lf 1384489) (lf 119311441666201) (lf 3440993) (lf 1384489)) (node (lf 12282388643) (lf 1062977070778040516) (lf 13423018056) (lf 12282388643))) (node (node (lf 110511187370117) (lf 1728707) (lf 1657386792662171728) (lf 14362001475)) (node (lf 106113677910169) (lf 1958095) (lf 1148555359906676926) (lf 139654083887216)) (node (lf 1053944579064430763) (lf 9224371956933029675162) (lf 3252619) (lf 1053944579064430763)) (node (lf 855785096552530086) (lf 1071983720075411622) (lf 11274838056) (lf 855785096552530086))) (node (node (lf 9731940489) (lf 1630279) (lf 1728691) (lf 131954818023496)) (node (lf 2751766563) (lf 14698602707) (lf 3326223) (lf 2751766563)) (node (lf 12819243183) (lf 123710025195735) (lf 3539325) (lf 12819243183)) (node (lf 1116998273120665752) (lf 128108474212521) (lf 13892943916) (lf 1116998273120665752))) (node (node (lf 118209782161559) (lf 128107132035271) (lf 16712007896) (lf 17047347326)) (node (lf 1026915284316102818) (lf 972895731106496662) (lf 3440961) (lf 1026915284316102818)) (node (lf 106114751783081) (lf 1013431976714764496) (lf 15033491552) (lf 106114751783081)) (node (lf 35738356211743) (lf 62129722662957) (lf 14228570166) (lf 35738356211743))))) (node (node (node (node (lf 1335429) (lf 106115691372703) (lf 132507057873125) (lf 131953610063926)) (node (lf 88520954929289) (lf 8560262142083443769480) (lf 17114833147) (lf 16107864176)) (node (lf 88859811120685952352403462) (lf 66526963769431) (lf 3342663) (lf 88859811120685952352403462)) (node (lf 132503030833321) (lf 15504023779) (lf 16644104312) (lf 132503030833321))) (node (node (lf 1237127) (lf 106115691421881) (lf 9298226494919463764140) (lf 139650460008506)) (node (lf 4228128799) (lf 14832738501) (lf 139105000063164) (lf 126459138850916)) (node (lf 8560081976655523119240) (lf 119311307448473) (lf 3424613) (lf 8560081976655523119240)) (node (lf 2523172) (lf 1892455) (lf 15033630816) (lf 2523172))) (node (node (lf 7379382255801213173892) (lf 125907840344261) (lf 1657386792527724592) (lf 16107724912)) (node (lf 123708011454617) (lf 123709085556881) (lf 3293443) (lf 123708011454617)) (node (lf 6936768500368374268044) (lf 123709890978005) (lf 3449251) (lf 6936768500368374268044)) (node (lf 106115288719529) (lf 136905372803303) (lf 14228455464) (lf 106115288719529))) (node (node (lf 14026940553) (lf 8486466157489704943750) (lf 991287) (lf 1736911)) (node (lf 6778331173) (lf 120960776315090) (lf 3457325) (lf 6778331173)) (node (lf 1450033) (lf 140202699612375) (lf 11275395112) (lf 1450033)) (node (lf 139101174472891) (lf 8855486620552901755048) (lf 131952938975276) (lf 139101174472891)))) (node (node (node (lf 1597603) (lf 140200551866551) (lf 130307900350637) (lf 105565599039546)) (node (lf 828750302635278472) (lf 1679555) (lf 17114816747) (lf 123159664394326)) (node (lf 127005338443943) (lf 119311441764553) (lf 3490121) (lf 127005338443943)) (node (lf 106114751733905) (lf 1876069) (lf 11275534376) (lf 106114751733905))) (node (node (lf 40134926016521) (lf 869299194305118368) (lf 140203907735787) (lf 125357211287616)) (node (lf 12819095707) (lf 663631) (lf 8523735103) (lf 139653278580836)) (node (lf 32438747504683) (lf 136904298930329) (lf 3309935) (lf 32438747504683)) (node (lf 105015777091763) (lf 131407277777063) (lf 16644243576) (lf 105015777091763))) (node (node (lf 1433745) (lf 125907571875973) (lf 1085498367919390896) (lf 17046683715)) (node (lf 2617548835) (lf 132506252353681) (lf 3449251) (lf 2617548835)) (node (lf 3288719403) (lf 139103322218709) (lf 3219847) (lf 3288719403)) (node (lf 136901614297257) (lf 136904835915945) (lf 126455112319016) (lf 136901614297257))) (node (node (lf 12013723795) (lf 12101424440460528091144) (lf 843863) (lf 15302516836)) (node (lf 125905424130211) (lf 1761367) (lf 3473717) (lf 125905424130211)) (node (lf 35737416605737) (lf 1843297) (lf 1597575) (lf 35737416605737)) (node (lf 138551150198956) (lf 7315742763) (lf 102266795671606) (lf 138551150198956)))) (node (node (node (lf 13221568645) (lf 7084410014100092207262) (lf 132507057823917) (lf 14228602938)) (node (lf 972878685320454280) (lf 1925327) (lf 16846119099) (lf 136353804124246)) (node (lf 127005875364007) (lf 136904298930391) (lf 3318163) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 195719848296484) (lf 12886147136) (lf 7084346957107568115856))) (node (node (lf 92918464454789) (lf 581699) (lf 140203773452463) (lf 1695811)) (node (lf 53330676293663) (lf 1712335) (lf 140204511707326) (lf 139653412798566)) (node (lf 129204227498147) (lf 14967087323) (lf 3457393) (lf 129204227498147)) (node (lf 105015777091735) (lf 1071984270166999206) (lf 100066832859176) (lf 105015777091735))) (node (node (lf 927837191354318982) (lf 8412670172896167502018) (lf 2056371) (lf 123158724870216)) (node (lf 12013887651) (lf 14430150867) (lf 3326217) (lf 12013887651)) (node (lf 7449468967) (lf 1135030266232520908) (lf 3441021) (lf 7449468967)) (node (lf 136902151184537) (lf 132506789388457) (lf 139649252048936) (lf 136902151184537))) (node (node (lf 118207768879251) (lf 114912455614661) (lf 2039929) (lf 16644694136)) (node (lf 125905424130181) (lf 122609976533143) (lf 3350935) (lf 125905424130181)) (node (lf 62126769446929) (lf 12986944727638820388896) (lf 1736839) (lf 62126769446929)) (node (lf 35738356244511) (lf 68726792478821) (lf 109963377180726) (lf 35738356244511)))) (node (node (node (lf 73735) (lf 175926223028272) (lf 139104127590605) (lf 126456320278586)) (node (lf 102265185853586) (lf 7315628109) (lf 25502392412) (lf 126458870415456)) (node (lf 1333091880732508196) (lf 136903762043033) (lf 3490145) (lf 1333091880732508196)) (node (lf 12282388627) (lf 1062977070778040484) (lf 1245263) (lf 12282388627))) (node (node (lf 110512261111941) (lf 1859779) (lf 1657386792662171696) (lf 14362894422)) (node (lf 123705863954585) (lf 1712209) (lf 3195139) (lf 138555109113976)) (node (lf 1053944579064422562) (lf 1810525) (lf 3277175) (lf 1053944579064422562)) (node (lf 855785096552530070) (lf 132506789404901) (lf 13087604776) (lf 855785096552530070))) (node (node (lf 11879456909) (lf 98531217821735768159698950) (lf 137454121795762) (lf 136352864600136)) (node (lf 3020202019) (lf 14430134419) (lf 3195173) (lf 3020202019)) (node (lf 16040468655) (lf 140202833862875) (lf 3383707) (lf 16040468655)) (node (lf 172627486793770) (lf 136905372803273) (lf 14228488236) (lf 172627486793770))) (node (node (lf 118209782145171) (lf 8560262142083443769540) (lf 16712007864) (lf 14363033686)) (node (lf 1026915284114751620) (lf 999917878962077846) (lf 3473729) (lf 1026915284114751620)) (node (lf 132503030849705) (lf 8302034753247350751392) (lf 15301640199) (lf 132503030849705)) (node (lf 69823350956087) (lf 68727060930637) (lf 117659958689846) (lf 69823350956087))))))
set_option maxRecDepth 524288 in
private def p505260 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6f403c874c84ff0a8c13f4205840e081402b47bb8bf611c433847b981d2038c2e647b788aa12d2395c18f0e551ed6109821500ad01b6020806c8f670af415b8450821f043c21b83b68f63155c24f47af870e0ed21eac3d507391dd601f87748f530e1c3d2412789da049c24f47a78326010c09544d58a7a13523d2c43107691e661c6845e86db0bf417f82dd06d9183634d84730c19060e0c1822c8f1b0bb43464753868a127a39dc2d705d11cde1a5833c8d9f0fe436784788a8b07c40e2451d858211e428e85448e53011414246db87e60e8a294c3170901062624e8705088d05e60c4817900ad126e24d87370a5113661fc849c8213121c08485b289a313640254109890e19f424486510d1a1b6c3a984550f1a121c328867d0ea61a3408486350e5217b412286c109121b6c07484d08e53109439444d188aa069c27784d10a5211941cb869b048213ae18982e4899b031c3d2424583ae1baa084c48d090e189c122868d0212175c26786af01ce1e9c0d386c109d61bac19481d1099a11f430684fb0e7611c40ba8798899f121c33e84890ca21a3436d875308aa133a3d3c4870212175c33e84890ca21a3436d80e7034e13ac266854308aa11e418182e504821d82084c4870d1a1e3c08486c08f1f07643754109890e122424686270ca219f43a982450d1a1b6c084478d8d5e133e12882ea82131634328845708aa0b9c175830304a611e42a284cf09fa08840f881f30c1a07340de81bf02121e32122c4870d1a09142d986eb0d821224328867d0db61154173831308ca1a6a122c4870b66121c33e84890ca21a3436d8753048a175c05a81d30f4a1e3c31a4245816a121c33e84890ca21a3436d87530f52183412285b28f4711543d1424583a21e943d386c10d4a091412886630d5e1eb618587ab81ce1dce3b984788f5302d4243867d0912194434686db0ea616cc3d286a5017218d40eb84670d811b3636686f88f4f115417547a588aa0c8c3d1c38505420b92272c3cd08f9042e26884e48213042c084815b8d6e11c4306413d82b604f23d0c0b909891e7e1df839e898b131423c479d80fe0702289c4670c190a2e289828a8f3701f417e47998d7a0f1c35b479783ae1e5618f848087b30f6423e479383a21e4619784808f1f02e4352478d80ea00423c5c46308ce1adc3a8860c8f1304240de478784a20e8a37ec4ed099e155c25042a9863e1c6212cc76f01ee04a41cf83a10552005c12c40bf817e1bf23c2c30b08f11e0e16082728f0301f40e0477f870e09841e183b88efb0f14092477b83e61274378821e80bb017425382a70ea51de61e9847e8ee71b340d3410186961dca07ec34f06420bb2003c0fd000e04023bbc0c3031e074c11846cf8d9e12723bac0f702511dce16c82ea8ee30e1c12583c307411dbe07b825507411db603d82fa8ed7121c1c38435081a0edc25b83f1073e042c087820301ea04ea3b4c35d0ecf0b7417c437985ae1bfc12582e506f209fa3b2c1ff043d1d8e16c82e482ff05fc02b472f88a612da0cac4870e5d06060ca818100ad0b36166805682bf01a40af80568ea301f439c426784ce0f4413141278a8e155a02ec4ab0952102420c875080b709c402d826c8027049409381cd0026017402347618dbe0e5a3afc0e70d551d7619f82ea8eb7092c1ce475986c212e2076c0ed02451d5e1ef847c8eab1164173475389121d46245829c8e9f082c10680568e9b043402b474b8e420892394c1eb0e511d261c3839c8e8f10841cf474588c611942e782610b911d0e10a81be8e830aa415384a48e7f0444094473d890e1292397c431096d0b563978285050e091c16a473b83e6087239cc26105f91316262822487670ecc25e47378a72156239ac24b07411cce10484b68e6308140e140ab82ba02ac02b472f856e0ae4143472d86621212273c53909cd1cae0be80568aab14cc292c5550a4914761bb84cf0a391ca625384ab09121b6a393c45905d1088e26282228e4b09841dc47238842129a390c6cb09f518ee31d80108e3f0cc419386888e3b07640e986328c2315dc33380568a4f151c293456d8c2215b4008471b8d3a1abc34883610a5b121c25a44e18a5a138238cc3c108f91c5e18884808a23012c14584d90a9e14421abc29b06ad1c5612082e88e270f4c23e4711890e129a387c34f05cd1c361e0847e8e171bc411247098a02147e290851e8aa70ca4241451b86e6154c2aa851a8e0f0b5c17e47058dde14ca381c2db08bd1c061c383c5076d13c616b82fa89a7134c27846ff85ae0be237ec0c500ad137628384cb8096132c26e46fb81b2069a37cc0e3034d032607481a68183030406480568cb711c432d46f781ce069a37ac6d30aad1bce24f86f189f61bbe2aa85528ddb0744375c329090113ce2af84f28dd30f8423f44c58a8a151c27e44c38002131426146e7872a1b9627786e38a7214a2370c0e9072a1b7e29484d109de069a36ec2dd0601140e26985028db70d2c1a9829c83db082410781ec8db302e411046d7809a013c10b46d5869e1292369c4cf09d91b46167819308a1145614585150993000426584c88d9f154c2aa85428d9b150c365c55509d5130602584d9097f130425f800086130f2c088812a860f0c24183830b0ca90c2634783090cad1b2618183070616195433f86c784960b92362c173043d) (q (ReplayFast.packedGroup 6 0x20442df40fd902217bc07e862501ce1bdc27786e30c2e0ca441986fd07f21884238883090670e5c12088110bde0cfc17282d708e61862418c5890c3d20be1e084828dd3073c374482d867e0b9a3abc3250ead1f5e27186cb034d02b61fc86ea815302a405687d69057073c1ed847e87331fd41cc482987ea127228dc51b093d209e26981a6904b0f3c1dd482381ce047a3cdc4590f350cae1ef832a8faf1f5c0df4821833a04540e2481f85fe0bf41b6845d01661f6240ec2d705cd206e16b82e490330ba400b8094902f01f42ca40fd81fa1652375c0e7072903f607e86210dd6187c2ed85888dd7185c37581d10b7f11c42f740fd81fa204c2ca40fd81fa16fc2dc480d879e11fa244c2c1088903f6406860f02ea03f430d84890c3a1d2e37b80b90e951226406860f102217bc0ba80fd0c3602e411284fb0d96069c24484710c3d205619284e490271bac30b48118c2e1bb42ca480d8b2a12ac2edc3290c2d160621484b48957075c24044a3862211f2244c0d901c6191421085da81fb03f430b832108f903f630b84ab0b0211ec07e8489101a0e6c25187630c2d03f630b80fd0b7f07642ca40fd8b0218741f985b901ce069c27786e30732090407e45818c2e0c841a78581094912ae190848086570cac23e448b890e117a244c6151022122c244880d0b7e0d4425548118952129c1a4880c901f111c4038224901b1854206841f0b7d202e1c383b890130c2c3d041fd83fa02dc11048078a1a13fa402c3110dfd05960b18165096d05fe0c9817e900711f41e383df04bd20060e5848085970b2c14447ff869a0b141c247fd81aa04623fdc34706be0e023fcc573054e16023e0c07d0e0d0b260ce819f047106360c682c90f811fde19183610dfd1c1624e8705087d10163f784050feb1b8c2ac849c8c830e1c32087a88fe71274382843c8fe30fe407386f5893a1bd40d347ef880a03923f6c16502311fae18b847c8fd30c5c3f041f7880205c40c4415780fe0b7c39c40a583ee0294110415182ae054408f40a5814a07823f3c3c90fcb0e3408a83b68fc70e1c1e1839e8f930b7422f40db81b6041408f4107820e047a29fc679001e0024006853e8bcf07e42f2c175043d15be333856e8a2f145c008c413083e19cc0078009001a004228bc6a90cde106400780090a2d08fe20d823e856b179c20985e4855f0abc15a8444847f1084354422382ea088c23c41f5847a08fc22f416b82d605540ac811f072210fa0b4c16903ea087a215c5c508551f1608187c888570024007800d0855081e0f5820687b30cac1ec43d5848e0f523d3c24707860e723d1c721034d15be004856e8f1707c421484b6840f08cc117820702f11dae0e5847e8ca3038c3e2464d8e420882072c0e50729192e2fd800f0012003429c46478aaa10fa322c38707820e7a320c279073910e61da83b902ca10e226dc38709b61434223844507e610a41ce83b504820974136431b86360f622dfc0090b7d137600484dc8a2f003428b463f879a0c6c23e463b85fe0bec01582dd05be003c11e45f588b20be22dfc00f001a15b22b7c00f0add1376007800d0a750ac615884dd046d166e1f983948b130f1c23e4583886a0ed2278c4f10f85160622a82e68afb05b41fa851087e310d41c583f08af7169c185859c87130e2422f41a38346068414c45778b9a0fe42e8457388aa0ba22b7c00d0a6d159e1e2876a8a3b0c2c28e4563863a1e2a008c5830021151e2be85468a7f162429f453d8ac614f229dc5870a7514e62b585388a6f15dc31d45218af614da28bc5810a4113de2c685168857159c27b429d891610aa133c2b904cd09962b9829c847700ac11d42638572098a12fc2b904c908de158823704bd0a762b7829c801f003c14e400980120a72006c00d0539004632380108a8f1904008453f8c9a004229ec59b002114ee32580108a7317d400845378c7e0042290c6450021145e328801089ef16fc00842998532004211dc23b002108f611e8010851f0a3c00842398472004211fc23f0021135e27b84d68003145c00044758a7a11d2285c5470a15143e290850e8a1b14e429b44db8a72143223ac53b08e9131e29f84748097136c0254001898e00023a6c1cd0e990966004825880bb08e402e478b88c21e2a1bcc31506f113361a684cc8e6f0d343d143e387c61e9a215c2d90e6d099e11d8266820f0084083435b856a10aa159c2b306b500ce00f80328063007c018425f8046097a0a4c20f0291057e15e815e808f009402342d3856e0b4a168c2b705a1021601380848107009c041411b8052046a08cc02902310b8611e82e084af08e412b425b8472096a21cc2bd08710dae15d836a84c708ec1314265847609923f0c36107011f7e13083b48e5309843944149892612f201bc037024504de09b814889db13b41f985470aae12723eec1df025a05222afc1e109d213d62af84f4815701a405547db88a60eda1d9c3b3038905ee0c6817b00ad1f6604081be8faf115c25c433986720cdc25c47d5804e00a40e247d388ae06f23e8c58f01ce16a23e7c20903851f3615182ab089d1f2e07386a8859f0b3c22747c988520ef22a7c435096d137e2a784de8f8f098417f472f88621cbc3d2451388c2144a3e2c0e70bc91f0e23284670bfd1f0620e844e8f7f0f2421884508f7b01dc17d474d837e) (ReplayFast.packedGroup 6 0x112a02ac7650b8a1ebc2fd405380aa014c15d82bd0976086c24982168f5f0c0433982bd056e014422781670de219bc23b82bb08da216c041867c8ecb0c0433386ed0b411bc60288673056e0af418083d30895145e28b85428dc3118c21386410ce100ce01984d50095145e37787528a0f0ae415e845307790c0633b829785720aec15e846108c6119c232867d0ce217ec33584bb04360c0422981bb0779061e15d82bd0dc1014602883f30ce60a5414b81870cde145c20b850710da17720cbc2b900aa0af41da8641071a04620c3c05107e61baa028c6730b8a01440c381970cee0f843d941978ce617140cb84270b891b8610484ba884f118c233842680a301442e244278ce204442fd40518ce6014433b84270cde0ae4230867d0f52218a213c297051a0e3c213846103231ba433e40518bba0fcc3398295052e0144370867880a30a5c1468499084e0644028862887af0ae415e87ae80a30a5c1468499084e08641f9862907ae015402982bb057a1ecc028882b02ce17ec10b86f10ec9065e0cb886388c619c23b2c4bb0cf91b8637085168dd3121c10d419787961902028c62900aa01443d98167032e1ba42fd88630de31d94378849c90db12742ae84d30df106461eb81910f6521ae23885fa90d319ac402866690cf11a433e486588c219da431c67d0926086a430c4630ced1bae07386df8dbe1baa323c3fd07ef191c1fb485f858210f23c0c0e70d4d05f60e5817c829b07443c04147829a051c1f980d907291f2e3e585d090bb1aac35c83f90d7d1e1e07884230f0d216e10f87210ded0d5e24382ab894e0aac254429385260d5a228c451054a113212bc25700391026204864a804b00941b0838300ce1d3a3dec36105be1ef242cc3410a2114fe1dd83b508a60e3439986170231141e20a84070a7d135e26b850690af07240df485586c20c641c0485388460e8a419c45708ba12d41d682f8810707c40f984b90926188a002c2d70dfe02c4153800501050e7622c839c821304241a584a4900700a401583ba8c830ae415e83ba8087071c02143dd877e190212cc3dd04b11d4618e875081ef0f1407b422d878608b23dfc02b100504de20781368253061409447a7839e20323cfc3870f3d0f561c387a6856310541ea402380460ac2166c3c905990ad620987be80231034008423f847e0ad21f8c48f07e1160e1c5858289bb19dc26e4775892a20ca133c02b04cd097e015825e8c4703f4311413781e204da196c67d00121dd2165c32d059521460ba87d7023d213e12582e8909b0d1c1a6800e8eeb19f4007800d09ed1c9634482d70d2d0a0617b82f50501063e0cf853a806f063c01b420181d217a20bec201033606f2094c0f3006d010e1e8811104c2010c1dc818f02fa04a2021c11107a2010c39243dd87ba1dd2021c45b02220f4402147d9878a202a094c45b0251098e0158262825308143ec8056808f20fc023812887ef03a41fe8394830707ac0c1429f87ee0a7a425c2e108bd02160cf808489370ba41738241067e126c1c942a785d20b9c153825a908f009c01481c0824b049400a812a8f1306743c44043908e06f409580430409212631681730bc10a161308284908f0094014812a908b082c21984b685170c942d1421b857a0aec25a414f8176086c0ef80d1029e1302099c28b0266012a421c35f092212e2420c19d047520fe0928065025120f61a2851a8f3b067c3ce40f7870e03dc077823b077120ee18885a290730b5c186870e906f19dc206841f09b9106633b84190812137241ac3d104c20eea419c48d092e14fa3dbc4910f910c0615c82bb057a1edc18046dd8532148411d80270db920c6132800d001e08f411d852106c20c0417c83190105183e007860e8c3f176407185b68c1f00340048265034a07d21fbc3f7093916e607487728adb16e42b6860f01fa188c2ca81d308ce187c2f747cf83a6063c0be820500ae01e40e1462780fa0c4c383461f81fa188c231846508c2187c30c8627022201f43e7461b80fa023a1a1c343093d16e62dc80e70c3520b61858772902f0b5c3094811872e09041764617886e082c25b456d8ada185a39fc1cd0e7d1f060fe84c08adb15b407e86230f82118c30f47c18b2a0c9c07e862308ca119c30c87c10bdd15b62b6861b8c2e069c07e86230d96150c23188110c3d15b607e862308c615b2309c31305d115b607385b90c26187c40b882d0a9a140c2ca856d044202e430d456d8c3e16e40f8859501fa188c0b380d90ada119c2f7456d822207340e181bd024601d40ce803b0ad920b607e862308f21654185861b9026186a40bc0fd0c46202430d80e70b721654409c0fd0c46119423384610c3217bc31383190222073403e83610fdb070422e82fa8f7f0efc3a442cd885a0e2c3ef422f885a0e2c1db422d870e1dfc3f687de82bf1efc31282cc81530824117822d0152057a3d4c3bf0f51204607e862308c2189c23385ef08ca186423c830305ae204430d8361102e0bea408c30301fa188c3c285950c261f0613087c08dfb0d8425a4625886212d405984b689070c442414621830e113230ec2d706220b9a2bec17707fe15f22edc82d093d16fe1e384310e5e1e941dd838d02c6046207ec59501fa16e40ec8812853f127c24e829f06820a2a07ec59501fa18742ed85bf0c3d176e2ed87188b7f))) (q (ReplayFast.packedGroup 6 0x8ec37f42bb891e0aea3bdc30d04ca206a1c2c34d070a0b94163845d0faa015a1bcc3c304c20de239bc30d0e6d1dd6233846306961dd41b08759096a082410682030c0a0e1c21a864b06920b743db833d00e301c404f477588ca118c3e1869304121ccc42184350ec90d2e1a8834a8ecb0024006800f0a410ade20682b68a8f0034004800f0a8d1d76232856f8f561a421eac479054b150c377845505071d7424f424f8efe00a413083c3070e0b7416f823d0ade093c1ea82a507420054141475b88ca1f0c3ab869484cb09541288265001a003c11c475788621cca3a7c3530697107c39e42bb886a1cca008c24b070e0f0c15a875b0d2a004416b834b05751d36422838708620efc22f83b70e661ff21d2c25108460e92254c48709521c441a588368a7f098421883c90a7d18ee07283950c7617a23a4c4a905560d2c26e472f88621bf2395c36104c21f1c37f82f90ed2009c2fe868308ba115416f808107861dfc2c18117022a15bc308803903e91c0e13186930f521a52373c351069213722afc4310792112a0f2c6d5034e0fcc3734099890e0d3c36a84a9106e1084421835f053a17a40f8809903ca1be42af86228deb05d426246f183e20652374c7ab0d591b861e487a48d8f124c0cd845e831f06740c746bb84961adc359846f0d2e1c9418782e88d6f0f0c1c387710eb603641f986f48d6b0b5c187884e8d630f0c1c3875b106e0b641a586c68d3f0b342c682b5070e0ac4127832d05921f2233ec1b90771190632085ce85fb009c01582fc8867130425c84b706d210cc02b40a981521cca33cc67f08e617f2058c0270052070a042c4b9075e070c0de80b1010901462e080510cb119de208842a88eb11d435b45dd81b2177223ac46f0d35012e23a804a8ce71a7c23886008ce312d425d8453036a0eda337c68508de19fa335c1eb0bb1199e35a84710c1519462fe84710d0906de1b082f905fe11540db875887b70c441ed464188e216da2fdc6a708e2180a28cc5190bf518ee1f981eb0e2118de1f986d48c630cfc176462981ce069c156861c8c2b1bbc2ed444589de1b4c28684fd088a1e2c10f460f8c0611cc348442f885e1c1c0db84b68a3311c428c45fb8c0a11cc34945eb8c0e11cc34a459b8c0e11c435844a58b361b52224c72f086206d41dd442f88fa121c3ab842f089212940848353001a00240078265047a0a9a28cc46f0bfd0f6e23e83db079e0f9412f8693000b0b5c00282fc87371ee432885b4864b0bb41cd84a485c70c941888263070e0e841dc82e30362122a159c519056517761f9839e80a305d40738190804b0144012404380a2010a2e2c0510e551686028884c8afb01443e7457180a220c22a2c0510c1d057e028815e8a2b014440f417f80a205fa103c051040d00260288008801b0144006417980a205e2283c0510c75003e028800e840b014410240ab80a202aa260c0510f69126e028874e892f01443a6417b80a205ea1b6c05106d90606028818080bb014402e40bf80a202fa060c0510181015e0288056892b0b243814285870e105c3ad403f807e0924142448d8be211c431844278be211cc31641a1892606843cc42c38c1611cc34c4039807209241618288880b03dc3be43e1870e094422f8495092e1372023c3c5008d0f5e0f485e88757066c246845f07160cd6173830186960d4c26e4047870e03dc12c8046857b019c035812a824f049c0d3421b8df2069c2f480d904350aee18786c6857303641f98644856f093c3a440e587fa0392156c6d3067e1ec214bc19b0a8904863eb8120847f08fc2f584170d75086e20b879e83231e8c112418b8d2210842f0405583f20882028c2970cee015402881910cf1061e0f484a680a702ec0bb822480a3062c33e81870cee0144314805305760af4213846308ce19c42fd85070435062e432818780a6014431481d5030e2034338418780a218a4234867d030e21aa02ac2b9057611ac434405380aa1712028c05100aa171415c82bd060219c40c5866f07f2014c2fd8111056e0ef433b84590d9e0c0c24d866680a701440298615031619bc1fc849d0aba134c281855109ea18dc2b882ad0ef6069c052817702da0384260418b860219c402a85c503160f1437086768603218415c82bb0cce2014237866a852b0d042be405380a60a5215bc0550b8a04441e78640852b0a542fd867d00aa171415c82bd08d219c4088882510c90a56236867c80a70af415d81490432014a02ac0550601086e10484bc83ff05d43d0405583fe015431485a10f2e11ac33541ff80aa18a433e821b090e19e40c380510fe219bc0c587ba80ab014431b8571055a0aec15e80550bf607fc33e84bb0292086c0f88615090e19e42f284f909f613d436586ef03c2077c0d3849d093e20a406883ff066a14520ffc46903fd0a36403844483ff0144338818b0cde1fc433880550bf611dc14a828d03fe07c40fc862303361dd42d081d10dda11fc24081bd037e0c7c1d58075109507fe338818b0cde039c0288175032f1e8c10f418b87820f5a02ac05102ea086408e81a900aa07fc2388671032e0f0442d866e80ab014c33e40518ce60c0415e82b700a2112c1e3867100aa19e4374886680ab1bc433783010ce60af415b805100aa18a4225844f031617741f084050b89015618080510ce60adc15e805507c2) (q (ReplayFast.packedGroup 6 0x1a042e384870f76069c343817504f6194a158c4870b1e169c2d687d10b3a069c145c17504f70b04222415b82b6165c0e885530c55056e02a828b04f2056c23f847d03a211242d887d104c609ec0d384ed0abd09e621887e50ef20e1c3d48719076e098c13c83dd036a0ac41d08417080e12dc07d849100110f5e42384c1037a06fc08b807900ad053e05b814e851701540ad828b05aa07442a983338d0e1a2c2e383318fe21a0a171c5c10cb21fc4330428b82b60a2c17181d108fd0c160ba848885c7098c1c383b50852163c2d385a50b6216b42ce8175060a0b043f984db07e613bc37d864485170a2c16a81d10e590b562c787d30b610a2e14581d1066220ba145c5b10d6e168a0adc47f08fa07440ad85ad08920a2c131415b88fe07442d3858f08fa121c0ba828b0b3a0ccc1608445034e036417187d080ab01540ad86c108da18220adc15b05aa0f3c02e825903b2120c346846d0bf90b5612c815b07ae0b5423a85d707ca0f041e386af0d7a14ce25787f10d8512be41c868c88eb056c1eb82d504b211b42db83e508da0f041e386030c0e1fc430588390bf90f960ad83d705aa1fac12c415b82b611a4236860487af18d423685f085ab0f5c2eb82d50d4a0f041e387b287c31d2c35e43d788da16dc16a846d0c020f041e386030e96181a1d5c1750be90e5e073885085ab017412c8297863e11f212cc60d08da11ac2ff405d8b6611b42c9405580aa017436085af08d211ac0e686b30d2e044403e81c1031e1f6c0cd41258076073408881c303820494055808e83f30f1412c419b8076025202ec05d03360cbc0e7848080bb073c02e819b063e01f428a8485079e0f9412f419b80ba073c3bd83cf0f7101760e7880d08e901563c886c10b5e174c235869700aa0c6414b86bf00ba1aac3af8127034e0cfc27786e310221a2202ec7910d82174c02a82970d7e11a4359805d03f2049c23586970b5e0c64344833f08d6207434b405d8f2218cc2e98055052e1afc36086b900ba03642d7846b0d2e0c640cd868880cf0afc033818905a60fcc15083a2833705d423486b3070e11ac34b82d70c2a13ec2f285e7095e188c382819b07e60f841d1405d8b5e11ac34b807d00b90a5e34486c108d620e434b405d82ea069c27786d3021613f408f85e70bca040c14b862280ab1e4436086330ba61a8402a86bf00ba0b541b6c75f0edd0b5623486b3068a049c0fcc0d901c61e7c20b85e880bb1b0423586970b5e1f6c36086a10d721fc4355846b0d2e11a435985af05aa197c02e86890e4a185202ec17509f614cc34940558f221a84360846b0d2e18cc2e985af03f20154355875f034e13bc37187db08d60e5a02ac4690d66104c1c382b5077e0e7c02e80d9034e1b4c27e80b9032201540b783d70c4507e62e986b903f21d7c0ba85f50d4107e6360846b0d2e16bc3ed86b90d821a84235869708d21acc2d782d50d12197c16085af08d61a5c03e84690d660b5c1d582fb0c460d640fc85e709f2140427a851f03c20b9c19f80a106e90b5603e826107861f241b6803d009a0b521cbc397100f0904344872505d11f6e18986888f931dfc0ab81150a751e463e488070fb61e4440d47f58fea02b20a6c07d029a120a40dc58f0b661dec2d8846b0b4a0c5c41785a90fe216b41e38484900f1f6c3e481d10b1e16cc3bd85b108d6169418b87190ffb16a431485a28fb71f243ed852909020cbc3fcc5b308d616923edc7c903a216cc23585a50faf20e42d147d38b521f3e3f885ac8947128c2d147c98f9e12043e4831f0f6b1bb43da868c8f931f3c23f877b078e1f223e7c1d10b661dec23585a50f9220ec2c447c98ef616cc23585a50c7e16742cb85a70b1e16b40ba87c90fa2069c27786d30a1a13f434947c98b6611ac2d2877b10761c623ddc0e70d051ee624185a28f6b11ac33f47b38d7a1abc3a5c1750e951a4e24484af0bc9053616b862710320ec43cb814c88eb11d4234846b0d251dee2d984690b551dbe1a281268beb02e40c845dd86ce12e2023c1c702221e7402180468acf044410481c70fa612e218ac431062901be16b876f0a7201bc22f87b70ff2123c325431587960c52133c3bd04ce0eda17ac2d7061a0d8417d807f0dfe1dbc3d982f50475109618683b707161d541a3877c87ef1b3c34a83cb08620eea18ac7db0df90bd624885a10ef50a7618a83d104c217d41dc41a387e610942f0884907ed060e21a838b077903fe24380a88197032c23184650d25032e34b846f0d6502062a6854309a61bbc0d385dd0939018e0e381110412070c01380810b8a06f422b878905ae060c15d84b90462032c1b382f500c60b9c0918353001203fa092c45b02220ee4092879680e30b5c1e283870ede1ed4305856b090e159c3a7845f0c960d9c14e81a300e11ed60888209038e1ec40de40af890e0b5c2b383870e9e12a422f84dd03ce0d9c14e8071897202bc03844b184ca123c1c4403f82220b5c187815704c20f4441a82fd05f20ee42c183670962116c1c681f5007e00223d9c3c5070e1dbc3d8845e82bf0f2c218880308ca1f0c34c8111090e06541dd86250426098c0bf815e8a8f0d4c2a3451d867e14723d8c1110f2e1f623d7c36905f51eae0c7845e8f4703a40b9819085bf0b7c22f4797833e21023c5c77d091e10d425a477d869a0c342d08009001a) (ReplayFast.packedGroup 6 0x1b8c1ca83f30daa1cf40848546801703b428c8427013204c40a682630b7e17ac0ba800b05861fc438c860e8017040c0768519090e11f4086871902ca0ebc296835f0c1e04640738823001603543cc84e305c21494252414d813204c4272851882630ca433c410d890e11f40b283af023201a425a80d50f3202cc19d836a81ef19e440a851881db16dc23985c88133164c0ed8473036a1692034c487096d016602a814d0b5e18cc02c806900fa02642d78069039a01f42c3810d026203dc076413388ae11540df84b305f504c62d787db00d103de020809481db01f40e681b100ae11743d740c583c2077c04e809b098604ca04cc7db026101a603486a10b5e02642c385af039a032c0768079025e0104062809681db032c088813101330c8c34440698b5e032c0b78111039a161c0b5806900f201d435f812f008203b42f4817b0d72026438f81cd0222010407685e907a20f8c39f82bd0d7203dc14484010d5609041cc416f822207342c3816f0382070c22d818f098207e409482010d5505be06c8111039a161c03c8075025e0104076883f0bd20f1407486aa80d316bc0658111039a161c034816b00f201d4046812f01da17a40b780990d7205ee0bf830882df1c7c2d7416b819604440e685870382070c22d818f033e1304133803b024a04a421883d10bd2026435c4069819604442d781cd0b0e04c403c8075025e01a402080ed04c6060c34484870e920c04173845d03da06f2034c5870b5e032c088813100f204bc0e683d1008a04ac0348096826307340e0819b031d0266065865f04c60b043ec86ab07fa0262097c111039a06c402b845b086e099a076c129030a03b429d409981960e542938535087a111c214816702e6099c09185e9071a03cc29d4059829a016404c85d3025e1aac3af876104820bbc2d786890e4a184a097c5af0d12041e31386b504bd02660a685af00b201f42e986330b0e015408386bf01321a841b0831905f6115416e8759096a084c2608435017e1374163838281330db417785af00fa0e1c344872506260bec04c82e906ce123c13241078b5e01f42c38487020e1a841b083190eb214b417d8213086a0b7405f84dd06a22152083c48705de06a425683a7098e13842c3816b0ebe06dc0d386b909d213bc2188195086613d408584b503e2083c1b386230832077c09683f109ba06342f4816f025e04c4083416b8b5e121c1c3809985de1a2439286130d121c9412a87aa80b3053431985d300aa032c04c86ab0ebe016435f87f10d721dbc3508689034e13bc37185d30b5e161c19187610fde0e5412085e907e605ac22a848f09220b941a684dc82d710c431284b702f60b3c26040598ba602643af86ab090e09e435081e50d1100ce0ba81210ec2069c36984fd09de143408581910bca0164053816b006509e624385d30132032c1b781b70d7210c40ca8625096a0dac344829b090e12b40848749083607b204cc0990d11073e41b80fb87e2137204cc5d3039e1a8406583870b5e026435f82790d7210c41df87a90fca098c1258735050a0b2c01e80fa839f073c34442778f52104c15a826304ee157a0e7c0cb070e09ec35f86bb0cbe098c3d481d10d7205d416081cf0312036436d427b81960e1c2d784870366197c13187a903a21ae414581cf0df203642f48421074509e635080cb070e16bc2c286490cea0c8c35d865f04c607d40e880d901c608742f441d183a2123c2488264843b0e8c211840f09ba0d1c3b141f582ea069c090819109de1b4c017810b09fa155c08f85e5093a20a40aa80a707fe0d0c28841d1870e161c12a8251031e117c16c82db09ba07d408a8182839f05d40d384ef0216143408f87c5060906de3af83aa83670c9c358414d829a06cc23a81b3039e06d638b85a283671e9c0ad878f0cdd06c642384c1092d053602a814d036206cc0e88528836706cc10e81b505aa14a418b87bf036d087618b83d90a52097c0db41b583660c5c1b084870fd611d424087590b1e165c0db81f10f7e097c13e85ad07b20e0c0ba87d1016a069c390821c83670c5c1b087190366120c21883c70ce212120d9c31706c21fac240852d075a06da0d8c2b104f601540a681b5036606c40e8870d066506c60d981b503620b520d9c793036216a43e881b2836b0f1c1958263089211fa0d9c487034e13bc37183950c6e168a0d8c58f07b20f041c382790e1a1c641318583076a0ee42d683210852040c0da81b102ea210c0d985b105fa1564277849d0572069a17ec10b0a1a047c15c843e83670d2c245800d05c1053602a814d056206cc23a8596836706cc15882fd08ea163c3fe85b085fb0ac423a82b110760c6c12f85a305ae201417e82e906ce095416484b08637168c188c2d7109d06ce15884750b1e169c0d987d107ba0eac2d683df04be168c1888487095a10bc24041b3856211d418d825f0b1e169c41d831b0b3a121c256848108fa0f4c2d6828b0df2164421085a305ae1c1c08482e903660e2413242b182b61bb4337415b8b4a11bc2d5414d82b60ac42cb81d1063e053431542b182b6015420b83c1078e0f34158848388ea0b52158c2b108eb07443ca441787ba056a1f2c31f09090f7623f847d03a220ea0adc15b04f7165c376862a82b7056c1e383c104f60b54199c6ed066509ee0ad83cd078e0f0402a82b10dda)))) (q (q (ReplayFast.packedGroup 6 0x2c02a85af00b2182423886b308e61a5c01986a100961afc21d83610b0e12d425d845509260bec17c86d700f6098402b81630e0202742e9404b86c2161c2968435086e02fc37388548067015400580590c1211c4359804b0d7210c401986bf01121aac05987530aba134c37b80c90ba617a41e586208167015400580590c1211cc34b84710d6610c403983f3093a157426980c90bd2107420584dc8113015400580590c1211cc34b84710d6610c40398345093e157426981a701b21e7c20a8083880e1372039c49106ce12d2025c00b0c66161433a864900661afc02c8609009601cc35584d901c21574281805301121f02039c00b0c66161433a864900661afc02c86090096036423886b300aa12b41c38345093e15742ac85030a1a014c04481fd09a2132c298808300e60e7c3f183c50cbe174c1608175060a06241f6835a8107161432485e901be12fa039c00b0c6600cc35f80590c1211cc34b8345093e157428180890b0a19d40fe805309a2137c324804b0aa213cc1c78055028203441b382dd01060bec2f2807301d6033c0d6406b80d6015a019c055090e002c02c860908e61a5c23886b300661ae42188195096a0d9c20c80b30d11035e3e684dc8167121c253873d05ae0c041c583f10166117c0b080d703c604ea076c387077e0ad43ef844b089a1d0403582d08067002c02c860908e61a5c23886b30c66015401986ab01ea17a4059868901bb0b5c19a40b3890e10d420883f101ba12dc25a81350166085a019c00b0d12002c02c860908e21acc1c3863300aa121c23986970d6a197c05c80330582174c1e280ed0bd205cc0c8822501b213fc1cf850d07e620dc22183670b010416403839281eb02e43d140ed81ea1d1a04ec00b0cea197c35c86330b0a19240fa80e30bd2036404e868881a3108c20784dc813b002c2d780590c1211cc34b831900aa1ef423886b3070e18cc16b821d0c2a095427d853b0bca06840f986228067002c319817500b21824239869708e216bc02a84ad01a2038c2f484210d120c4c00580590c1211cc34b84710d6618cc02a82d70172089427c84f505ce0c041f880dd025a188c0f981de8017016400580330a32026c0ec87170ca1026e2c984710b5500ce00583cf00b200cc04d81d907c9026e01983a70b460bbc1ed400d801a14f204cc093012e01ec0208056811307ec0b6821e80670f3c00f81d90aa619e200fc59308e61692005c05900aa0264005831f0066007c246864104be026c33380890b361c4c2fd86290ca1022618f817509020274339836105f20bfc22a8089097212d41c181f108520afc14685e4813b05d4076409b8c820c7c23e809b0b360f4c2fd80e70ec2090439d865081370c7c23e809b04be190421d83e7013a19cc3fb8650813b05d418f847d090e0b04328831f064a201419f83590172089438483748137196c2fb401f80aa016400f8099001616ec18f82a90c5e039c010c76104821cec315401f80aa016400f809900160c7c1548589063e026a00fc05500b200cc010809900160c7c21d801f0baa1c642e6857709b2155c293839304821cec2e3404b834e027436984fd0aae07f424e8295093d007e02a8059006600841d3800b01320aa4082801f01ce1a7430186ad06c2020c2f284fb0dde127c19f861d0d05007e019805905c605d402a800b05de12b40d3812109de007c017810b023e069c36984fd09de14340c882af043e029c0d581550095041602a80590066008404c800b05520b8c0ba83a705de12b406880e701da1ab207ec33f0de503b605c870b0ea5037609c83f081a305d40d38121032213bc369801f005e02dc085850d09fa047c24482af043e05440d5804a813b069c0c886d3016e02ec27e8557043e127424f882903f60ffc42c40218132002c18f85890552008404dc7cb0d521d84120873b0d0d00860058099063e03b423e82a909020bbc01085c10136172c1b0852d086a0eb421582ff06a202243f4409b8b6e15942de84ad0582037407e81f301721b6427c84fb0a0213d4365851f03c2077c0d3809d0136028c06884c905660dd206ec5cd090e03741cd81e906ae19dc25340ed88fa121c1b382dd106612d41d4848a81bb121c0d384ef088a1b8c0b983950b6a0fcc0c340218132002c18f847d055212040ba80dd01da03f408480e70ec20e5c0d38121046a008427484ef09ea1b8c1ca83f307f61cf408686010cda195c0f98105005e0312086c48706c214b41a48351086a1512084c48705de12b438d869d086e0eb41b0875905fe03de03d821681db121c07680e7034e13bc371839501ca0fcc25381e90bc620e42ef40ed890e0bbc256871b0d3a10d41d683610eb21da417f8211011221541a880090ae103760ba82a9090e0e9c25680f705160b0407681a701fa039c06e86030afe190c0f9821f09f213fc27a850d03be0c1422383ef02a600061ad80010a5d03de0ba85f70cb2216c0d5839681db05d4154848705160b040d3839b03d2129c1f980b9101d00ce02c80ed0c8201540058099063e123407b85fb01ce069c277850d04d211f41ef859b072e00840ba80e7055e00ca07bc3110ca103b602a8059001602641e6829680170264098800b01da146407b82630b7e060c2f5810905861fc430783c11015042628c8427095a121c38c860f01ce0eac0d384ef0cf2) (q (ReplayFast.packedGroup 6 0x16bc2c3800b0d2e11cc3048209046200d42e980330d72005442e87f50d5500ce3ab818108ae01e43a14015870e00cc18180050016161c2d7869708e61824017801d0d82082411880350ba6007c35f86890e3e0c8c32f82630d421ea40e880150d7100d6088857c806700bc0058005003a1b0434b84730c1208242d78587006601d402f8035012d00be00285af0016072430484730d2e1f6c017404b88620efc039844d08a2020a01ec4910bb900be002800b0b5e086438e85d3003a1b0400f86bf0b0e00bc0f882030936089c1148623007a1aac3af86f709d213bc27a86e303be02b43f78395025a1ae42f483f3028e10c4030844e807b001400f86bf00160074360802f0452089c025865f0b5e072430484730e4a1a2434b82190e3a174c2c38387007a0bec03b82e905ce095411c833f055a1be40d385e901b201543fd87b700e61a844198429093e0e7c2ac83f30436143442f86b8807b001400f86bf0016007436082030c4608a411381f10b5e072430484730d2e086438e85d309660d9c1b0874d0d421ae41a282c1093e049c0fb855101b217a427a80d10fb900be002800b0b5e072430484730e4a1a2434b82190e3a174c00e86c1003e1afc017807b011202bc3558085000a16bc00581c90c1211cc39286890d2e0074360843100e600f2025c005001616bc0e4860908e61a5c10c871d003a1b0400f853f009502be17482e706720992044c48f0a9d00be002800b0b5e072430484730e4a1a2434b82190e3a174c00e86c1003e1afc17d836706d200bc355803d010b1fc435c403d800a00743608587001610c40c084b7091e035c173402f800a002c2d781c90c1211cc34b801d0d821c9417d836106ce1a2400f82e705d20a4c132401d800a00742d7401f800a16bc005803d010a1824239802f0d2e121c2c386890e4a0c4c06e8435071612dc25a845f0406007c03b82f7034a03540c1401f8626121c30b801e805f00142d780850c1211cc34b87db000a1a24002800b0b0e16bc01e84870c2e001c01782190e3a174c3af80850c1211cc34b86ab0dee0374277829b086a1b8c25b863b044e1ae420c84a6810b001400585870b5e00f42438617000e00bc355820903921d5c399820704621ae421485e902ce0ff407480850d121c7c191865f0d420b041ca855508810216002800b0b0e16bc01e84870c2e001c01781c90eae0214044868881371b94072402f813600ba04ec23109720194024c36900ad00be002860908e61a5c005803d090e16bc2c286490cea1a2439284a9036602bc3a681e703d6197c2e986b90c4617a40b886f901c6048427484ef005e13d408584e7023e036c0d580c5080601240a1409b800a002c01e84870c2e16bc2c3820903920aec3ab80a9040e08c40f3813d013601d402f86890e9e095408081ce8137070c088819900ca023a01ec0050b5e1b0400ec46b0d2e1f6c00580050b5e11b430481c908d61a5c03e80930392161c0618205003a00ca01ac079007a00d413183d700ae06e421b83bc811b00142d786ab0fe2174c16b8313012e00ec02282a681170ef417b84bc81130824019807500be025c01d803d002e00d413183e90e4e19f41eb4085841201f40194069800a16bc16b831305de0e9c2c385850c92025c04982e9005a01dc120824b04aa08e432f80cd05821854284826f046e12fc282401d818602f40458057022e070a00ac005058207dc2f485af001611cc30482c104120e1c00a822b068a1d4c2ab855b0a16147c1b882f10f0600b4047807500be03e400e81450745017e0c7853b00bb04540de40158b0e059c0bc818900f21d0c1f9808f031e00541d1405984aa0ba202ac787026e1372025c0050b5e002c34482190e3a174c35f86b90d761fc435540338392161c0e18117003f024c003c0c3017a015a002c00b000e0014122801f063e19ba00fc4ab000f00140ad809b039606d2002c00503ae1e540198005048a001c00f804b0cf20cbc0eb820900aa1ccc1d7817d0386009c0458079015208c40bc81ee80ab115c24883d7037a01341d7836b0975012e0028245100219e200fc00503ae11fa003c00503ae00cc122804b08fe120440683cd065e19e4243861704121ccc25c83af038606f40138075011a022c03c819d040e08c402b836b000e017c14882570531001600f81b5009616a40ea858f000a16c402a83c70f9d0156251801e800b012c00f80330c7e128c2d1847b0b5207542c781cb0fa200141d68069044e1c441f986de803f012c2d48033003e01542d88059079e0f1c3e7858e80b31dac00f40558396082423f8487010a01a2025c3c10e1a1c643b581d71076007a019c03300961c5c02a831f0b450156019848080971fe43da82588067075c0e5805c8017016400585af0c1211cc34b87db0016016430484730d2e11c435985af00aa00cc350808900961ae2044c3610b0e10c437e807309761154249848f05f61b5c26e807b058a015c1be815d0f99012e00580890d5601542d780590c1211c435984730d2e00cc350804b0d7e0fe426c85570a4e0412044c00b00b21824239869700aa00cc350836108e21acc2d7838701121ae421883bf0dfa12ec1db84550926058c07b82fa8113002c02a85af00b2182423886b308e61a5c01986a106c2161c0448435086e02fc1c18855054613743fd86888113) (ReplayFast.packedGroup 6 0x1794244809102b200b4011878280bb09843a883c30efe160c08a824e803f005400284670016007430082d7003e182c18880558c2a012e2fb85430f09007e0028467001600743008487003e181c017c431082603b200fc00508ce05d440485f50bee03643b8401d85ae01641c3807d0c4e0bec3cb845f091e12cc0574011800a002c23284630cfe007438180110d6e1a6200ec00502ea1194347801d060e1e8200ac005023a11942d280150fa2209c2ae801f0b4620e416b85db0b61007e2d180050b4e047400a87d108ce164c23285a500160b5c00f85ad009600bc03f843104c20b343f383c90dfe14f43d28367049a002413f87548097001423285a50e7200be2bd8772803f165c08e87d10755005600284650b4a002c2cb811d08ee077400a8361071e119c2c985a30e560b5c2ce82fb003e16b421883bf084a06ec25d401f800a11942d282d70016005441c85b10c2a13ec233859306c20bec03f86ff070e15842cc859f03ea179406c80e303e2164400f82e704aa0d1c3be840f0745007e29e879700b900562d18005070e119c2c984650b4a002c00a807f003e16b421883bf0f521f7c3f283b705ee15ec29e81bb097a09540ca83d50b61007e00285a702ea00742bd87a0803b1dc406c85f4802b001423285a505ae0e1c2338593001604cc383802f08bd002e002846508c2144c2d9858d0d3601f400580b5003618d400a85d7039a0444012801d0f3a070405586bd033a101427b86af00761e8c09180f30bd9005600284610a2616cc2c684650d3601f4005801b0096005200dc1c9000e045c3984015800a11842d9800b002a1a3423084650d36144c03e82d705f60dec1734015800a118431a86a5002a1abc02a83e0802b001423086a5001602d4232869b0b66144c00d86bd0d1a0b5c3a882e70a3a198a005c00508c216cc232869b0096001423085b30a26002c0e484650d3601f4049400b800a1184232869b0b66144c00586bd003a175c0258014803b01f42c681cd02220f2c092801e802b0014230801d0d5e039c00a86c30ec2069c12086d30aae127c19f878c802b0014230801d00161af400a8055800a11842d984650d36144c03e858d0d4a01542eb81cd02220f2c092805e80ab001423086af01ce1a34002846108ca1a6c2d9851305ae1d444168662803b0014230800b0d7a16cc232869b0a2601f42c683bf003a175c00d86a50d1a0efc03e858d05ae0bec1b1835d0ffe0cb4216822f080e113408b806b089500760e68111024a015200dc00508c20efc1c384650d36144c00e8413099e006c3cf869f01e2198c2f6830b0d9a11e200ec00508c21b0c346800508c2119434d831101021e14331401b870e163420982b5099e1e7c00d84f705920b7a005c00508c2119434d85b30096001423086350b66119434d851300fa002c00e8060803f1e740e0819d09ed007600284610d5e007423285330d35007600284610b66119434d851300fa1a943a580608017007c0f8800508c216cc232869b0a2601f4005836f003a018202ac0550fb1007600284610c6a119434d801d0d86179427d868d05ae1852005c00508c216cc232869b0a2601f400580618bae0734049405f8a2a01563cb81c08017001423086a5003e07c431a84650d36144c00581150efe198c18580b90445007e00284610b66119434d851300fa00942eb801f00970c4c3464025839a04440e1401f800a1184232869b0c6a05d400f86af0fe2039c36185f5095e1a9200fc0050a2611842d984650d3601f441086350cf6193c2c5800b0d4a0074361801f0cc607d406c80e30bda1a341c3807d05ae189c17d835d004a0ec40e2802f80b21e5a012c3a5073e103c196401f800a1184232869b06f21a3200ec00508c21a9400ac465095e1a6a005c00508c218d40ba85b308ca1a6c289807d08c6002c36180150cc60c2c23c82c10dea15342a58549016e02ec281850f0a1a02442f28489005a05640118272802b001423086b70d19002e0028175087611842d9800b1012198a005c38708c2119434d858d0a26158c1308157078608f415b8438800b002c00285870b5e005406586b308d211c436086090412072403e81bf0386115c0ce84b902ca046c1b4877700ad005600285af0b0e002c00f86bf003a1b0400a80c3018e02f4003849b0d4210dc30b80890976114c22a849109ba0dac01286b90096060435584510f9a0f2c2e9875f0ec209042758688804b0d641a280b50ea6146c2ad83030a3e0dd415f82c10cbe098439c83bd00ee021c0898281049214ea00ac0050b5e00543ed8025002a00bc002801d0d8216bc2c3800b00aa1ae4218807300be07c4101820b0936188c03080990ba50186002801d0d8210c4355801f0d7e1d7c37b84e909de13d437181df0fde0e5409685e907e6063407d405f80be08c202ac005003e1afc0128015005e02343444025802a001400e86c10b5e002c02a820d00961ae43ed80248097161c0c0804a804b0014344802f000a16bc04b8005001600743608055002a00bc00f86bf004a01a43504055802a00bc002801d0d82161c005823100aa1ae4218805f83020da425d4055802a00142d787db000a007436080150016007c35f802f046216bc2c3809300f605e42e285e90ba6100437c86d30aae128419f83450fc21a8200ac02f000a0074360801f0d7e))) (q (q (ReplayFast.packedGroup 6 0xac2b983030eb900ae00284650d6e0a943c2865480530014232867f000a119400686990022002c3ad87f10d221a3c35b8307004f145c23c402380fa0c4c049401d8626007200fc00d0022001408e800b08ca16942d385b1003e00842d487d10fe2069c2d686cb0a7e150c3c2859c8043168c0058491091e001435b82650af60f5200fc005001600442338593001a16c43ab85ad0fe216a400ac5a3070e0014233859308ca169416b86b708be15ec0cf819d08f214f42a182550dde0a0a006c011000a04740058467002a003400f86010042180c07381a709de1b2c3718543072a11e41f9830b0bee14fc303871101ca19aa010c00b090e0044002811d08ce00bc2fb830b08f2153426981a70c3e07ac391401f801600442438617041201f40e480b1000e0274047400d802a002c2438011000a119c2c985a7001a1d5c39981eb0b5a10a42c880e302e21be4277810b0dc6143408f80e50912040c2d4877f0b39003e10481c9016203fa006c01500160044243800508ce164c10482bb007a0aac004c009001e003200ac00b0022121c30b8005023a11943e1875b0b4a1a3c10481c90eae12e405880a9000e07ac11885e103321be402684ef0d960dac3718543066e0cec07284790d921a42008c011002a007c18c830d0b45007e00a8011003e165c189862a803f0054008801f004e008c189831d00bd007e00a8011000a119c010801f002a00440148313063a0014340868b0ca6145c3c24029803e169c2d885a30ac216642cf8387002a0044002800b05ae0c3c2ce86c70f0a16542a0854d0a86020427a85030dde0efc0528169093a127c2d683f507fe0d040298510804f169c1898680803f007c00a801106060014011831308f2153426987bb034d008e0088303000a04743e887728043164c18985fc803f0e1c1c78499002a00441818005003e0c4c18e84790a9a134c0d386f901b2008411f879f0d0d008600284790a9a134c0d380d90df21524286854b0a1e140c23284630dea179405386810bbe194c029842105820c141d181590482008c136401f80220c0c00285a708f2153426981a70df203642c884210f3e07fc2d640158022001423285a5002a0c8c33f4015800a119400883030ade002c0088303000a1194316868f0b4a118c33f832703fe1c0a008c0050016119c23280150022007c31685f106c201f417d82d70c55007e0088015000a002c2338021004e0d8400f80290c16180c07387f1034e181c36984310e5e155c039848f093e192c19f82c506f900a6005802706c201f417d87c708aa0b5c39787bb0051007e0028467002a00840088027003e182c2fe811d000a119c015861f070e002c3de836105ae13c402c861500f614e427d878700721cbc016860703e2179201cc48f0922003a016c1a1097a10d404f800f0b420cf2015c00508ce15ac2fc85f30ad2002c1b081a70da6155c24e849f07e60cfc01585f703ea181c21883bf089a12ec055838080570d8413083c30ed20be42c1839d048e192a00fc3870016009c1b0807d003a007c17d82ff08ba1154015872f0052036401c80bf076607c4345868702ea179407e802c807310dc10984bc805b0dfc033809080531a2c33286390aea194c0fa8686804f001423286990cfe0014232802700d61a42013c00508ca18f433485790f86002c23183870d6e098c32a870303ea036407185e1004e123c2488028804f0e1c013802906be0b6402c845f033a067c36e402984ca214c3b24027870e060c2078029022a0e8c12a84950a410086008801500160014233848700420d8425a8435086e00b4013807d017e21541a483510c9500b61b082fb05fe0b7401580bf10aa0d44004850680430014232867f0022002c243800508ca1b541f980210dd61a42010c0110016121c36a800508ca0e3c1a58277084210340c587650d2a212407187fb016a0642008c011005a18bc073800508ca0084316402d8072004400a800508ce00b402e86030c020184305405d80ba1a8c34e868100d7039c0d387610da609042ab8631093d01a62b681f10189017603e800500ba017c16b82fb06b202e4034830b107a1ba2034c6590cc20186073876e80bf001434187ad0ca5017600582610c4e1e6c341868b0fe21b84343402d8072004400a80050016119c01686030c02039c0d385f50da602e40ba84fd04421bc4303402d805a1a7434080e700a30b5c38a8760805b01f4002805d017200b4028830b0f0a15342a584d30a3e069c3dd82d705f60d64173833f06e5014600586590cba039c0ca81a703e21932016c005023a1194231802d00a1017600582610ea2189c16e868301ce069c27786e3072a0fcc39e85f506aa05d4151855f0d0d00e6008800508ca1a44073800508ca1a3c01c876f0d3100e60738005001611940d386d309fa02e42fa822102ea07c40ca8694805f0e1c130822d07861dfc2c180d501a61edc3f1841f001d007e03e82610ea2055c1e1877f0f8e160c16e8029022e04541b4823d00ae00e40044011802a002c002846708ca004431685f1003a18aa008c015000a002c233846508c6004400f85fd0d0200bc345800508ce17f403e838700161194231805d0ca61e140168081077e1a1a017c07d0d02121c02e8653005a00bc343402d861605d43c2854d0a96152426285030a1e143405a80b70176) (ReplayFast.packedGroup 6 0xc004800b06c20a742ce85610b32167c00885a9002616c41fc84d90d9e15442ae8557060613d426985270b46069c1c980e10482090c135857303121fcc0bb8429097a0524034401380061f5c0044011800e000c004800b0b4604443808435078a0e1c17a4009800e000c005800508ca16940e680110d2a002410480250eee02c403c812e8023073408884310796099c368845b036100260058003000a119431685a5000e044400481f1041e204c00f82630fb21a44008869909b215442ae84f50a060784050822080230014232867f0016000c243800508ca001c088862d0b4a00240f8801f04c61f64348818306460d3c36a82e708b20b6413387650852068a003c003001a002c00284650b1e172403e836106320bec16b85c6800700142338003000e180400587c30b2600342db800f0bee0c2c013860a80070044003800b002e04440018209038e070c05881bd00fa011c021845b08ae169c2d885a90b3a1d5c2d683f905821fcc214808a8007005c0888011002601f40e680030049004e00b81110022001c00580050b4e16c400a85a900321b3c2d68431079608bc41a83bb10061f941db859d08a6116c3c285b90a9a150c00d84c10b22134c377820f0426064c0d3849d027e03641f980130295006e25e82f7038900662bd803f0b45005600385b10042005200bc011000e0034005858f0baa172c03e80170b7608240e48857104211740cf80330b8d005e006858f000a005c0f885c705ae1d442e0830b08f2153428186d8802f001400685bd0b86163c01185c10616005c2e685c708f2189c2a685430a96097426986ef0a1e069c24e829f07221354138805b0061005e006800b003a163a008c007001a002c00284650b4a1a642e481cd0222004410480250f1202c40de807500f204bc01a845b08ae00bc29080c3006e099c3ad8691003210a41fc806d057e1fca008c00508ca00342e48111000e1a642d2800b0c5a00240f8801f060e098c3ec83f70d21002600284650b4a00342e481cd0016006c01280b10d2a01e4097804102f5001e00284670012002c3e18593001a16dc00785f70c02005c30382c1061615ac2438499002217c430b81d3000e00a40f8820d040617142f7823303d61764015860307fa03a41ca85230a5613d428f81e1014602841bb402b800a119c00685b700161f0c03885fc80531ddc02484b880230024002846700161f0c00685b7002e181c2c9800f0bee004430040178ad6121c21883cb0c4a05fc228807308121132008c00508ce164c3e185fd06260b5c015400f863a098402283d10e52160c14382a10c960d9c3b340098016121c006800508ca002400882090eae07240078617016207ac0038231006a0664032861b0b910046004801100fa005c01481cd0222000e3ce81c108ba06743a880330c5604440e6800b042608540f88681007a073429b8687000600ec0bd403d800a194c29b8611061604a423c85df0a9a140c362403380fa0c4c3138819047500be22d811103f21ec2014c00b002e0044004800d0b76172c014802f0ba210c403985c700fa121c18982d70e761d443a0825b085620641c581af08bd00be00680050b8e0c4c16b87510b8200ae05c851d05cd00a6006801d0015005e004801100fa0034005800508ca118c01281950b7617442e580230b820c2c16084790a9a152c281850f00a6005c12088170b8d008e03e8025001a00143a286270b8d007600e85c68023002424c800d00160014232862d0af219a431e868f0b92057c34a801b03e2083c30c801f060e004200fc111039a01141e8873f025603640b3819680370014232800d0b9204440e6800b004a02c40de878900ea01e422d8521025e099c0fc812908521a4442486470bc10026005800d000a11942d2858f0012165c10481c70162011c03185a28013168c0058009041e16540f88005001a163c2d384650b4a15842cc859f007e15ec008c4790a82153427a850309a6087c110814f034d00262d18005001600342c781950b5a04442d384650b4a121c23182d7007e15ec2ce8479058215342a585030a1e014c008801704820bac08083530011005e1368275046e135c018401185ae10d40c184bd04ba0bcc38a826c801b005c008800b001a001423387c30b260d8418c80c70fc217f43fd878a802f0044005800d000a119410488430036072400b807d0eb20c6409940178022002c104800508ca003400b88430036072405880c7046200cc15d86990eca1a543f886910cfe031c104884305760c8c26682650c2e12e41b2838480370aec10485a500120d843ac84bb08ae10dc3ea80c10e6e168a00bc011001600340028467002e1f0c2c983610632031c2968383070210d415183490c95005e008800d000a002c243877508ca08243ab87590d2a169434881c9018e039c0588207034e026c2f0400d801a0044002811d0016119c00f80170f86180430585fd0036180c07387f1034e181c365853f0095006e00287c308ce0c4c16b86b700a9005e00f800d0022002c10481c9016200a403e88571042006c22d845708ba067c01187570ea21a2c3438331000a194c34585370d021a1c160878503ee150c2ef86ef011e03e424e80170db500a600580110412007c0e480b1001a0014232868f0d3200a422b848f0922215c0de876500ea0454147867f04a6)) (q (ReplayFast.packedGroup 3 0x3c00486070002074c06387e107060a8c169804f0131002618c836108620f2c39783150da212ec22a81630eda015a000c00508ce001c2fe8007000a119c00486030be2002c3e18593001a16dc00785f700060c642f9856908c6118416b870f0c160fe426c86cf0aba155c2698527034e0e4c070824104d60bb40c487f3069a0d1c0b6864b07d60002004c00508ce001c0058593001a16dc00185fd070e0f1408787c306321ef41b0846705ae13c4037807b01de06841d0821704a200e401640078006002c003811100120d84008807d039a0c643f640118016000c003800906c2159c08883150b5a00142cb80070222) (ReplayFast.packedGroup 2 0x1423b80010196118c23386050b56000c34281cd00fa0c4c313825f008a0252001c00508c600043428001000a118c2e780030d4e1e0400284770002032c23185ab06260142001c001000a118c342800508c6119c00086050b5611dc08380ca80030014233800b001a000c00387c30b2616dc2b583610632)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok505260 : (runProg 6 (evenMask 217) (s505260,get4 s505260 0) p505260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h59 h64 h122 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s505260 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z1580,Z2768,Z4043⟩,⟨Z538,Z1866,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4133 u42 42)⟩,⟨(R Z916 u90 90),(R Z2222 u123 123),Z3618,(R Z916 u90 90)⟩,⟨Z1217,(R Z2484 u128 128),Z3928,Z1217⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2797,Z4061⟩,⟨(R u14 (R u10 Z653 10) 14),(R u101 Z1932 101),(R (R (R Z3183 u30 30) u58 58) u61 61),Z4150⟩,⟨(R (R Z996 u28 28) u52 52),Z2261,Z3763,(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z1279 121),(R Z2591 u122 122),(R Z3950 u12 12),(R u121 Z1279 121)⟩⟩,⟨⟨Z184,Z1712,(R Z2882 u52 52),Z4090⟩,⟨Z794,Z2028,Z3320,Z4166⟩,⟨Z1076,Z2332,Z3858,Z1076⟩,⟨(R Z1391 u123 123),Z2675,Z3987,(R Z1391 u123 123)⟩⟩,⟨⟨(R u71 Z364 71),Z1799,(R u59 (R u57 Z3000 57) 59),Z4112⟩,⟨(R u26 Z873 26),Z2112,Z3503,(R u26 Z873 26)⟩,⟨(R u71 Z1169 71),Z2414,(R Z3895 u12 12),(R u71 Z1169 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2691,Z4009,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1586,Z2781,Z4047⟩,⟨Z578,Z1870,(R u121 Z3136 121),(R Z4137 u42 42)⟩,⟨Z945,Z2231,Z3653,Z945⟩,⟨Z1222,(R u121 Z2519 121),Z3936,Z1222⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1637,Z2806,Z4069⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),(R (R Z3207 u122 122) u128 128),Z4154⟩,⟨Z1020,Z2265,Z3780,Z1020⟩,⟨Z1341,Z2621,(R Z3954 u12 12),Z1341⟩⟩,⟨⟨(R u14 Z267 14),Z1751,Z2886,Z4097⟩,⟨Z804,Z2053,Z3327,Z804⟩,⟨Z1124,Z2358,Z3862,Z1124⟩,⟨Z1426,Z2679,Z3991,Z1426⟩⟩,⟨⟨(R u71 Z368 71),Z1818,(R u59 (R u57 Z3010 57) 59),Z4116⟩,⟨(R u26 Z882 26),(R (R Z2167 u74 74) u122 122),Z3563,(R u26 Z882 26)⟩,⟨Z1187,Z2427,Z3905,Z1187⟩,⟨Z1535,Z2699,Z4014,Z1535⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1595,Z2788,Z4052⟩,⟨(R Z594 u74 74),(R u101 Z1891 101),(R u121 Z3143 121),Z4141⟩,⟨Z952,Z2252,Z3663,Z952⟩,⟨Z1226,Z2560,(R Z3941 u12 12),Z1226⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),(R Z1657 u128 128),Z2837,Z4074⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),Z3251,Z4158⟩,⟨Z1028,Z2269,Z3825,Z1028⟩,⟨Z1369,Z2630,(R Z3958 u12 12),Z1369⟩⟩,⟨⟨(R u71 Z322 71),Z1755,(R Z2910 u128 128),Z4102⟩,⟨(R u1 Z817 1),Z2059,Z3335,(R u1 Z817 1)⟩,⟨(R u7 Z1139 7),Z2369,Z3873,(R u7 Z1139 7)⟩,⟨Z1430,Z2683,Z3995,Z1430⟩⟩,⟨⟨(R u65 Z430 65),(R Z1842 u52 52),(R u59 (R u57 Z3014 57) 59),Z4123⟩,⟨Z897,(R u59 Z2187 59),Z3570,Z897⟩,⟨Z1195,(R Z2456 u64 64),Z3918,Z1195⟩,⟨Z1553,Z2748,Z4035,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1606,Z2793,Z4057⟩,⟨Z599,(R u101 Z1898 101),Z3158,Z4145⟩,⟨Z964,Z2256,Z3757,Z964⟩,⟨Z1231,(R (R Z2567 u52 52) u58 58),(R Z3946 u12 12),Z1231⟩⟩,⟨⟨Z180,(R u101 (R u65 Z1692 65) 101),Z2856,(R Z4085 u42 42)⟩,⟨(R u14 Z774 14),(R u101 (R u71 Z1997 71) 101),(R (R Z3260 u123 123) u128 128),Z4162⟩,⟨Z1058,(R u101 Z2310 101),Z3830,Z1058⟩,⟨Z1381,(R Z2644 u123 123),Z3983,Z1381⟩⟩,⟨⟨(R u7 Z339 7),Z1760,(R u121 Z2942 121),Z4108⟩,⟨Z864,(R u121 Z2096 121),Z3384,Z864⟩,⟨(R u7 Z1149 7),Z2382,Z3877,(R u7 Z1149 7)⟩,⟨Z1440,Z2687,Z4000,Z1440⟩⟩,⟨⟨Z525,Z1846,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z4129⟩,⟨Z909,(R Z2217 u123 123),Z3614,Z909⟩,⟨Z1210,Z2463,Z3923,Z1210⟩,⟨Z1557,Z2764,Z4039,Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1583,Z2769,Z4044⟩,⟨Z540,Z1867,(R (R Z3102 u122 122) u123 123),(R Z4134 u42 42)⟩,⟨Z917,Z2223,Z3619,Z917⟩,⟨Z1219,(R Z2486 u128 128),Z3932,Z1219⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1631 u28 28) u64 64),Z2798,Z4062⟩,⟨(R u14 (R u10 Z659 10) 14),(R u101 Z1933 101),Z3204,Z4151⟩,⟨Z1017,Z2262,Z3775,Z1017⟩,⟨(R u121 Z1280 121),(R Z2592 u122 122),(R (R Z3951 u12 12) u42 42),(R u121 Z1280 121)⟩⟩,⟨⟨Z186,Z1724,(R Z2883 u64 64),Z4091⟩,⟨Z801,Z2050,Z3321,Z4167⟩,⟨(R Z1102 u30 30),(R u14 Z2339 14),Z3859,(R Z1102 u30 30)⟩,⟨(R Z1392 u123 123),Z2676,Z3988,(R Z1392 u123 123)⟩⟩,⟨⟨(R u71 Z365 71),Z1813,(R u59 (R u57 Z3001 57) 59),Z4113⟩,⟨(R u26 Z875 26),Z2145,Z3509,(R u26 Z875 26)⟩,⟨(R u71 Z1172 71),Z2415,(R Z3896 u12 12),(R u71 Z1172 71)⟩,⟨Z1475,Z2692,Z4010,Z1475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1588,Z2783,Z4048⟩,⟨Z579,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),(R Z4138 u42 42)⟩,⟨Z947,Z2240,Z3654,Z947⟩,⟨Z1223,(R u121 Z2525 121),Z3937,Z1223⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1653,Z2832,(R Z4070 u42 42)⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),(R (R Z3210 u122 122) u128 128),Z4155⟩,⟨Z1021,Z2266,Z3782,Z1021⟩,⟨(R u59 Z1359 59),Z2624,(R Z3955 u12 12),(R u59 Z1359 59)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1752,(R Z2906 u128 128),Z4098⟩,⟨(R Z806 u78 78),Z2054,Z3328,(R Z806 u78 78)⟩,⟨Z1125,Z2361,Z3863,Z1125⟩,⟨Z1427,Z2680,Z3992,Z1427⟩⟩,⟨⟨(R u71 Z370 71),Z1829,(R u59 (R u57 Z3011 57) 59),Z4117⟩,⟨(R Z887 u2 2),(R (R Z2168 u74 74) u122 122),Z3564,(R Z887 u2 2)⟩,⟨Z1189,Z2430,Z3906,Z1189⟩,⟨Z1541,Z2700,Z4015,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1597,Z2790,Z4053⟩,⟨(R Z595 u74 74),(R u101 Z1892 101),(R u121 Z3144 121),Z4142⟩,⟨Z956,Z2253,Z3665,Z956⟩,⟨Z1227,(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z3943 u12 12),Z1227⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),(R Z1658 u128 128),Z2841,Z4076⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),Z3253,Z4159⟩,⟨Z1038,Z2271,Z3827,Z1038⟩,⟨Z1370,Z2639,(R Z3959 u12 12),Z1370⟩⟩,⟨⟨(R u71 Z331 71),Z1756,(R u121 Z2939 121),(R Z4105 u42 42)⟩,⟨(R u65 Z840 65),Z2060,Z3339,(R u65 Z840 65)⟩,⟨(R u7 Z1145 7),Z2372,Z3874,(R u7 Z1145 7)⟩,⟨Z1437,Z2684,Z3996,Z1437⟩⟩,⟨⟨Z493,(R Z1843 u52 52),(R u59 (R u57 Z3015 57) 59),Z4125⟩,⟨Z902,Z2201,Z3572,Z902⟩,⟨Z1197,(R Z2458 u64 64),Z3920,Z1197⟩,⟨Z1554,Z2753,Z4036,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1614,Z2794,Z4058⟩,⟨(R u14 Z602 14),(R u101 Z1901 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4146⟩,⟨Z966,Z2257,Z3759,Z966⟩,⟨(R u121 Z1274 121),Z2579,(R Z3947 u12 12),(R u121 Z1274 121)⟩⟩,⟨⟨Z181,(R u101 (R u65 Z1698 65) 101),Z2859,(R Z4086 u42 42)⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),(R (R Z3262 u123 123) u128 128),Z4163⟩,⟨(R Z1070 u69 69),(R u101 Z2313 101),Z3853,(R Z1070 u69 69)⟩,⟨Z1384,(R Z2645 u123 123),Z3984,Z1384⟩⟩,⟨⟨(R u7 Z341 7),Z1761,(R u121 Z2943 121),Z4109⟩,⟨Z865,(R u121 Z2100 121),Z3385,Z865⟩,⟨(R u71 Z1158 71),Z2408,Z3878,(R u71 Z1158 71)⟩,⟨(R Z1441 u90 90),Z2688,Z4001,(R Z1441 u90 90)⟩⟩,⟨⟨Z526,Z1849,Z3098,Z4130⟩,⟨(R Z911 u90 90),(R Z2219 u123 123),Z3615,(R Z911 u90 90)⟩,⟨Z1212,Z2465,Z3924,Z1212⟩,⟨Z1558,Z2765,Z4040,Z1558⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1584,Z2771,Z4045⟩,⟨Z541,Z1868,(R (R Z3104 u122 122) u128 128),(R Z4135 u42 42)⟩,⟨Z919,Z2228,Z3644,Z919⟩,⟨Z1220,(R Z2487 u128 128),Z3933,Z1220⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2799,Z4063⟩,⟨(R u7 Z707 7),(R u101 Z1934 101),(R (R Z3205 u122 122) u128 128),Z4152⟩,⟨Z1018,Z2263,Z3776,Z1018⟩,⟨(R Z1282 u90 90),(R Z2593 u122 122),(R Z3952 u12 12),(R Z1282 u90 90)⟩⟩,⟨⟨Z187,Z1749,(R (R Z2884 u52 52) u64 64),Z4092⟩,⟨Z802,Z2051,Z3322,Z802⟩,⟨Z1122,(R u14 Z2345 14),Z3860,Z1122⟩,⟨(R Z1393 u123 123),Z2677,Z3989,(R Z1393 u123 123)⟩⟩,⟨⟨(R u71 Z366 71),Z1814,(R u59 (R u57 Z3002 57) 59),(R Z4114 u42 42)⟩,⟨Z877,(R Z2164 u122 122),Z3512,Z877⟩,⟨(R u71 Z1174 71),Z2418,Z3899,(R u71 Z1174 71)⟩,⟨Z1476,Z2693,Z4011,Z1476⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1589,Z2784,Z4049⟩,⟨Z581,(R u101 Z1889 101),(R u121 Z3138 121),(R Z4139 u42 42)⟩,⟨Z948,Z2250,Z3656,Z948⟩,⟨Z1224,(R u121 Z2529 121),Z3938,Z1224⟩⟩,⟨⟨Z141,(R Z1654 u128 128),Z2833,Z4071⟩,⟨(R u71 Z740 71),Z1958,Z3211,Z4156⟩,⟨Z1023,Z2267,Z3823,Z1023⟩,⟨(R (R Z1362 u25 25) u28 28),Z2626,(R Z3956 u12 12),(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨(R u71 Z320 71),Z1753,(R Z2907 u128 128),Z4100⟩,⟨Z811,Z2056,Z3331,Z811⟩,⟨Z1126,Z2366,Z3864,Z1126⟩,⟨Z1428,Z2681,Z3993,Z1428⟩⟩,⟨⟨Z386,(R Z1839 u52 52),(R u59 (R u57 Z3012 57) 59),Z4118⟩,⟨Z891,(R (R Z2169 u74 74) u122 122),Z3566,Z891⟩,⟨Z1191,Z2432,Z3908,Z1191⟩,⟨(R (R Z1547 u78 78) u90 90),(R u37 Z2703 37),Z4016,(R (R Z1547 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1598,Z2791,Z4055⟩,⟨(R Z596 u74 74),(R u101 Z1895 101),(R u121 Z3149 121),Z4143⟩,⟨Z958,Z2254,Z3670,Z958⟩,⟨Z1228,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3944 u12 12),Z1228⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1666 1) 37),Z2843,Z4078⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R (R Z3258 u123 123) u128 128),Z4160⟩,⟨Z1053,(R u37 Z2285 37),Z3828,Z1053⟩,⟨Z1372,(R Z2641 u123 123),Z3980,Z1372⟩⟩,⟨⟨(R u71 Z332 71),Z1758,(R u121 Z2940 121),Z4106⟩,⟨(R u65 Z851 65),Z2061,Z3353,(R u65 Z851 65)⟩,⟨(R u7 Z1146 7),(R Z2377 u78 78),Z3875,(R u7 Z1146 7)⟩,⟨Z1438,Z2685,Z3997,Z1438⟩⟩,⟨⟨Z522,(R Z1844 u52 52),(R u59 Z3024 59),Z4126⟩,⟨Z903,Z2203,Z3589,Z903⟩,⟨Z1200,(R Z2459 u64 64),(R Z3921 u42 42),Z1200⟩,⟨Z1555,Z2755,Z4037,Z1555⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z1627 u28 28) u30 30),Z2795,Z4059⟩,⟨(R u14 Z609 14),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4147⟩,⟨Z970,Z2258,Z3760,Z970⟩,⟨(R u121 Z1276 121),(R Z2588 u122 122),(R Z3948 u12 12),(R u121 Z1276 121)⟩⟩,⟨⟨Z182,(R u101 (R u65 Z1703 65) 101),(R (R Z2880 u52 52) u64 64),Z4087⟩,⟨Z790,(R u101 (R u71 Z2000 71) 101),(R Z3263 u123 123),Z4164⟩,⟨(R Z1073 u69 69),Z2325,Z3854,(R Z1073 u69 69)⟩,⟨(R Z1389 u123 123),(R Z2646 u123 123),Z3985,(R Z1389 u123 123)⟩⟩,⟨⟨(R u71 Z361 71),Z1765,(R u121 Z2944 121),Z4110⟩,⟨(R u26 Z866 26),(R u121 Z2102 121),Z3390,(R u26 Z866 26)⟩,⟨(R u71 Z1163 71),Z2409,Z3879,(R u71 Z1163 71)⟩,⟨(R Z1446 u90 90),Z2689,Z4007,(R Z1446 u90 90)⟩⟩,⟨⟨Z529,Z1850,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4131⟩,⟨(R Z912 u90 90),(R Z2220 u123 123),Z3616,(R Z912 u90 90)⟩,⟨Z1213,(R Z2482 u128 128),Z3926,Z1213⟩,⟨Z1559,Z2766,(R Z4041 u42 42),Z1559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1585,Z2780,Z4046⟩,⟨Z577,Z1869,(R u121 Z3132 121),(R Z4136 u42 42)⟩,⟨Z943,Z2229,Z3651,Z943⟩,⟨Z1221,(R u121 Z2516 121),Z3934,Z1221⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1633,Z2804,Z4064⟩,⟨(R u7 Z713 7),(R u101 Z1936 101),(R (R Z3206 u122 122) u128 128),Z4153⟩,⟨Z1019,Z2264,Z3778,Z1019⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2594,(R Z3953 u12 12),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z189,Z1750,(R (R Z2885 u52 52) u64 64),Z4096⟩,⟨Z803,Z2052,Z3325,Z803⟩,⟨Z1123,Z2356,Z3861,Z1123⟩,⟨Z1425,Z2678,(R Z3990 u42 42),Z1425⟩⟩,⟨⟨(R u71 Z367 71),Z1817,(R u59 (R u57 Z3003 57) 59),(R Z4115 u42 42)⟩,⟨(R u26 Z879 26),(R (R Z2166 u74 74) u122 122),Z3531,(R u26 Z879 26)⟩,⟨Z1182,Z2420,Z3900,Z1182⟩,⟨Z1530,Z2696,Z4013,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1592,Z2786,Z4050⟩,⟨(R Z593 u74 74),(R u101 Z1890 101),(R u121 Z3142 121),Z4140⟩,⟨Z950,Z2251,Z3658,Z950⟩,⟨Z1225,Z2541,(R Z3940 u12 12),Z1225⟩⟩,⟨⟨Z160,(R Z1655 u128 128),Z2834,Z4073⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1962 7) 37),(R u59 Z3229 59),Z4157⟩,⟨Z1025,Z2268,Z3824,Z1025⟩,⟨Z1368,Z2627,(R Z3957 u12 12),Z1368⟩⟩,⟨⟨(R u71 Z321 71),Z1754,(R Z2909 u128 128),Z4101⟩,⟨(R u1 Z814 1),Z2057,Z3333,(R u1 Z814 1)⟩,⟨(R u7 Z1132 7),Z2367,Z3868,(R u7 Z1132 7)⟩,⟨Z1429,Z2682,Z3994,Z1429⟩⟩,⟨⟨(R u65 Z427 65),(R Z1841 u52 52),(R u59 (R u57 Z3013 57) 59),Z4121⟩,⟨Z894,Z2170,Z3568,Z894⟩,⟨Z1193,Z2435,Z3914,Z1193⟩,⟨(R (R Z1551 u78 78) u90 90),(R u37 Z2710 37),Z4034,(R (R Z1551 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1600,Z2792,(R Z4056 u42 42)⟩,⟨(R Z598 u74 74),(R u101 Z1896 101),(R u121 Z3150 121),Z4144⟩,⟨Z961,Z2255,Z3756,Z961⟩,⟨Z1229,(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z3945 u12 12),Z1229⟩⟩,⟨⟨Z179,(R u37 (R u1 Z1672 1) 37),Z2850,Z4082⟩,⟨Z768,(R u101 (R u71 Z1988 71) 101),(R (R Z3259 u123 123) u128 128),Z4161⟩,⟨Z1056,(R u101 Z2304 101),Z3829,Z1056⟩,⟨Z1373,(R Z2642 u123 123),Z3982,Z1373⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1759,(R u121 Z2941 121),Z4107⟩,⟨(R u65 Z854 65),(R u121 Z2093 121),Z3359,(R u65 Z854 65)⟩,⟨(R u7 Z1148 7),(R Z2379 u78 78),Z3876,(R u7 Z1148 7)⟩,⟨Z1439,Z2686,Z3998,Z1439⟩⟩,⟨⟨Z523,Z1845,Z3052,Z4127⟩,⟨Z906,Z2214,Z3613,Z906⟩,⟨Z1202,(R Z2461 u64 64),(R Z3922 u42 42),Z1202⟩,⟨Z1556,Z2758,Z4038,Z1556⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2796,Z4060⟩,⟨(R (R Z646 u69 69) u78 78),(R u37 Z1913 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4148⟩,⟨(R (R Z992 u28 28) u52 52),Z2259,Z3762,(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z1277 121),(R Z2589 u122 122),(R Z3949 u12 12),(R u121 Z1277 121)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1704 65) 101),(R (R Z2881 u52 52) u64 64),Z4088⟩,⟨Z791,Z2011,Z3319,Z4165⟩,⟨(R Z1075 u69 69),Z2329,Z3855,(R Z1075 u69 69)⟩,⟨(R Z1390 u123 123),Z2674,Z3986,(R Z1390 u123 123)⟩⟩,⟨⟨(R u71 Z363 71),Z1791,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4111⟩,⟨(R u26 Z869 26),(R u121 Z2106 121),Z3489,(R u26 Z869 26)⟩,⟨(R u71 Z1165 71),Z2411,Z3881,(R u71 Z1165 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2690,(R Z4008 u42 42),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z535,Z1865,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4132 u42 42)⟩,⟨(R Z915 u90 90),(R Z2221 u123 123),Z3617,(R Z915 u90 90)⟩,⟨Z1215,Z2483,Z3927,Z1215⟩,⟨Z1560,Z2767,Z4042,Z1560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p505260 ok505260)
